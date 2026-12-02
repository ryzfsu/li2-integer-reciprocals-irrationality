/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G008.Coordinates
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
def q11EdgeS001G008082P05U : Rat := ((956237531973296446837 : Rat) / 625865653557065502500)
def q11EdgeS001G008082P05LogArgument : Rat := ((917227451191010645493933502319529167304569 : Rat) / 391707816302412738282193239075577506250000)
def q11EdgeS001G008082P05AtanArgument : Rat := ((956237531973296446837 : Rat) / 53265689112500000000)
theorem q11EdgeS001G008082P05U_exact : q11EdgeS001G008082X - pinnedEdge 5 = q11EdgeS001G008082P05U := by
  have hBridge1 : q11EdgeS001G008082X = N3.frac (3007739957671457523049) (1251731307114131005000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (625865653557065502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007739957671457523049 : Int) * 32 - (28 : Int) * 1251731307114131005000) * (625865653557065502500 : Int) = (956237531973296446837 : Int) * 1251731307114131005000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G008082X - pinnedEdge 5) = N3.frac (956237531973296446837) (625865653557065502500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G008082P05U = N3.frac (956237531973296446837) (625865653557065502500) := rfl
  have hInt9 : (625865653557065502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (625865653557065502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (956237531973296446837 : Int) * 625865653557065502500 = (956237531973296446837 : Int) * 625865653557065502500 := rfl
  have hBridge12 : (q11EdgeS001G008082X - pinnedEdge 5) = q11EdgeS001G008082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G008082P05LogArgument_exact : q11EdgeS001G008082P05U ^ 2 + q11EdgeS001G008082Y ^ 2 = q11EdgeS001G008082P05LogArgument := by
  have hBridge1 : q11EdgeS001G008082P05U = N3.frac (956237531973296446837) (625865653557065502500) := rfl
  have hInt2 : (625865653557065502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (625865653557065502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (391707816302412738282193239075577506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (956237531973296446837 : Int) * (956237531973296446837 : Int) * (391707816302412738282193239075577506250000 : Int) = (914390217554381144456277252319529167304569 : Int) * 625865653557065502500 * 625865653557065502500 := rfl
  have hBridge6 : (q11EdgeS001G008082P05U * q11EdgeS001G008082P05U) = N3.frac (914390217554381144456277252319529167304569) (391707816302412738282193239075577506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P05U ^ 2) = (q11EdgeS001G008082P05U * q11EdgeS001G008082P05U) := pow_two q11EdgeS001G008082P05U
  have hBridge8 : (q11EdgeS001G008082P05U ^ 2) = N3.frac (914390217554381144456277252319529167304569) (391707816302412738282193239075577506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082Y = N3.frac (21306275645000000) (250346261422826201) := rfl
  have hInt10 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62673250608386038125150918252092401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21306275645000000 : Int) * (21306275645000000 : Int) * (62673250608386038125150918252092401 : Int) = (453957381860720166025000000000000 : Int) * 250346261422826201 * 250346261422826201 := rfl
  have hBridge14 : (q11EdgeS001G008082Y * q11EdgeS001G008082Y) = N3.frac (453957381860720166025000000000000) (62673250608386038125150918252092401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G008082Y ^ 2) = (q11EdgeS001G008082Y * q11EdgeS001G008082Y) := pow_two q11EdgeS001G008082Y
  have hBridge16 : (q11EdgeS001G008082Y ^ 2) = N3.frac (453957381860720166025000000000000) (62673250608386038125150918252092401) := hBridge15.trans hBridge14
  have hInt17 : (391707816302412738282193239075577506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62673250608386038125150918252092401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (391707816302412738282193239075577506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((914390217554381144456277252319529167304569 : Int) * 62673250608386038125150918252092401 + (453957381860720166025000000000000 : Int) * 391707816302412738282193239075577506250000) * (391707816302412738282193239075577506250000 : Int) = (917227451191010645493933502319529167304569 : Int) * 391707816302412738282193239075577506250000 * 62673250608386038125150918252092401 := rfl
  have hBridge21 : ((q11EdgeS001G008082P05U ^ 2) + (q11EdgeS001G008082Y ^ 2)) = N3.frac (917227451191010645493933502319529167304569) (391707816302412738282193239075577506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G008082P05LogArgument = N3.frac (917227451191010645493933502319529167304569) (391707816302412738282193239075577506250000) := rfl
  have hInt23 : (391707816302412738282193239075577506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (391707816302412738282193239075577506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (917227451191010645493933502319529167304569 : Int) * 391707816302412738282193239075577506250000 = (917227451191010645493933502319529167304569 : Int) * 391707816302412738282193239075577506250000 := rfl
  have hBridge26 : ((q11EdgeS001G008082P05U ^ 2) + (q11EdgeS001G008082Y ^ 2)) = q11EdgeS001G008082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G008082P05AtanArgument_exact : q11EdgeS001G008082P05U / q11EdgeS001G008082Y = q11EdgeS001G008082P05AtanArgument := by
  have hBridge1 : q11EdgeS001G008082P05U = N3.frac (956237531973296446837) (625865653557065502500) := rfl
  have hBridge2 : q11EdgeS001G008082Y = N3.frac (21306275645000000) (250346261422826201) := rfl
  have hInt3 : (625865653557065502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53265689112500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21306275645000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (956237531973296446837 : Int) * 250346261422826201 * (53265689112500000000 : Int) = (956237531973296446837 : Int) * 625865653557065502500 * (21306275645000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G008082P05U / q11EdgeS001G008082Y) = N3.frac (956237531973296446837) (53265689112500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G008082P05AtanArgument = N3.frac (956237531973296446837) (53265689112500000000) := rfl
  have hInt10 : (53265689112500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (53265689112500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (956237531973296446837 : Int) * 53265689112500000000 = (956237531973296446837 : Int) * 53265689112500000000 := rfl
  have hBridge13 : (q11EdgeS001G008082P05U / q11EdgeS001G008082Y) = q11EdgeS001G008082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G008082P05LogK : Int := 1
def q11EdgeS001G008082P05LogDown : Rat := ((1287314429183 : Rat) / 1099511627776)
def q11EdgeS001G008082P05LogUp : Rat := ((5028571989 : Rat) / 4294967296)
def q11EdgeS001G008082P05LogY : Rat := ((187802801407 : Rat) / 2386826056959)
theorem q11EdgeS001G008082P05LogK_exact : logRed q11EdgeS001G008082P05LogArgument = q11EdgeS001G008082P05LogK := by
  have hBridge1 : q11EdgeS001G008082P05LogArgument = N3.frac (917227451191010645493933502319529167304569) (391707816302412738282193239075577506250000) := rfl
  have hInt2 : (391707816302412738282193239075577506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-182470233594629290026147908349867515642471 : Int) * 917227451191010645493933502319529167304569 + (427274361941802402764322023770211824408139 : Int) * 391707816302412738282193239075577506250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G008082P05LogArgument.num = (917227451191010645493933502319529167304569 : Int) ∧ q11EdgeS001G008082P05LogArgument.den = (391707816302412738282193239075577506250000 : Nat) := N3.canonical hInt2 (-182470233594629290026147908349867515642471) (427274361941802402764322023770211824408139) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 917227451191010645493933502319529167304569 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (917227451191010645493933502319529167304569 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 917227451191010645493933502319529167304569 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 391707816302412738282193239075577506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (391707816302412738282193239075577506250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 391707816302412738282193239075577506250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (391707816302412738282193239075577506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (783415632604825476564386478151155012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (917227451191010645493933502319529167304569 : Int) * 1 * (783415632604825476564386478151155012500000 : Int) = (917227451191010645493933502319529167304569 : Int) * 391707816302412738282193239075577506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G008082P05LogArgument / pow2z (1 : Int)) = N3.frac (917227451191010645493933502319529167304569) (783415632604825476564386478151155012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (783415632604825476564386478151155012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 783415632604825476564386478151155012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (917227451191010645493933502319529167304569 : Int) * 3 ≤ (4 : Int) * 783415632604825476564386478151155012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 381980176846269969775745405646032548086293 rfl
  have hBridge42 : (q11EdgeS001G008082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (783415632604825476564386478151155012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 783415632604825476564386478151155012499999 rfl
  have hInt45 : (2 : Int) * 783415632604825476564386478151155012500000 ≤ (917227451191010645493933502319529167304569 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1184851088363380983353027550656277476913707 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G008082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G008082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G008082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 917227451191010645493933502319529167304569 : Int) - (Nat.log2 391707816302412738282193239075577506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G008082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G008082P05LogDown_exact : rdn (q11EdgeS001G008082P05LogArgument / pow2z q11EdgeS001G008082P05LogK) = q11EdgeS001G008082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G008082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G008082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G008082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P05LogArgument = N3.frac (917227451191010645493933502319529167304569) (391707816302412738282193239075577506250000) := rfl
  have hInt10 : (391707816302412738282193239075577506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (783415632604825476564386478151155012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (917227451191010645493933502319529167304569 : Int) * 1 * (783415632604825476564386478151155012500000 : Int) = (917227451191010645493933502319529167304569 : Int) * 391707816302412738282193239075577506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P05LogArgument / pow2z q11EdgeS001G008082P05LogK) = N3.frac (917227451191010645493933502319529167304569) (783415632604825476564386478151155012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (783415632604825476564386478151155012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1287314429183 : Int) * 783415632604825476564386478151155012500000 ≤ (917227451191010645493933502319529167304569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139952950760181600688370308369769764608544 rfl
  have hInt18 : (917227451191010645493933502319529167304569 : Int) * 1099511627776 < ((1287314429183 : Int)+1) * 783415632604825476564386478151155012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 643462681844643875876016169781385247891455 rfl
  have hBridge19 : (rdn (q11EdgeS001G008082P05LogArgument / pow2z q11EdgeS001G008082P05LogK)) = N3.frac (1287314429183) 1099511627776 := root129_rdn_cert (1287314429183 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G008082P05LogDown = N3.frac (1287314429183) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1287314429183 : Int) * 1099511627776 = (1287314429183 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G008082P05LogArgument / pow2z q11EdgeS001G008082P05LogK)) = q11EdgeS001G008082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G008082P05LogUp_exact : rup (q11EdgeS001G008082P05LogArgument / pow2z q11EdgeS001G008082P05LogK) = q11EdgeS001G008082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G008082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G008082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G008082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P05LogArgument = N3.frac (917227451191010645493933502319529167304569) (391707816302412738282193239075577506250000) := rfl
  have hInt10 : (391707816302412738282193239075577506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (783415632604825476564386478151155012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (917227451191010645493933502319529167304569 : Int) * 1 * (783415632604825476564386478151155012500000 : Int) = (917227451191010645493933502319529167304569 : Int) * 391707816302412738282193239075577506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P05LogArgument / pow2z q11EdgeS001G008082P05LogK) = N3.frac (917227451191010645493933502319529167304569) (783415632604825476564386478151155012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (783415632604825476564386478151155012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1287314429184 : Int)-1) * 783415632604825476564386478151155012500000 < (917227451191010645493933502319529167304569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139952950760181600688370308369769764608543 rfl
  have hInt18 : (917227451191010645493933502319529167304569 : Int) * 1099511627776 ≤ (1287314429184 : Int) * 783415632604825476564386478151155012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 643462681844643875876016169781385247891456 rfl
  have hBridge19 : (rup (q11EdgeS001G008082P05LogArgument / pow2z q11EdgeS001G008082P05LogK)) = N3.frac (1287314429184) 1099511627776 := root129_rup_cert (1287314429184 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G008082P05LogUp = N3.frac (5028571989) (4294967296) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1287314429184 : Int) * 4294967296 = (5028571989 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G008082P05LogArgument / pow2z q11EdgeS001G008082P05LogK)) = q11EdgeS001G008082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G008082P05LogY_exact : logCoordinate q11EdgeS001G008082P05LogDown = q11EdgeS001G008082P05LogY := by
  have hBridge1 : q11EdgeS001G008082P05LogDown = N3.frac (1287314429183) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1287314429183 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (187802801407 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G008082P05LogDown - (1 : Rat)) = N3.frac (187802801407) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1287314429183 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2386826056959 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G008082P05LogDown + (1 : Rat)) = N3.frac (2386826056959) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2386826056959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2386826056959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (187802801407 : Int) * 1099511627776 * (2386826056959 : Int) = (187802801407 : Int) * 1099511627776 * (2386826056959 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G008082P05LogDown - (1 : Rat)) / (q11EdgeS001G008082P05LogDown + (1 : Rat))) = N3.frac (187802801407) (2386826056959) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G008082P05LogDown = ((q11EdgeS001G008082P05LogDown - (1 : Rat)) / (q11EdgeS001G008082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G008082P05LogDown = N3.frac (187802801407) (2386826056959) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G008082P05LogY = N3.frac (187802801407) (2386826056959) := rfl
  have hInt23 : (2386826056959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2386826056959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (187802801407 : Int) * 2386826056959 = (187802801407 : Int) * 2386826056959 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G008082P05LogDown = q11EdgeS001G008082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G008082P05LogH0 : Rat := ((771695264079462584437083462291103909759471768896125282790819777570557215888584471834216638847890888795032237146901259085976324 : Rat) / 770100098001305995332641884755270751120181599581922317771142581020157807481440081790719747487234645872847231417538696164074795)
def q11EdgeS001G008082P05LogH1 : Rat := ((45227415733882217263087833966091614344498475823201667169219944049101731249310010337502302052998236121 : Rat) / 135177882110675881897462316351862060238630443178070859761005928183764840787394921745107238925401617195)
def q11EdgeS001G008082P05LogH2 : Rat := ((4766719896934577959426412965005285024164539406420406338041268271451232832544 : Rat) / 23728161909540229340816568161393405137804140652563902367253103837833906487595)
def q11EdgeS001G008082P05LogH3 : Rat := ((119577995289570360415795692265853924335270943757245 : Rat) / 833014482568062074470400405848692779803312450169199)
def q11EdgeS001G008082P05LogH4 : Rat := ((2332731626589250976526716 : Rat) / 20888774962654307545201497)
def q11EdgeS001G008082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G008082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G008082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G008082P05LogP1 : Rat := ((35269892216317081179649 : Rat) / 5696938626178447512327681)
def q11EdgeS001G008082P05LogP2 : Rat := ((1243965296950624228715985265898855601411763201 : Rat) / 32455109710443976927418197630468549862466718837761)
def q11EdgeS001G008082P05LogP3 : Rat := ((43874521944287388004530454917444922808235257600199896641558128296449 : Rat) / 184894768126287501357012219439429130943928368721277161303270938996108362241)
def q11EdgeS001G008082P05LogP4 : Rat := ((1547449660017454717022591046672879094364467621763066155893880347359769050178626535697766401 : Rat) / 1053334146316954923876329737806717352508808648140811894241604635198167590551129260351484978639493121)
def q11EdgeS001G008082P05LogP5 : Rat := ((54578382718992139711693345184803033718696008159661435389513111547269753889053746914012536491321896595763517173249 : Rat) / 6000779984425761002592014686404707151585830646092901177437474657299930967387844793174439590809620617191017387669132697382401)
def q11EdgeS001G008082P05LogP6 : Rat := ((1924973675839755561758510223248627945098762171699953398733268198460748621956933293076523849661548700731919579349525921850915062826009601 : Rat) / 34186075280473620545357451971834041603034489942766063879531856382986045434127473777209258782495712003127934980407626946677435327175573442447274542081)
theorem q11EdgeS001G008082P05LogH6_exact : hsum (q11EdgeS001G008082P05LogY ^ 2) 6 0 = q11EdgeS001G008082P05LogH6 := by
  have hBridge1 : q11EdgeS001G008082P05LogY = N3.frac (187802801407) (2386826056959) := rfl
  have hInt2 : (2386826056959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2386826056959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5696938626178447512327681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187802801407 : Int) * (187802801407 : Int) * (5696938626178447512327681 : Int) = (35269892216317081179649 : Int) * 2386826056959 * 2386826056959 := rfl
  have hBridge6 : (q11EdgeS001G008082P05LogY * q11EdgeS001G008082P05LogY) = N3.frac (35269892216317081179649) (5696938626178447512327681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P05LogY ^ 2) = (q11EdgeS001G008082P05LogY * q11EdgeS001G008082P05LogY) := pow_two q11EdgeS001G008082P05LogY
  have hBridge8 : (q11EdgeS001G008082P05LogY ^ 2) = N3.frac (35269892216317081179649) (5696938626178447512327681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G008082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G008082P05LogH5_exact : hsum (q11EdgeS001G008082P05LogY ^ 2) 5 1 = q11EdgeS001G008082P05LogH5 := by
  have hBridge1 : q11EdgeS001G008082P05LogY = N3.frac (187802801407) (2386826056959) := rfl
  have hInt2 : (2386826056959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2386826056959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5696938626178447512327681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187802801407 : Int) * (187802801407 : Int) * (5696938626178447512327681 : Int) = (35269892216317081179649 : Int) * 2386826056959 * 2386826056959 := rfl
  have hBridge6 : (q11EdgeS001G008082P05LogY * q11EdgeS001G008082P05LogY) = N3.frac (35269892216317081179649) (5696938626178447512327681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P05LogY ^ 2) = (q11EdgeS001G008082P05LogY * q11EdgeS001G008082P05LogY) := pow_two q11EdgeS001G008082P05LogY
  have hBridge8 : (q11EdgeS001G008082P05LogY ^ 2) = N3.frac (35269892216317081179649) (5696938626178447512327681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5696938626178447512327681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35269892216317081179649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5696938626178447512327681 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G008082P05LogY ^ 2) * q11EdgeS001G008082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G008082P05LogY ^ 2) * q11EdgeS001G008082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G008082P05LogY ^ 2) * q11EdgeS001G008082P05LogH6)) = q11EdgeS001G008082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082P05LogY ^ 2) 5 0 q11EdgeS001G008082P05LogH6 q11EdgeS001G008082P05LogH5 q11EdgeS001G008082P05LogH6_exact hBridge32
theorem q11EdgeS001G008082P05LogH4_exact : hsum (q11EdgeS001G008082P05LogY ^ 2) 4 2 = q11EdgeS001G008082P05LogH4 := by
  have hBridge1 : q11EdgeS001G008082P05LogY = N3.frac (187802801407) (2386826056959) := rfl
  have hInt2 : (2386826056959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2386826056959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5696938626178447512327681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187802801407 : Int) * (187802801407 : Int) * (5696938626178447512327681 : Int) = (35269892216317081179649 : Int) * 2386826056959 * 2386826056959 := rfl
  have hBridge6 : (q11EdgeS001G008082P05LogY * q11EdgeS001G008082P05LogY) = N3.frac (35269892216317081179649) (5696938626178447512327681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P05LogY ^ 2) = (q11EdgeS001G008082P05LogY * q11EdgeS001G008082P05LogY) := pow_two q11EdgeS001G008082P05LogY
  have hBridge8 : (q11EdgeS001G008082P05LogY ^ 2) = N3.frac (35269892216317081179649) (5696938626178447512327681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P05LogH4 = N3.frac (2332731626589250976526716) (20888774962654307545201497) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5696938626178447512327681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62666324887962922635604491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35269892216317081179649 : Int) * (1 : Int) * (62666324887962922635604491 : Int) = (35269892216317081179649 : Int) * 5696938626178447512327681 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G008082P05LogY ^ 2) * q11EdgeS001G008082P05LogH5) = N3.frac (35269892216317081179649) (62666324887962922635604491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62666324887962922635604491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20888774962654307545201497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62666324887962922635604491 + (35269892216317081179649 : Int) * 9) * (20888774962654307545201497 : Int) = (2332731626589250976526716 : Int) * 9 * 62666324887962922635604491 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G008082P05LogY ^ 2) * q11EdgeS001G008082P05LogH5)) = N3.frac (2332731626589250976526716) (20888774962654307545201497) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20888774962654307545201497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20888774962654307545201497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2332731626589250976526716 : Int) * 20888774962654307545201497 = (2332731626589250976526716 : Int) * 20888774962654307545201497 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G008082P05LogY ^ 2) * q11EdgeS001G008082P05LogH5)) = q11EdgeS001G008082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082P05LogY ^ 2) 4 1 q11EdgeS001G008082P05LogH5 q11EdgeS001G008082P05LogH4 q11EdgeS001G008082P05LogH5_exact hBridge32
theorem q11EdgeS001G008082P05LogH3_exact : hsum (q11EdgeS001G008082P05LogY ^ 2) 3 3 = q11EdgeS001G008082P05LogH3 := by
  have hBridge1 : q11EdgeS001G008082P05LogY = N3.frac (187802801407) (2386826056959) := rfl
  have hInt2 : (2386826056959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2386826056959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5696938626178447512327681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187802801407 : Int) * (187802801407 : Int) * (5696938626178447512327681 : Int) = (35269892216317081179649 : Int) * 2386826056959 * 2386826056959 := rfl
  have hBridge6 : (q11EdgeS001G008082P05LogY * q11EdgeS001G008082P05LogY) = N3.frac (35269892216317081179649) (5696938626178447512327681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P05LogY ^ 2) = (q11EdgeS001G008082P05LogY * q11EdgeS001G008082P05LogY) := pow_two q11EdgeS001G008082P05LogY
  have hBridge8 : (q11EdgeS001G008082P05LogY ^ 2) = N3.frac (35269892216317081179649) (5696938626178447512327681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P05LogH3 = N3.frac (119577995289570360415795692265853924335270943757245) (833014482568062074470400405848692779803312450169199) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082P05LogH4 = N3.frac (2332731626589250976526716) (20888774962654307545201497) := rfl
  have hInt19 : (5696938626178447512327681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20888774962654307545201497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (119002068938294582067200057978384682829044635738457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35269892216317081179649 : Int) * (2332731626589250976526716 : Int) * (119002068938294582067200057978384682829044635738457 : Int) = (82275193039396906942233469638463072318044002684 : Int) * 5696938626178447512327681 * 20888774962654307545201497 := rfl
  have hBridge23 : ((q11EdgeS001G008082P05LogY ^ 2) * q11EdgeS001G008082P05LogH4) = N3.frac (82275193039396906942233469638463072318044002684) (119002068938294582067200057978384682829044635738457) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (119002068938294582067200057978384682829044635738457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (833014482568062074470400405848692779803312450169199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 119002068938294582067200057978384682829044635738457 + (82275193039396906942233469638463072318044002684 : Int) * 7) * (833014482568062074470400405848692779803312450169199 : Int) = (119577995289570360415795692265853924335270943757245 : Int) * 7 * 119002068938294582067200057978384682829044635738457 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G008082P05LogY ^ 2) * q11EdgeS001G008082P05LogH4)) = N3.frac (119577995289570360415795692265853924335270943757245) (833014482568062074470400405848692779803312450169199) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (833014482568062074470400405848692779803312450169199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (833014482568062074470400405848692779803312450169199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (119577995289570360415795692265853924335270943757245 : Int) * 833014482568062074470400405848692779803312450169199 = (119577995289570360415795692265853924335270943757245 : Int) * 833014482568062074470400405848692779803312450169199 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G008082P05LogY ^ 2) * q11EdgeS001G008082P05LogH4)) = q11EdgeS001G008082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082P05LogY ^ 2) 3 2 q11EdgeS001G008082P05LogH4 q11EdgeS001G008082P05LogH3 q11EdgeS001G008082P05LogH4_exact hBridge32
theorem q11EdgeS001G008082P05LogH2_exact : hsum (q11EdgeS001G008082P05LogY ^ 2) 2 4 = q11EdgeS001G008082P05LogH2 := by
  have hBridge1 : q11EdgeS001G008082P05LogY = N3.frac (187802801407) (2386826056959) := rfl
  have hInt2 : (2386826056959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2386826056959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5696938626178447512327681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187802801407 : Int) * (187802801407 : Int) * (5696938626178447512327681 : Int) = (35269892216317081179649 : Int) * 2386826056959 * 2386826056959 := rfl
  have hBridge6 : (q11EdgeS001G008082P05LogY * q11EdgeS001G008082P05LogY) = N3.frac (35269892216317081179649) (5696938626178447512327681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P05LogY ^ 2) = (q11EdgeS001G008082P05LogY * q11EdgeS001G008082P05LogY) := pow_two q11EdgeS001G008082P05LogY
  have hBridge8 : (q11EdgeS001G008082P05LogY ^ 2) = N3.frac (35269892216317081179649) (5696938626178447512327681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P05LogH2 = N3.frac (4766719896934577959426412965005285024164539406420406338041268271451232832544) (23728161909540229340816568161393405137804140652563902367253103837833906487595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082P05LogH3 = N3.frac (119577995289570360415795692265853924335270943757245) (833014482568062074470400405848692779803312450169199) := rfl
  have hInt19 : (5696938626178447512327681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (833014482568062074470400405848692779803312450169199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4745632381908045868163313632278681027560828130512780473450620767566781297519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35269892216317081179649 : Int) * (119577995289570360415795692265853924335270943757245 : Int) * (4745632381908045868163313632278681027560828130512780473450620767566781297519 : Int) = (4217503005306418252619866545320799320742255181525172918129500776890307005 : Int) * 5696938626178447512327681 * 833014482568062074470400405848692779803312450169199 := rfl
  have hBridge23 : ((q11EdgeS001G008082P05LogY ^ 2) * q11EdgeS001G008082P05LogH3) = N3.frac (4217503005306418252619866545320799320742255181525172918129500776890307005) (4745632381908045868163313632278681027560828130512780473450620767566781297519) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4745632381908045868163313632278681027560828130512780473450620767566781297519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23728161909540229340816568161393405137804140652563902367253103837833906487595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4745632381908045868163313632278681027560828130512780473450620767566781297519 + (4217503005306418252619866545320799320742255181525172918129500776890307005 : Int) * 5) * (23728161909540229340816568161393405137804140652563902367253103837833906487595 : Int) = (4766719896934577959426412965005285024164539406420406338041268271451232832544 : Int) * 5 * 4745632381908045868163313632278681027560828130512780473450620767566781297519 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G008082P05LogY ^ 2) * q11EdgeS001G008082P05LogH3)) = N3.frac (4766719896934577959426412965005285024164539406420406338041268271451232832544) (23728161909540229340816568161393405137804140652563902367253103837833906487595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23728161909540229340816568161393405137804140652563902367253103837833906487595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23728161909540229340816568161393405137804140652563902367253103837833906487595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4766719896934577959426412965005285024164539406420406338041268271451232832544 : Int) * 23728161909540229340816568161393405137804140652563902367253103837833906487595 = (4766719896934577959426412965005285024164539406420406338041268271451232832544 : Int) * 23728161909540229340816568161393405137804140652563902367253103837833906487595 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G008082P05LogY ^ 2) * q11EdgeS001G008082P05LogH3)) = q11EdgeS001G008082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082P05LogY ^ 2) 2 3 q11EdgeS001G008082P05LogH3 q11EdgeS001G008082P05LogH2 q11EdgeS001G008082P05LogH3_exact hBridge32
theorem q11EdgeS001G008082P05LogH1_exact : hsum (q11EdgeS001G008082P05LogY ^ 2) 1 5 = q11EdgeS001G008082P05LogH1 := by
  have hBridge1 : q11EdgeS001G008082P05LogY = N3.frac (187802801407) (2386826056959) := rfl
  have hInt2 : (2386826056959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2386826056959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5696938626178447512327681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187802801407 : Int) * (187802801407 : Int) * (5696938626178447512327681 : Int) = (35269892216317081179649 : Int) * 2386826056959 * 2386826056959 := rfl
  have hBridge6 : (q11EdgeS001G008082P05LogY * q11EdgeS001G008082P05LogY) = N3.frac (35269892216317081179649) (5696938626178447512327681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P05LogY ^ 2) = (q11EdgeS001G008082P05LogY * q11EdgeS001G008082P05LogY) := pow_two q11EdgeS001G008082P05LogY
  have hBridge8 : (q11EdgeS001G008082P05LogY ^ 2) = N3.frac (35269892216317081179649) (5696938626178447512327681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P05LogH1 = N3.frac (45227415733882217263087833966091614344498475823201667169219944049101731249310010337502302052998236121) (135177882110675881897462316351862060238630443178070859761005928183764840787394921745107238925401617195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082P05LogH2 = N3.frac (4766719896934577959426412965005285024164539406420406338041268271451232832544) (23728161909540229340816568161393405137804140652563902367253103837833906487595) := rfl
  have hInt19 : (5696938626178447512327681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23728161909540229340816568161393405137804140652563902367253103837833906487595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (135177882110675881897462316351862060238630443178070859761005928183764840787394921745107238925401617195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35269892216317081179649 : Int) * (4766719896934577959426412965005285024164539406420406338041268271451232832544 : Int) * (135177882110675881897462316351862060238630443178070859761005928183764840787394921745107238925401617195 : Int) = (168121696990256630600395182137594264954994763844713915551301321180117653511703089133222411197697056 : Int) * 5696938626178447512327681 * 23728161909540229340816568161393405137804140652563902367253103837833906487595 := rfl
  have hBridge23 : ((q11EdgeS001G008082P05LogY ^ 2) * q11EdgeS001G008082P05LogH2) = N3.frac (168121696990256630600395182137594264954994763844713915551301321180117653511703089133222411197697056) (135177882110675881897462316351862060238630443178070859761005928183764840787394921745107238925401617195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (135177882110675881897462316351862060238630443178070859761005928183764840787394921745107238925401617195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (135177882110675881897462316351862060238630443178070859761005928183764840787394921745107238925401617195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 135177882110675881897462316351862060238630443178070859761005928183764840787394921745107238925401617195 + (168121696990256630600395182137594264954994763844713915551301321180117653511703089133222411197697056 : Int) * 3) * (135177882110675881897462316351862060238630443178070859761005928183764840787394921745107238925401617195 : Int) = (45227415733882217263087833966091614344498475823201667169219944049101731249310010337502302052998236121 : Int) * 3 * 135177882110675881897462316351862060238630443178070859761005928183764840787394921745107238925401617195 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G008082P05LogY ^ 2) * q11EdgeS001G008082P05LogH2)) = N3.frac (45227415733882217263087833966091614344498475823201667169219944049101731249310010337502302052998236121) (135177882110675881897462316351862060238630443178070859761005928183764840787394921745107238925401617195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (135177882110675881897462316351862060238630443178070859761005928183764840787394921745107238925401617195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (135177882110675881897462316351862060238630443178070859761005928183764840787394921745107238925401617195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (45227415733882217263087833966091614344498475823201667169219944049101731249310010337502302052998236121 : Int) * 135177882110675881897462316351862060238630443178070859761005928183764840787394921745107238925401617195 = (45227415733882217263087833966091614344498475823201667169219944049101731249310010337502302052998236121 : Int) * 135177882110675881897462316351862060238630443178070859761005928183764840787394921745107238925401617195 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G008082P05LogY ^ 2) * q11EdgeS001G008082P05LogH2)) = q11EdgeS001G008082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082P05LogY ^ 2) 1 4 q11EdgeS001G008082P05LogH2 q11EdgeS001G008082P05LogH1 q11EdgeS001G008082P05LogH2_exact hBridge32
theorem q11EdgeS001G008082P05LogH0_exact : hsum (q11EdgeS001G008082P05LogY ^ 2) 0 6 = q11EdgeS001G008082P05LogH0 := by
  have hBridge1 : q11EdgeS001G008082P05LogY = N3.frac (187802801407) (2386826056959) := rfl
  have hInt2 : (2386826056959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2386826056959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5696938626178447512327681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187802801407 : Int) * (187802801407 : Int) * (5696938626178447512327681 : Int) = (35269892216317081179649 : Int) * 2386826056959 * 2386826056959 := rfl
  have hBridge6 : (q11EdgeS001G008082P05LogY * q11EdgeS001G008082P05LogY) = N3.frac (35269892216317081179649) (5696938626178447512327681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P05LogY ^ 2) = (q11EdgeS001G008082P05LogY * q11EdgeS001G008082P05LogY) := pow_two q11EdgeS001G008082P05LogY
  have hBridge8 : (q11EdgeS001G008082P05LogY ^ 2) = N3.frac (35269892216317081179649) (5696938626178447512327681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082P05LogH0 = N3.frac (771695264079462584437083462291103909759471768896125282790819777570557215888584471834216638847890888795032237146901259085976324) (770100098001305995332641884755270751120181599581922317771142581020157807481440081790719747487234645872847231417538696164074795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082P05LogH1 = N3.frac (45227415733882217263087833966091614344498475823201667169219944049101731249310010337502302052998236121) (135177882110675881897462316351862060238630443178070859761005928183764840787394921745107238925401617195) := rfl
  have hInt19 : (5696938626178447512327681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (135177882110675881897462316351862060238630443178070859761005928183764840787394921745107238925401617195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (770100098001305995332641884755270751120181599581922317771142581020157807481440081790719747487234645872847231417538696164074795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35269892216317081179649 : Int) * (45227415733882217263087833966091614344498475823201667169219944049101731249310010337502302052998236121 : Int) * (770100098001305995332641884755270751120181599581922317771142581020157807481440081790719747487234645872847231417538696164074795 : Int) = (1595166078156589104441577535833158639290169314202965019677196550399408407144390043496891360656242922185005729362562921901529 : Int) * 5696938626178447512327681 * 135177882110675881897462316351862060238630443178070859761005928183764840787394921745107238925401617195 := rfl
  have hBridge23 : ((q11EdgeS001G008082P05LogY ^ 2) * q11EdgeS001G008082P05LogH1) = N3.frac (1595166078156589104441577535833158639290169314202965019677196550399408407144390043496891360656242922185005729362562921901529) (770100098001305995332641884755270751120181599581922317771142581020157807481440081790719747487234645872847231417538696164074795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (770100098001305995332641884755270751120181599581922317771142581020157807481440081790719747487234645872847231417538696164074795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (770100098001305995332641884755270751120181599581922317771142581020157807481440081790719747487234645872847231417538696164074795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 770100098001305995332641884755270751120181599581922317771142581020157807481440081790719747487234645872847231417538696164074795 + (1595166078156589104441577535833158639290169314202965019677196550399408407144390043496891360656242922185005729362562921901529 : Int) * 1) * (770100098001305995332641884755270751120181599581922317771142581020157807481440081790719747487234645872847231417538696164074795 : Int) = (771695264079462584437083462291103909759471768896125282790819777570557215888584471834216638847890888795032237146901259085976324 : Int) * 1 * 770100098001305995332641884755270751120181599581922317771142581020157807481440081790719747487234645872847231417538696164074795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G008082P05LogY ^ 2) * q11EdgeS001G008082P05LogH1)) = N3.frac (771695264079462584437083462291103909759471768896125282790819777570557215888584471834216638847890888795032237146901259085976324) (770100098001305995332641884755270751120181599581922317771142581020157807481440081790719747487234645872847231417538696164074795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (770100098001305995332641884755270751120181599581922317771142581020157807481440081790719747487234645872847231417538696164074795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (770100098001305995332641884755270751120181599581922317771142581020157807481440081790719747487234645872847231417538696164074795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (771695264079462584437083462291103909759471768896125282790819777570557215888584471834216638847890888795032237146901259085976324 : Int) * 770100098001305995332641884755270751120181599581922317771142581020157807481440081790719747487234645872847231417538696164074795 = (771695264079462584437083462291103909759471768896125282790819777570557215888584471834216638847890888795032237146901259085976324 : Int) * 770100098001305995332641884755270751120181599581922317771142581020157807481440081790719747487234645872847231417538696164074795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G008082P05LogY ^ 2) * q11EdgeS001G008082P05LogH1)) = q11EdgeS001G008082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082P05LogY ^ 2) 0 5 q11EdgeS001G008082P05LogH1 q11EdgeS001G008082P05LogH0 q11EdgeS001G008082P05LogH1_exact hBridge32
theorem q11EdgeS001G008082P05LogP0_exact : (q11EdgeS001G008082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G008082P05LogP0 := by
  have hBridge1 : q11EdgeS001G008082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G008082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G008082P05LogP1_exact : (q11EdgeS001G008082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G008082P05LogP1 := by
  have hBridge1 : q11EdgeS001G008082P05LogP1 = N3.frac (35269892216317081179649) (5696938626178447512327681) := rfl
  have hBridge2 : q11EdgeS001G008082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G008082P05LogY = N3.frac (187802801407) (2386826056959) := rfl
  have hInt4 : (2386826056959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2386826056959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5696938626178447512327681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (187802801407 : Int) * (187802801407 : Int) * (5696938626178447512327681 : Int) = (35269892216317081179649 : Int) * 2386826056959 * 2386826056959 := rfl
  have hBridge8 : (q11EdgeS001G008082P05LogY * q11EdgeS001G008082P05LogY) = N3.frac (35269892216317081179649) (5696938626178447512327681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P05LogY ^ 2) = (q11EdgeS001G008082P05LogY * q11EdgeS001G008082P05LogY) := pow_two q11EdgeS001G008082P05LogY
  have hBridge10 : (q11EdgeS001G008082P05LogY ^ 2) = N3.frac (35269892216317081179649) (5696938626178447512327681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5696938626178447512327681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5696938626178447512327681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (35269892216317081179649 : Int) * (5696938626178447512327681 : Int) = (35269892216317081179649 : Int) * 1 * 5696938626178447512327681 := rfl
  have hBridge15 : (q11EdgeS001G008082P05LogP0 * (q11EdgeS001G008082P05LogY ^ 2)) = N3.frac (35269892216317081179649) (5696938626178447512327681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5696938626178447512327681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5696938626178447512327681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35269892216317081179649 : Int) * 5696938626178447512327681 = (35269892216317081179649 : Int) * 5696938626178447512327681 := rfl
  have hBridge19 : (q11EdgeS001G008082P05LogP0 * (q11EdgeS001G008082P05LogY ^ 2)) = q11EdgeS001G008082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P05LogY ^ 2) 0 q11EdgeS001G008082P05LogP0 q11EdgeS001G008082P05LogP1 q11EdgeS001G008082P05LogP0_exact hBridge19
theorem q11EdgeS001G008082P05LogP2_exact : (q11EdgeS001G008082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G008082P05LogP2 := by
  have hBridge1 : q11EdgeS001G008082P05LogP2 = N3.frac (1243965296950624228715985265898855601411763201) (32455109710443976927418197630468549862466718837761) := rfl
  have hBridge2 : q11EdgeS001G008082P05LogP1 = N3.frac (35269892216317081179649) (5696938626178447512327681) := rfl
  have hBridge3 : q11EdgeS001G008082P05LogY = N3.frac (187802801407) (2386826056959) := rfl
  have hInt4 : (2386826056959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2386826056959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5696938626178447512327681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (187802801407 : Int) * (187802801407 : Int) * (5696938626178447512327681 : Int) = (35269892216317081179649 : Int) * 2386826056959 * 2386826056959 := rfl
  have hBridge8 : (q11EdgeS001G008082P05LogY * q11EdgeS001G008082P05LogY) = N3.frac (35269892216317081179649) (5696938626178447512327681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P05LogY ^ 2) = (q11EdgeS001G008082P05LogY * q11EdgeS001G008082P05LogY) := pow_two q11EdgeS001G008082P05LogY
  have hBridge10 : (q11EdgeS001G008082P05LogY ^ 2) = N3.frac (35269892216317081179649) (5696938626178447512327681) := hBridge9.trans hBridge8
  have hInt11 : (5696938626178447512327681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5696938626178447512327681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32455109710443976927418197630468549862466718837761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35269892216317081179649 : Int) * (35269892216317081179649 : Int) * (32455109710443976927418197630468549862466718837761 : Int) = (1243965296950624228715985265898855601411763201 : Int) * 5696938626178447512327681 * 5696938626178447512327681 := rfl
  have hBridge15 : (q11EdgeS001G008082P05LogP1 * (q11EdgeS001G008082P05LogY ^ 2)) = N3.frac (1243965296950624228715985265898855601411763201) (32455109710443976927418197630468549862466718837761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32455109710443976927418197630468549862466718837761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32455109710443976927418197630468549862466718837761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1243965296950624228715985265898855601411763201 : Int) * 32455109710443976927418197630468549862466718837761 = (1243965296950624228715985265898855601411763201 : Int) * 32455109710443976927418197630468549862466718837761 := rfl
  have hBridge19 : (q11EdgeS001G008082P05LogP1 * (q11EdgeS001G008082P05LogY ^ 2)) = q11EdgeS001G008082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P05LogY ^ 2) 1 q11EdgeS001G008082P05LogP1 q11EdgeS001G008082P05LogP2 q11EdgeS001G008082P05LogP1_exact hBridge19
theorem q11EdgeS001G008082P05LogP3_exact : (q11EdgeS001G008082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G008082P05LogP3 := by
  have hBridge1 : q11EdgeS001G008082P05LogP3 = N3.frac (43874521944287388004530454917444922808235257600199896641558128296449) (184894768126287501357012219439429130943928368721277161303270938996108362241) := rfl
  have hBridge2 : q11EdgeS001G008082P05LogP2 = N3.frac (1243965296950624228715985265898855601411763201) (32455109710443976927418197630468549862466718837761) := rfl
  have hBridge3 : q11EdgeS001G008082P05LogY = N3.frac (187802801407) (2386826056959) := rfl
  have hInt4 : (2386826056959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2386826056959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5696938626178447512327681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (187802801407 : Int) * (187802801407 : Int) * (5696938626178447512327681 : Int) = (35269892216317081179649 : Int) * 2386826056959 * 2386826056959 := rfl
  have hBridge8 : (q11EdgeS001G008082P05LogY * q11EdgeS001G008082P05LogY) = N3.frac (35269892216317081179649) (5696938626178447512327681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P05LogY ^ 2) = (q11EdgeS001G008082P05LogY * q11EdgeS001G008082P05LogY) := pow_two q11EdgeS001G008082P05LogY
  have hBridge10 : (q11EdgeS001G008082P05LogY ^ 2) = N3.frac (35269892216317081179649) (5696938626178447512327681) := hBridge9.trans hBridge8
  have hInt11 : (32455109710443976927418197630468549862466718837761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5696938626178447512327681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (184894768126287501357012219439429130943928368721277161303270938996108362241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1243965296950624228715985265898855601411763201 : Int) * (35269892216317081179649 : Int) * (184894768126287501357012219439429130943928368721277161303270938996108362241 : Int) = (43874521944287388004530454917444922808235257600199896641558128296449 : Int) * 32455109710443976927418197630468549862466718837761 * 5696938626178447512327681 := rfl
  have hBridge15 : (q11EdgeS001G008082P05LogP2 * (q11EdgeS001G008082P05LogY ^ 2)) = N3.frac (43874521944287388004530454917444922808235257600199896641558128296449) (184894768126287501357012219439429130943928368721277161303270938996108362241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (184894768126287501357012219439429130943928368721277161303270938996108362241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (184894768126287501357012219439429130943928368721277161303270938996108362241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43874521944287388004530454917444922808235257600199896641558128296449 : Int) * 184894768126287501357012219439429130943928368721277161303270938996108362241 = (43874521944287388004530454917444922808235257600199896641558128296449 : Int) * 184894768126287501357012219439429130943928368721277161303270938996108362241 := rfl
  have hBridge19 : (q11EdgeS001G008082P05LogP2 * (q11EdgeS001G008082P05LogY ^ 2)) = q11EdgeS001G008082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P05LogY ^ 2) 2 q11EdgeS001G008082P05LogP2 q11EdgeS001G008082P05LogP3 q11EdgeS001G008082P05LogP2_exact hBridge19
theorem q11EdgeS001G008082P05LogP4_exact : (q11EdgeS001G008082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G008082P05LogP4 := by
  have hBridge1 : q11EdgeS001G008082P05LogP4 = N3.frac (1547449660017454717022591046672879094364467621763066155893880347359769050178626535697766401) (1053334146316954923876329737806717352508808648140811894241604635198167590551129260351484978639493121) := rfl
  have hBridge2 : q11EdgeS001G008082P05LogP3 = N3.frac (43874521944287388004530454917444922808235257600199896641558128296449) (184894768126287501357012219439429130943928368721277161303270938996108362241) := rfl
  have hBridge3 : q11EdgeS001G008082P05LogY = N3.frac (187802801407) (2386826056959) := rfl
  have hInt4 : (2386826056959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2386826056959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5696938626178447512327681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (187802801407 : Int) * (187802801407 : Int) * (5696938626178447512327681 : Int) = (35269892216317081179649 : Int) * 2386826056959 * 2386826056959 := rfl
  have hBridge8 : (q11EdgeS001G008082P05LogY * q11EdgeS001G008082P05LogY) = N3.frac (35269892216317081179649) (5696938626178447512327681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P05LogY ^ 2) = (q11EdgeS001G008082P05LogY * q11EdgeS001G008082P05LogY) := pow_two q11EdgeS001G008082P05LogY
  have hBridge10 : (q11EdgeS001G008082P05LogY ^ 2) = N3.frac (35269892216317081179649) (5696938626178447512327681) := hBridge9.trans hBridge8
  have hInt11 : (184894768126287501357012219439429130943928368721277161303270938996108362241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5696938626178447512327681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1053334146316954923876329737806717352508808648140811894241604635198167590551129260351484978639493121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43874521944287388004530454917444922808235257600199896641558128296449 : Int) * (35269892216317081179649 : Int) * (1053334146316954923876329737806717352508808648140811894241604635198167590551129260351484978639493121 : Int) = (1547449660017454717022591046672879094364467621763066155893880347359769050178626535697766401 : Int) * 184894768126287501357012219439429130943928368721277161303270938996108362241 * 5696938626178447512327681 := rfl
  have hBridge15 : (q11EdgeS001G008082P05LogP3 * (q11EdgeS001G008082P05LogY ^ 2)) = N3.frac (1547449660017454717022591046672879094364467621763066155893880347359769050178626535697766401) (1053334146316954923876329737806717352508808648140811894241604635198167590551129260351484978639493121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1053334146316954923876329737806717352508808648140811894241604635198167590551129260351484978639493121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1053334146316954923876329737806717352508808648140811894241604635198167590551129260351484978639493121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1547449660017454717022591046672879094364467621763066155893880347359769050178626535697766401 : Int) * 1053334146316954923876329737806717352508808648140811894241604635198167590551129260351484978639493121 = (1547449660017454717022591046672879094364467621763066155893880347359769050178626535697766401 : Int) * 1053334146316954923876329737806717352508808648140811894241604635198167590551129260351484978639493121 := rfl
  have hBridge19 : (q11EdgeS001G008082P05LogP3 * (q11EdgeS001G008082P05LogY ^ 2)) = q11EdgeS001G008082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P05LogY ^ 2) 3 q11EdgeS001G008082P05LogP3 q11EdgeS001G008082P05LogP4 q11EdgeS001G008082P05LogP3_exact hBridge19
theorem q11EdgeS001G008082P05LogP5_exact : (q11EdgeS001G008082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G008082P05LogP5 := by
  have hBridge1 : q11EdgeS001G008082P05LogP5 = N3.frac (54578382718992139711693345184803033718696008159661435389513111547269753889053746914012536491321896595763517173249) (6000779984425761002592014686404707151585830646092901177437474657299930967387844793174439590809620617191017387669132697382401) := rfl
  have hBridge2 : q11EdgeS001G008082P05LogP4 = N3.frac (1547449660017454717022591046672879094364467621763066155893880347359769050178626535697766401) (1053334146316954923876329737806717352508808648140811894241604635198167590551129260351484978639493121) := rfl
  have hBridge3 : q11EdgeS001G008082P05LogY = N3.frac (187802801407) (2386826056959) := rfl
  have hInt4 : (2386826056959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2386826056959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5696938626178447512327681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (187802801407 : Int) * (187802801407 : Int) * (5696938626178447512327681 : Int) = (35269892216317081179649 : Int) * 2386826056959 * 2386826056959 := rfl
  have hBridge8 : (q11EdgeS001G008082P05LogY * q11EdgeS001G008082P05LogY) = N3.frac (35269892216317081179649) (5696938626178447512327681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P05LogY ^ 2) = (q11EdgeS001G008082P05LogY * q11EdgeS001G008082P05LogY) := pow_two q11EdgeS001G008082P05LogY
  have hBridge10 : (q11EdgeS001G008082P05LogY ^ 2) = N3.frac (35269892216317081179649) (5696938626178447512327681) := hBridge9.trans hBridge8
  have hInt11 : (1053334146316954923876329737806717352508808648140811894241604635198167590551129260351484978639493121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5696938626178447512327681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6000779984425761002592014686404707151585830646092901177437474657299930967387844793174439590809620617191017387669132697382401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1547449660017454717022591046672879094364467621763066155893880347359769050178626535697766401 : Int) * (35269892216317081179649 : Int) * (6000779984425761002592014686404707151585830646092901177437474657299930967387844793174439590809620617191017387669132697382401 : Int) = (54578382718992139711693345184803033718696008159661435389513111547269753889053746914012536491321896595763517173249 : Int) * 1053334146316954923876329737806717352508808648140811894241604635198167590551129260351484978639493121 * 5696938626178447512327681 := rfl
  have hBridge15 : (q11EdgeS001G008082P05LogP4 * (q11EdgeS001G008082P05LogY ^ 2)) = N3.frac (54578382718992139711693345184803033718696008159661435389513111547269753889053746914012536491321896595763517173249) (6000779984425761002592014686404707151585830646092901177437474657299930967387844793174439590809620617191017387669132697382401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6000779984425761002592014686404707151585830646092901177437474657299930967387844793174439590809620617191017387669132697382401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6000779984425761002592014686404707151585830646092901177437474657299930967387844793174439590809620617191017387669132697382401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (54578382718992139711693345184803033718696008159661435389513111547269753889053746914012536491321896595763517173249 : Int) * 6000779984425761002592014686404707151585830646092901177437474657299930967387844793174439590809620617191017387669132697382401 = (54578382718992139711693345184803033718696008159661435389513111547269753889053746914012536491321896595763517173249 : Int) * 6000779984425761002592014686404707151585830646092901177437474657299930967387844793174439590809620617191017387669132697382401 := rfl
  have hBridge19 : (q11EdgeS001G008082P05LogP4 * (q11EdgeS001G008082P05LogY ^ 2)) = q11EdgeS001G008082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P05LogY ^ 2) 4 q11EdgeS001G008082P05LogP4 q11EdgeS001G008082P05LogP5 q11EdgeS001G008082P05LogP4_exact hBridge19
theorem q11EdgeS001G008082P05LogP6_exact : (q11EdgeS001G008082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G008082P05LogP6 := by
  have hBridge1 : q11EdgeS001G008082P05LogP6 = N3.frac (1924973675839755561758510223248627945098762171699953398733268198460748621956933293076523849661548700731919579349525921850915062826009601) (34186075280473620545357451971834041603034489942766063879531856382986045434127473777209258782495712003127934980407626946677435327175573442447274542081) := rfl
  have hBridge2 : q11EdgeS001G008082P05LogP5 = N3.frac (54578382718992139711693345184803033718696008159661435389513111547269753889053746914012536491321896595763517173249) (6000779984425761002592014686404707151585830646092901177437474657299930967387844793174439590809620617191017387669132697382401) := rfl
  have hBridge3 : q11EdgeS001G008082P05LogY = N3.frac (187802801407) (2386826056959) := rfl
  have hInt4 : (2386826056959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2386826056959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5696938626178447512327681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (187802801407 : Int) * (187802801407 : Int) * (5696938626178447512327681 : Int) = (35269892216317081179649 : Int) * 2386826056959 * 2386826056959 := rfl
  have hBridge8 : (q11EdgeS001G008082P05LogY * q11EdgeS001G008082P05LogY) = N3.frac (35269892216317081179649) (5696938626178447512327681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P05LogY ^ 2) = (q11EdgeS001G008082P05LogY * q11EdgeS001G008082P05LogY) := pow_two q11EdgeS001G008082P05LogY
  have hBridge10 : (q11EdgeS001G008082P05LogY ^ 2) = N3.frac (35269892216317081179649) (5696938626178447512327681) := hBridge9.trans hBridge8
  have hInt11 : (6000779984425761002592014686404707151585830646092901177437474657299930967387844793174439590809620617191017387669132697382401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5696938626178447512327681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (34186075280473620545357451971834041603034489942766063879531856382986045434127473777209258782495712003127934980407626946677435327175573442447274542081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54578382718992139711693345184803033718696008159661435389513111547269753889053746914012536491321896595763517173249 : Int) * (35269892216317081179649 : Int) * (34186075280473620545357451971834041603034489942766063879531856382986045434127473777209258782495712003127934980407626946677435327175573442447274542081 : Int) = (1924973675839755561758510223248627945098762171699953398733268198460748621956933293076523849661548700731919579349525921850915062826009601 : Int) * 6000779984425761002592014686404707151585830646092901177437474657299930967387844793174439590809620617191017387669132697382401 * 5696938626178447512327681 := rfl
  have hBridge15 : (q11EdgeS001G008082P05LogP5 * (q11EdgeS001G008082P05LogY ^ 2)) = N3.frac (1924973675839755561758510223248627945098762171699953398733268198460748621956933293076523849661548700731919579349525921850915062826009601) (34186075280473620545357451971834041603034489942766063879531856382986045434127473777209258782495712003127934980407626946677435327175573442447274542081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34186075280473620545357451971834041603034489942766063879531856382986045434127473777209258782495712003127934980407626946677435327175573442447274542081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (34186075280473620545357451971834041603034489942766063879531856382986045434127473777209258782495712003127934980407626946677435327175573442447274542081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1924973675839755561758510223248627945098762171699953398733268198460748621956933293076523849661548700731919579349525921850915062826009601 : Int) * 34186075280473620545357451971834041603034489942766063879531856382986045434127473777209258782495712003127934980407626946677435327175573442447274542081 = (1924973675839755561758510223248627945098762171699953398733268198460748621956933293076523849661548700731919579349525921850915062826009601 : Int) * 34186075280473620545357451971834041603034489942766063879531856382986045434127473777209258782495712003127934980407626946677435327175573442447274542081 := rfl
  have hBridge19 : (q11EdgeS001G008082P05LogP5 * (q11EdgeS001G008082P05LogY ^ 2)) = q11EdgeS001G008082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P05LogY ^ 2) 5 q11EdgeS001G008082P05LogP5 q11EdgeS001G008082P05LogP6 q11EdgeS001G008082P05LogP5_exact hBridge19
def q11EdgeS001G008082P05LogPositive : QI := ⟨((935507686769 : Rat) / 1099511627776), ((935507686771 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G008082P05LogPositive_exact : logPos q11EdgeS001G008082P05LogArgument q11EdgeS001G008082P05LogK = q11EdgeS001G008082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G008082P05LogArgument q11EdgeS001G008082P05LogK q11EdgeS001G008082P05LogDown q11EdgeS001G008082P05LogUp q11EdgeS001G008082P05LogY q11EdgeS001G008082P05LogH0 q11EdgeS001G008082P05LogP6 q11EdgeS001G008082P05LogPositive
    q11EdgeS001G008082P05LogDown_exact q11EdgeS001G008082P05LogUp_exact q11EdgeS001G008082P05LogY_exact q11EdgeS001G008082P05LogH0_exact q11EdgeS001G008082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P05LogDown = N3.frac (1287314429183) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G008082P05LogUp = N3.frac (5028571989) (4294967296) := rfl
  have hBridge6 : q11EdgeS001G008082P05LogY = N3.frac (187802801407) (2386826056959) := rfl
  have hBridge7 : q11EdgeS001G008082P05LogH0 = N3.frac (771695264079462584437083462291103909759471768896125282790819777570557215888584471834216638847890888795032237146901259085976324) (770100098001305995332641884755270751120181599581922317771142581020157807481440081790719747487234645872847231417538696164074795) := rfl
  have hBridge8 : q11EdgeS001G008082P05LogP6 = N3.frac (1924973675839755561758510223248627945098762171699953398733268198460748621956933293076523849661548700731919579349525921850915062826009601) (34186075280473620545357451971834041603034489942766063879531856382986045434127473777209258782495712003127934980407626946677435327175573442447274542081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1287314429183 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287314429182 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G008082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2386826056959 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2386826056958 rfl
  have hInt15 : (0 : Int) * 2386826056959 ≤ (187802801407 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187802801407 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G008082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2386826056959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (770100098001305995332641884755270751120181599581922317771142581020157807481440081790719747487234645872847231417538696164074795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1838094980376196665672216487374832979588645279658145048623138460012529451326864260995562070733572417995502660246903670322100581460206248405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (187802801407 : Int) * (771695264079462584437083462291103909759471768896125282790819777570557215888584471834216638847890888795032237146901259085976324 : Int) * (1838094980376196665672216487374832979588645279658145048623138460012529451326864260995562070733572417995502660246903670322100581460206248405 : Int) = (144926532426637732412324554354940160787359325751222016095756041409811269745854654602225372452965493869178160761062425445561865914875887868 : Int) * 2386826056959 * 770100098001305995332641884755270751120181599581922317771142581020157807481440081790719747487234645872847231417538696164074795 := rfl
  have hBridge21 : (q11EdgeS001G008082P05LogY * q11EdgeS001G008082P05LogH0) = N3.frac (144926532426637732412324554354940160787359325751222016095756041409811269745854654602225372452965493869178160761062425445561865914875887868) (1838094980376196665672216487374832979588645279658145048623138460012529451326864260995562070733572417995502660246903670322100581460206248405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1838094980376196665672216487374832979588645279658145048623138460012529451326864260995562070733572417995502660246903670322100581460206248405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1838094980376196665672216487374832979588645279658145048623138460012529451326864260995562070733572417995502660246903670322100581460206248405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (144926532426637732412324554354940160787359325751222016095756041409811269745854654602225372452965493869178160761062425445561865914875887868 : Int) * (1838094980376196665672216487374832979588645279658145048623138460012529451326864260995562070733572417995502660246903670322100581460206248405 : Int) = (289853064853275464824649108709880321574718651502444032191512082819622539491709309204450744905930987738356321522124850891123731829751775736 : Int) * 1 * 1838094980376196665672216487374832979588645279658145048623138460012529451326864260995562070733572417995502660246903670322100581460206248405 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G008082P05LogY * q11EdgeS001G008082P05LogH0)) = N3.frac (289853064853275464824649108709880321574718651502444032191512082819622539491709309204450744905930987738356321522124850891123731829751775736) (1838094980376196665672216487374832979588645279658145048623138460012529451326864260995562070733572417995502660246903670322100581460206248405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2386826056959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34186075280473620545357451971834041603034489942766063879531856382986045434127473777209258782495712003127934980407626946677435327175573442447274542081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (81596215264596391732290298303139865046899575159374065835339735157432058597858903608228045178851281289751096523710463143668339508021204057936146214531335548391679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (187802801407 : Int) * (1924973675839755561758510223248627945098762171699953398733268198460748621956933293076523849661548700731919579349525921850915062826009601 : Int) * (81596215264596391732290298303139865046899575159374065835339735157432058597858903608228045178851281289751096523710463143668339508021204057936146214531335548391679 : Int) = (361515448957436407720357219148941308358613331133290383733458652839592636533926862946396936591886954807615568306473994940966003405138009290878308607 : Int) * 2386826056959 * 34186075280473620545357451971834041603034489942766063879531856382986045434127473777209258782495712003127934980407626946677435327175573442447274542081 := rfl
  have hBridge31 : (q11EdgeS001G008082P05LogY * q11EdgeS001G008082P05LogP6) = N3.frac (361515448957436407720357219148941308358613331133290383733458652839592636533926862946396936591886954807615568306473994940966003405138009290878308607) (81596215264596391732290298303139865046899575159374065835339735157432058597858903608228045178851281289751096523710463143668339508021204057936146214531335548391679) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2386826056959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2386826056959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5696938626178447512327681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (187802801407 : Int) * (187802801407 : Int) * (5696938626178447512327681 : Int) = (35269892216317081179649 : Int) * 2386826056959 * 2386826056959 := rfl
  have hBridge36 : (q11EdgeS001G008082P05LogY * q11EdgeS001G008082P05LogY) = N3.frac (35269892216317081179649) (5696938626178447512327681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G008082P05LogY ^ 2) = (q11EdgeS001G008082P05LogY * q11EdgeS001G008082P05LogY) := pow_two q11EdgeS001G008082P05LogY
  have hBridge38 : (q11EdgeS001G008082P05LogY ^ 2) = N3.frac (35269892216317081179649) (5696938626178447512327681) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5696938626178447512327681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5696938626178447512327681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5696938626178447512327681 - (35269892216317081179649 : Int) * 1) * (5696938626178447512327681 : Int) = (5661668733962130431148032 : Int) * 1 * 5696938626178447512327681 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G008082P05LogY ^ 2)) = N3.frac (5661668733962130431148032) (5696938626178447512327681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (81596215264596391732290298303139865046899575159374065835339735157432058597858903608228045178851281289751096523710463143668339508021204057936146214531335548391679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5696938626178447512327681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (81091051016482974198355527503347035040288081916355346845400992356207995899438423961025527953366049300068962394457978387568471263469013395194283074803997121445888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5661668733962130431148032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (361515448957436407720357219148941308358613331133290383733458652839592636533926862946396936591886954807615568306473994940966003405138009290878308607 : Int) * 5696938626178447512327681 * (81091051016482974198355527503347035040288081916355346845400992356207995899438423961025527953366049300068962394457978387568471263469013395194283074803997121445888 : Int) = (361515448957436407720357219148941308358613331133290383733458652839592636533926862946396936591886954807615568306473994940966003405138009290878308607 : Int) * 81596215264596391732290298303139865046899575159374065835339735157432058597858903608228045178851281289751096523710463143668339508021204057936146214531335548391679 * (5661668733962130431148032 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G008082P05LogY * q11EdgeS001G008082P05LogP6) / ((1 : Rat) - (q11EdgeS001G008082P05LogY ^ 2))) = N3.frac (361515448957436407720357219148941308358613331133290383733458652839592636533926862946396936591886954807615568306473994940966003405138009290878308607) (81091051016482974198355527503347035040288081916355346845400992356207995899438423961025527953366049300068962394457978387568471263469013395194283074803997121445888) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (81091051016482974198355527503347035040288081916355346845400992356207995899438423961025527953366049300068962394457978387568471263469013395194283074803997121445888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (40545525508241487099177763751673517520144040958177673422700496178103997949719211980512763976683024650034481197228989193784235631734506697597141537401998560722944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (361515448957436407720357219148941308358613331133290383733458652839592636533926862946396936591886954807615568306473994940966003405138009290878308607 : Int) * (40545525508241487099177763751673517520144040958177673422700496178103997949719211980512763976683024650034481197228989193784235631734506697597141537401998560722944 : Int) = (361515448957436407720357219148941308358613331133290383733458652839592636533926862946396936591886954807615568306473994940966003405138009290878308607 : Int) * 1 * 81091051016482974198355527503347035040288081916355346845400992356207995899438423961025527953366049300068962394457978387568471263469013395194283074803997121445888 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G008082P05LogY * q11EdgeS001G008082P05LogP6) / ((1 : Rat) - (q11EdgeS001G008082P05LogY ^ 2)))) = N3.frac (361515448957436407720357219148941308358613331133290383733458652839592636533926862946396936591886954807615568306473994940966003405138009290878308607) (40545525508241487099177763751673517520144040958177673422700496178103997949719211980512763976683024650034481197228989193784235631734506697597141537401998560722944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS001G008082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G008082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS001G008082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G008082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((5028571989 : Int) * 1099511627776 - (1287314429183 : Int) * 4294967296) * (1099511627776 : Int) = (1 : Int) * 4294967296 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G008082P05LogUp - q11EdgeS001G008082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1287314429183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1287314429183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1287314429183 : Int) = (1 : Int) * 1099511627776 * (1287314429183 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G008082P05LogUp - q11EdgeS001G008082P05LogDown) / q11EdgeS001G008082P05LogDown) = N3.frac (1) (1287314429183) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1838094980376196665672216487374832979588645279658145048623138460012529451326864260995562070733572417995502660246903670322100581460206248405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (40545525508241487099177763751673517520144040958177673422700496178103997949719211980512763976683024650034481197228989193784235631734506697597141537401998560722944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (15610027320672972533183439044394304245255455768898404267739691028570039210641896612497414131022964490263275260933160839606930718217785078574899491899769445878333440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((289853064853275464824649108709880321574718651502444032191512082819622539491709309204450744905930987738356321522124850891123731829751775736 : Int) * 40545525508241487099177763751673517520144040958177673422700496178103997949719211980512763976683024650034481197228989193784235631734506697597141537401998560722944 - (361515448957436407720357219148941308358613331133290383733458652839592636533926862946396936591886954807615568306473994940966003405138009290878308607 : Int) * 1838094980376196665672216487374832979588645279658145048623138460012529451326864260995562070733572417995502660246903670322100581460206248405) * (15610027320672972533183439044394304245255455768898404267739691028570039210641896612497414131022964490263275260933160839606930718217785078574899491899769445878333440 : Int) = (2461578052084191895688077772146336329711570723244713697034908862637118519109546788540377012002909148642651211622775810276857019830997684002501399921595267473813633 : Int) * 1838094980376196665672216487374832979588645279658145048623138460012529451326864260995562070733572417995502660246903670322100581460206248405 * 40545525508241487099177763751673517520144040958177673422700496178103997949719211980512763976683024650034481197228989193784235631734506697597141537401998560722944 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G008082P05LogY * q11EdgeS001G008082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G008082P05LogY * q11EdgeS001G008082P05LogP6) / ((1 : Rat) - (q11EdgeS001G008082P05LogY ^ 2))))) = N3.frac (2461578052084191895688077772146336329711570723244713697034908862637118519109546788540377012002909148642651211622775810276857019830997684002501399921595267473813633) (15610027320672972533183439044394304245255455768898404267739691028570039210641896612497414131022964490263275260933160839606930718217785078574899491899769445878333440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G008082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (15610027320672972533183439044394304245255455768898404267739691028570039210641896612497414131022964490263275260933160839606930718217785078574899491899769445878333440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1488688213412568333929389862479620384717507912530746866964310744149211808265866910218945897199913453127219701855960926018422195264605052812089871587731308544000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2461578052084191895688077772146336329711570723244713697034908862637118519109546788540377012002909148642651211622775810276857019830997684002501399921595267473813633 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 15610027320672972533183439044394304245255455768898404267739691028570039210641896612497414131022964490263275260933160839606930718217785078574899491899769445878333440) * (1488688213412568333929389862479620384717507912530746866964310744149211808265866910218945897199913453127219701855960926018422195264605052812089871587731308544000000000000000000000 : Int) = (1266634414469945915924423795150059337721438003447854724544698266610984347787860203571625863273831959249193186429541946841420508776527439759532080281293969625094944721127057399473 : Int) * 15610027320672972533183439044394304245255455768898404267739691028570039210641896612497414131022964490263275260933160839606930718217785078574899491899769445878333440 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G008082P05LogY * q11EdgeS001G008082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G008082P05LogY * q11EdgeS001G008082P05LogP6) / ((1 : Rat) - (q11EdgeS001G008082P05LogY ^ 2))))) + ((q11EdgeS001G008082P05LogK : Rat) * L2.lo)) = N3.frac (1266634414469945915924423795150059337721438003447854724544698266610984347787860203571625863273831959249193186429541946841420508776527439759532080281293969625094944721127057399473) (1488688213412568333929389862479620384717507912530746866964310744149211808265866910218945897199913453127219701855960926018422195264605052812089871587731308544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1838094980376196665672216487374832979588645279658145048623138460012529451326864260995562070733572417995502660246903670322100581460206248405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (40545525508241487099177763751673517520144040958177673422700496178103997949719211980512763976683024650034481197228989193784235631734506697597141537401998560722944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (15610027320672972533183439044394304245255455768898404267739691028570039210641896612497414131022964490263275260933160839606930718217785078574899491899769445878333440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((289853064853275464824649108709880321574718651502444032191512082819622539491709309204450744905930987738356321522124850891123731829751775736 : Int) * 40545525508241487099177763751673517520144040958177673422700496178103997949719211980512763976683024650034481197228989193784235631734506697597141537401998560722944 + (361515448957436407720357219148941308358613331133290383733458652839592636533926862946396936591886954807615568306473994940966003405138009290878308607 : Int) * 1838094980376196665672216487374832979588645279658145048623138460012529451326864260995562070733572417995502660246903670322100581460206248405) * (15610027320672972533183439044394304245255455768898404267739691028570039210641896612497414131022964490263275260933160839606930718217785078574899491899769445878333440 : Int) = (2461578052084470262583774998180281004770315408052149829299881496232593282272233274870508135687377874283826964577977674264453004807102227825123356188749243771441023 : Int) * 1838094980376196665672216487374832979588645279658145048623138460012529451326864260995562070733572417995502660246903670322100581460206248405 * 40545525508241487099177763751673517520144040958177673422700496178103997949719211980512763976683024650034481197228989193784235631734506697597141537401998560722944 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G008082P05LogY * q11EdgeS001G008082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G008082P05LogY * q11EdgeS001G008082P05LogP6) / ((1 : Rat) - (q11EdgeS001G008082P05LogY ^ 2))))) = N3.frac (2461578052084470262583774998180281004770315408052149829299881496232593282272233274870508135687377874283826964577977674264453004807102227825123356188749243771441023) (15610027320672972533183439044394304245255455768898404267739691028570039210641896612497414131022964490263275260933160839606930718217785078574899491899769445878333440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (15610027320672972533183439044394304245255455768898404267739691028570039210641896612497414131022964490263275260933160839606930718217785078574899491899769445878333440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1287314429183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (15610027320672972533183439044394304245255455768898404267739691028570039210641896612497414131022964490263275260933160839606930718217785078574899491899769445878333440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2461578052084470262583774998180281004770315408052149829299881496232593282272233274870508135687377874283826964577977674264453004807102227825123356188749243771441023 : Int) * 1287314429183 + (1 : Int) * 15610027320672972533183439044394304245255455768898404267739691028570039210641896612497414131022964490263275260933160839606930718217785078574899491899769445878333440) * (15610027320672972533183439044394304245255455768898404267739691028570039210641896612497414131022964490263275260933160839606930718217785078574899491899769445878333440 : Int) = (2461578052096596303407056958816583979238063613426811666625823011051963332086710511724809379807248052836052857336308542694545472850820557860416800943664050293624703 : Int) * 15610027320672972533183439044394304245255455768898404267739691028570039210641896612497414131022964490263275260933160839606930718217785078574899491899769445878333440 * 1287314429183 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G008082P05LogY * q11EdgeS001G008082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G008082P05LogY * q11EdgeS001G008082P05LogP6) / ((1 : Rat) - (q11EdgeS001G008082P05LogY ^ 2))))) + ((q11EdgeS001G008082P05LogUp - q11EdgeS001G008082P05LogDown) / q11EdgeS001G008082P05LogDown)) = N3.frac (2461578052096596303407056958816583979238063613426811666625823011051963332086710511724809379807248052836052857336308542694545472850820557860416800943664050293624703) (15610027320672972533183439044394304245255455768898404267739691028570039210641896612497414131022964490263275260933160839606930718217785078574899491899769445878333440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G008082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (15610027320672972533183439044394304245255455768898404267739691028570039210641896612497414131022964490263275260933160839606930718217785078574899491899769445878333440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1488688213412568333929389862479620384717507912530746866964310744149211808265866910218945897199913453127219701855960926018422195264605052812089871587731308544000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2461578052096596303407056958816583979238063613426811666625823011051963332086710511724809379807248052836052857336308542694545472850820557860416800943664050293624703 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 15610027320672972533183439044394304245255455768898404267739691028570039210641896612497414131022964490263275260933160839606930718217785078574899491899769445878333440) * (1488688213412568333929389862479620384717507912530746866964310744149211808265866910218945897199913453127219701855960926018422195264605052812089871587731308544000000000000000000000 : Int) = (1266634414471128892431094672033653909985124787164675658252523889568570943060392038575765039357871723730346584928511568204865001906329765456240981852595102580492166237917425426767 : Int) * 15610027320672972533183439044394304245255455768898404267739691028570039210641896612497414131022964490263275260933160839606930718217785078574899491899769445878333440 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G008082P05LogY * q11EdgeS001G008082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G008082P05LogY * q11EdgeS001G008082P05LogP6) / ((1 : Rat) - (q11EdgeS001G008082P05LogY ^ 2))))) + ((q11EdgeS001G008082P05LogUp - q11EdgeS001G008082P05LogDown) / q11EdgeS001G008082P05LogDown)) + ((q11EdgeS001G008082P05LogK : Rat) * L2.hi)) = N3.frac (1266634414471128892431094672033653909985124787164675658252523889568570943060392038575765039357871723730346584928511568204865001906329765456240981852595102580492166237917425426767) (1488688213412568333929389862479620384717507912530746866964310744149211808265866910218945897199913453127219701855960926018422195264605052812089871587731308544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1488688213412568333929389862479620384717507912530746866964310744149211808265866910218945897199913453127219701855960926018422195264605052812089871587731308544000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (935507686769 : Int) * 1488688213412568333929389862479620384717507912530746866964310744149211808265866910218945897199913453127219701855960926018422195264605052812089871587731308544000000000000000000000 ≤ (1266634414469945915924423795150059337721438003447854724544698266610984347787860203571625863273831959249193186429541946841420508776527439759532080281293969625094944721127057399473 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1083680743322600368440624088753151236325258417636762052686891472467170641621598328017885057123486874122037572537031973792280692105625396604270809345997674539149258611543714562048 rfl
  have hInt114 : (1266634414469945915924423795150059337721438003447854724544698266610984347787860203571625863273831959249193186429541946841420508776527439759532080281293969625094944721127057399473 : Int) * 1099511627776 < ((935507686769 : Int)+1) * 1488688213412568333929389862479620384717507912530746866964310744149211808265866910218945897199913453127219701855960926018422195264605052812089871587731308544000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 405007470089967965488765773726469148392249494893984814277419271682041166644268582201060840076426579005182129318928952226141503158979656207819062241733634004850741388456285437951 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G008082P05LogY * q11EdgeS001G008082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G008082P05LogY * q11EdgeS001G008082P05LogP6) / ((1 : Rat) - (q11EdgeS001G008082P05LogY ^ 2))))) + ((q11EdgeS001G008082P05LogK : Rat) * L2.lo))) = N3.frac (935507686769) 1099511627776 := root129_rdn_cert (935507686769 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1488688213412568333929389862479620384717507912530746866964310744149211808265866910218945897199913453127219701855960926018422195264605052812089871587731308544000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((935507686771 : Int)-1) * 1488688213412568333929389862479620384717507912530746866964310744149211808265866910218945897199913453127219701855960926018422195264605052812089871587731308544000000000000000000000 < (1266634414471128892431094672033653909985124787164675658252523889568570943060392038575765039357871723730346584928511568204865001906329765456240981852595102580492166237917425426767 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 895688954380493999485592445958247511107586758109553073379853504897143079537052611612989978508214678551301314776310191146062480739937996482453759820063000588978523259675651080191 rfl
  have hInt118 : (1266634414471128892431094672033653909985124787164675658252523889568570943060392038575765039357871723730346584928511568204865001906329765456240981852595102580492166237917425426767 : Int) * 1099511627776 ≤ (935507686771 : Int) * 1488688213412568333929389862479620384717507912530746866964310744149211808265866910218945897199913453127219701855960926018422195264605052812089871587731308544000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 592999259032074334443797416521372873609921154421193793584457239252068728728814298605955918691698774575918387079650734872359714524667056329636111767668307955021476740324348919808 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G008082P05LogY * q11EdgeS001G008082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G008082P05LogY * q11EdgeS001G008082P05LogP6) / ((1 : Rat) - (q11EdgeS001G008082P05LogY ^ 2))))) + ((q11EdgeS001G008082P05LogUp - q11EdgeS001G008082P05LogDown) / q11EdgeS001G008082P05LogDown)) + ((q11EdgeS001G008082P05LogK : Rat) * L2.hi))) = N3.frac (935507686771) 1099511627776 := root129_rup_cert (935507686771 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G008082P05LogPositive.lo = N3.frac (935507686769) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G008082P05LogPositive.hi = N3.frac (935507686771) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (935507686769 : Int) * 1099511627776 = (935507686769 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G008082P05LogY * q11EdgeS001G008082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G008082P05LogY * q11EdgeS001G008082P05LogP6) / ((1 : Rat) - (q11EdgeS001G008082P05LogY ^ 2))))) + ((q11EdgeS001G008082P05LogK : Rat) * L2.lo))) = q11EdgeS001G008082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (935507686771 : Int) * 1099511627776 = (935507686771 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G008082P05LogY * q11EdgeS001G008082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G008082P05LogY * q11EdgeS001G008082P05LogP6) / ((1 : Rat) - (q11EdgeS001G008082P05LogY ^ 2))))) + ((q11EdgeS001G008082P05LogUp - q11EdgeS001G008082P05LogDown) / q11EdgeS001G008082P05LogDown)) + ((q11EdgeS001G008082P05LogK : Rat) * L2.hi))) = q11EdgeS001G008082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G008082P05LogValue : QI := ⟨((935507686769 : Rat) / 1099511627776), ((935507686771 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G008082P05LogValue_exact : logI q11EdgeS001G008082P05LogArgument = q11EdgeS001G008082P05LogValue := by
  refine q11LogI082_exact q11EdgeS001G008082P05LogArgument q11EdgeS001G008082P05LogK q11EdgeS001G008082P05LogPositive q11EdgeS001G008082P05LogValue q11EdgeS001G008082P05LogK_exact q11EdgeS001G008082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P05LogArgument = N3.frac (917227451191010645493933502319529167304569) (391707816302412738282193239075577506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (391707816302412738282193239075577506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391707816302412738282193239075577506249999 rfl
  have hInt7 : (0 : Int) * 391707816302412738282193239075577506250000 < (917227451191010645493933502319529167304569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 917227451191010645493933502319529167304568 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G008082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G008082P05LogPositive.lo = N3.frac (935507686769) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G008082P05LogPositive.hi = N3.frac (935507686771) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G008082P05LogValue.lo = N3.frac (935507686769) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G008082P05LogValue.hi = N3.frac (935507686771) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (935507686769 : Int) * 1099511627776 = (935507686769 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G008082P05LogPositive.lo = q11EdgeS001G008082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (935507686771 : Int) * 1099511627776 = (935507686771 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G008082P05LogPositive.hi = q11EdgeS001G008082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G008082P05AtanMagnitude : Rat := ((956237531973296446837 : Rat) / 53265689112500000000)
def q11EdgeS001G008082P05AtanReduced : Rat := ((53265689112500000000 : Rat) / 956237531973296446837)
def q11EdgeS001G008082P05AtanRatio : Rat := ((53265689112500000000 : Rat) / 956237531973296446837)
def q11EdgeS001G008082P05AtanDown : Rat := ((61246544485 : Rat) / 1099511627776)
def q11EdgeS001G008082P05AtanUp : Rat := ((30623272243 : Rat) / 549755813888)
def q11EdgeS001G008082P05AtanIndex : Nat := 0
theorem q11EdgeS001G008082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G008082P05AtanArgument = q11EdgeS001G008082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS001G008082P05AtanArgument = N3.frac (956237531973296446837) (53265689112500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (53265689112500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53265689112499999999 rfl
  have hInt5 : (0 : Int) * 53265689112500000000 ≤ (956237531973296446837 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 956237531973296446837 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G008082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G008082P05AtanMagnitude = N3.frac (956237531973296446837) (53265689112500000000) := rfl
  have hInt8 : (53265689112500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (53265689112500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (956237531973296446837 : Int) * 53265689112500000000 = (956237531973296446837 : Int) * 53265689112500000000 := rfl
  have hBridge11 : q11EdgeS001G008082P05AtanArgument = q11EdgeS001G008082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G008082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS001G008082P05AtanMagnitude = q11EdgeS001G008082P05AtanReduced := by
  have hBridge1 : q11EdgeS001G008082P05AtanMagnitude = N3.frac (956237531973296446837) (53265689112500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (53265689112500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53265689112499999999 rfl
  have hInt5 : (1 : Int) * 53265689112500000000 < (956237531973296446837 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 902971842860796446836 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G008082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (53265689112500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (956237531973296446837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (956237531973296446837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 53265689112500000000 * (956237531973296446837 : Int) = (53265689112500000000 : Int) * 1 * (956237531973296446837 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G008082P05AtanMagnitude) = N3.frac (53265689112500000000) (956237531973296446837) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G008082P05AtanReduced = N3.frac (53265689112500000000) (956237531973296446837) := rfl
  have hInt14 : (956237531973296446837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (956237531973296446837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (53265689112500000000 : Int) * 956237531973296446837 = (53265689112500000000 : Int) * 956237531973296446837 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G008082P05AtanMagnitude) = q11EdgeS001G008082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G008082P05AtanIndex_exact : atIdx q11EdgeS001G008082P05AtanReduced = q11EdgeS001G008082P05AtanIndex := by
  have hBridge1 : q11EdgeS001G008082P05AtanReduced = N3.frac (53265689112500000000) (956237531973296446837) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (956237531973296446837 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 956237531973296446836 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (53265689112500000000 : Int) * 8 < (1 : Int) * 956237531973296446837 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 530112019073296446836 rfl
  have hBridge13 : q11EdgeS001G008082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G008082P05AtanIndex]
theorem q11EdgeS001G008082P05AtanRatio_exact : (q11EdgeS001G008082P05AtanReduced - (q11EdgeS001G008082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS001G008082P05AtanReduced * ((q11EdgeS001G008082P05AtanIndex : Rat) / 4)) = q11EdgeS001G008082P05AtanRatio := by
  have hBridge1 : q11EdgeS001G008082P05AtanReduced = N3.frac (53265689112500000000) (956237531973296446837) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G008082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G008082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G008082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G008082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (956237531973296446837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (956237531973296446837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((53265689112500000000 : Int) * 1 - (0 : Int) * 956237531973296446837) * (956237531973296446837 : Int) = (53265689112500000000 : Int) * 956237531973296446837 * 1 := rfl
  have hBridge16 : (q11EdgeS001G008082P05AtanReduced - ((q11EdgeS001G008082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (53265689112500000000) (956237531973296446837) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (956237531973296446837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53265689112500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 956237531973296446837 * 1 := rfl
  have hBridge22 : (q11EdgeS001G008082P05AtanReduced * ((q11EdgeS001G008082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G008082P05AtanReduced * ((q11EdgeS001G008082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (956237531973296446837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (956237531973296446837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (53265689112500000000 : Int) * 1 * (956237531973296446837 : Int) = (53265689112500000000 : Int) * 956237531973296446837 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G008082P05AtanReduced - ((q11EdgeS001G008082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G008082P05AtanReduced * ((q11EdgeS001G008082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (53265689112500000000) (956237531973296446837) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G008082P05AtanRatio = N3.frac (53265689112500000000) (956237531973296446837) := rfl
  have hInt35 : (956237531973296446837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (956237531973296446837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (53265689112500000000 : Int) * 956237531973296446837 = (53265689112500000000 : Int) * 956237531973296446837 := rfl
  have hBridge38 : ((q11EdgeS001G008082P05AtanReduced - ((q11EdgeS001G008082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G008082P05AtanReduced * ((q11EdgeS001G008082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G008082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G008082P05AtanDown_exact : rdn q11EdgeS001G008082P05AtanRatio = q11EdgeS001G008082P05AtanDown := by
  have hBridge1 : q11EdgeS001G008082P05AtanRatio = N3.frac (53265689112500000000) (956237531973296446837) := rfl
  have hInt2 : 0 < (956237531973296446837 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (61246544485 : Int) * 956237531973296446837 ≤ (53265689112500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 466125125505241956055 rfl
  have hInt4 : (53265689112500000000 : Int) * 1099511627776 < ((61246544485 : Int)+1) * 956237531973296446837 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 490112406468054490781 rfl
  have hBridge5 : (rdn q11EdgeS001G008082P05AtanRatio) = N3.frac (61246544485) 1099511627776 := root129_rdn_cert (61246544485 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G008082P05AtanDown = N3.frac (61246544485) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (61246544485 : Int) * 1099511627776 = (61246544485 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G008082P05AtanRatio) = q11EdgeS001G008082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G008082P05AtanUp_exact : rup q11EdgeS001G008082P05AtanRatio = q11EdgeS001G008082P05AtanUp := by
  have hBridge1 : q11EdgeS001G008082P05AtanRatio = N3.frac (53265689112500000000) (956237531973296446837) := rfl
  have hInt2 : 0 < (956237531973296446837 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((61246544486 : Int)-1) * 956237531973296446837 < (53265689112500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 466125125505241956054 rfl
  have hInt4 : (53265689112500000000 : Int) * 1099511627776 ≤ (61246544486 : Int) * 956237531973296446837 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 490112406468054490782 rfl
  have hBridge5 : (rup q11EdgeS001G008082P05AtanRatio) = N3.frac (61246544486) 1099511627776 := root129_rup_cert (61246544486 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G008082P05AtanUp = N3.frac (30623272243) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (61246544486 : Int) * 549755813888 = (30623272243 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G008082P05AtanRatio) = q11EdgeS001G008082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G008082P05AtanH0 : Rat := ((255378820401716996421045819175300223635042540951849442314667420218712922922883807040049325471886779028616033341305920924799 : Rat) / (99 * 2 ^ 400))
def q11EdgeS001G008082P05AtanH1 : Rat := ((70356634082837870734026933083683747463710537860787053379736268605223808204436845731705227332248553 : Rat) / (99 * 2 ^ 320))
def q11EdgeS001G008082P05AtanH2 : Rat := ((174531115981871192485702831675811680573107940782819461989406534316346918699 : Rat) / (495 * 2 ^ 240))
def q11EdgeS001G008082P05AtanH3 : Rat := ((144340365195109347540813975773411430261279259614799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G008082P05AtanH4 : Rat := ((13264423762858743166530911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G008082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G008082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G008082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G008082P05AtanP1 : Rat := ((3751139211353083915225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G008082P05AtanP2 : Rat := ((14071045382950636359472463026140614986800625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G008082P05AtanP3 : Rat := ((52782450080714902720540317480811556637485851737735751371477015625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G008082P05AtanP4 : Rat := ((197994318169056420636736295128234349528409944139143405858198069266895439942973500390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G008082P05AtanP5 : Rat := ((742704250509065875373205898164731480262835977515482585112246179349699284467474688664961188543219941884765625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G008082P05AtanP6 : Rat := ((2785987036523160640718462082016410639484062654381853023605348138850331644123426926587310148380048716924595090691391887656494140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G008082P05AtanH6_exact : hsum (-q11EdgeS001G008082P05AtanDown ^ 2) 6 0 = q11EdgeS001G008082P05AtanH6 := by
  have hBridge1 : q11EdgeS001G008082P05AtanDown = N3.frac (61246544485) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61246544485 : Int) * (61246544485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3751139211353083915225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082P05AtanDown * q11EdgeS001G008082P05AtanDown) = N3.frac (3751139211353083915225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P05AtanDown ^ 2) = (q11EdgeS001G008082P05AtanDown * q11EdgeS001G008082P05AtanDown) := pow_two q11EdgeS001G008082P05AtanDown
  have hBridge8 : (q11EdgeS001G008082P05AtanDown ^ 2) = N3.frac (3751139211353083915225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P05AtanDown ^ 2)) = N3.frac (-3751139211353083915225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3751139211353083915225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G008082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G008082P05AtanH5_exact : hsum (-q11EdgeS001G008082P05AtanDown ^ 2) 5 1 = q11EdgeS001G008082P05AtanH5 := by
  have hBridge1 : q11EdgeS001G008082P05AtanDown = N3.frac (61246544485) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61246544485 : Int) * (61246544485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3751139211353083915225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082P05AtanDown * q11EdgeS001G008082P05AtanDown) = N3.frac (3751139211353083915225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P05AtanDown ^ 2) = (q11EdgeS001G008082P05AtanDown * q11EdgeS001G008082P05AtanDown) := pow_two q11EdgeS001G008082P05AtanDown
  have hBridge8 : (q11EdgeS001G008082P05AtanDown ^ 2) = N3.frac (3751139211353083915225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P05AtanDown ^ 2)) = N3.frac (-3751139211353083915225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3751139211353083915225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3751139211353083915225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G008082P05AtanDown ^ 2)) * q11EdgeS001G008082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G008082P05AtanDown ^ 2)) * q11EdgeS001G008082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G008082P05AtanDown ^ 2)) * q11EdgeS001G008082P05AtanH6)) = q11EdgeS001G008082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082P05AtanDown ^ 2) 5 0 q11EdgeS001G008082P05AtanH6 q11EdgeS001G008082P05AtanH5 q11EdgeS001G008082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f3d162b9f8bfddf1 : q11EdgeS001G008082P05AtanH4 = N3.frac (13264423762858743166530911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G008082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P05AtanH4_exact : hsum (-q11EdgeS001G008082P05AtanDown ^ 2) 4 2 = q11EdgeS001G008082P05AtanH4 := by
  have hBridge1 : q11EdgeS001G008082P05AtanDown = N3.frac (61246544485) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61246544485 : Int) * (61246544485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3751139211353083915225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082P05AtanDown * q11EdgeS001G008082P05AtanDown) = N3.frac (3751139211353083915225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P05AtanDown ^ 2) = (q11EdgeS001G008082P05AtanDown * q11EdgeS001G008082P05AtanDown) := pow_two q11EdgeS001G008082P05AtanDown
  have hBridge8 : (q11EdgeS001G008082P05AtanDown ^ 2) = N3.frac (3751139211353083915225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P05AtanDown ^ 2)) = N3.frac (-3751139211353083915225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3751139211353083915225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P05AtanH4 = N3.frac (13264423762858743166530911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f3d162b9f8bfddf1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3751139211353083915225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3751139211353083915225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G008082P05AtanDown ^ 2)) * q11EdgeS001G008082P05AtanH5) = N3.frac (-3751139211353083915225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3751139211353083915225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13264423762858743166530911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G008082P05AtanDown ^ 2)) * q11EdgeS001G008082P05AtanH5)) = N3.frac (13264423762858743166530911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13264423762858743166530911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13264423762858743166530911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G008082P05AtanDown ^ 2)) * q11EdgeS001G008082P05AtanH5)) = q11EdgeS001G008082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082P05AtanDown ^ 2) 4 1 q11EdgeS001G008082P05AtanH5 q11EdgeS001G008082P05AtanH4 q11EdgeS001G008082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8b456a7c12dda8b4 : q11EdgeS001G008082P05AtanH3 = N3.frac (144340365195109347540813975773411430261279259614799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G008082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P05AtanH3_exact : hsum (-q11EdgeS001G008082P05AtanDown ^ 2) 3 3 = q11EdgeS001G008082P05AtanH3 := by
  have hBridge1 : q11EdgeS001G008082P05AtanDown = N3.frac (61246544485) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61246544485 : Int) * (61246544485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3751139211353083915225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082P05AtanDown * q11EdgeS001G008082P05AtanDown) = N3.frac (3751139211353083915225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P05AtanDown ^ 2) = (q11EdgeS001G008082P05AtanDown * q11EdgeS001G008082P05AtanDown) := pow_two q11EdgeS001G008082P05AtanDown
  have hBridge8 : (q11EdgeS001G008082P05AtanDown ^ 2) = N3.frac (3751139211353083915225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P05AtanDown ^ 2)) = N3.frac (-3751139211353083915225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3751139211353083915225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P05AtanH3 = N3.frac (144340365195109347540813975773411430261279259614799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8b456a7c12dda8b4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082P05AtanH4 = N3.frac (13264423762858743166530911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f3d162b9f8bfddf1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3751139211353083915225 : Int) * (13264423762858743166530911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-49756700092863051621546095071512669236866019975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082P05AtanDown ^ 2)) * q11EdgeS001G008082P05AtanH4) = N3.frac (-49756700092863051621546095071512669236866019975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-49756700092863051621546095071512669236866019975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144340365195109347540813975773411430261279259614799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G008082P05AtanDown ^ 2)) * q11EdgeS001G008082P05AtanH4)) = N3.frac (144340365195109347540813975773411430261279259614799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144340365195109347540813975773411430261279259614799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144340365195109347540813975773411430261279259614799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G008082P05AtanDown ^ 2)) * q11EdgeS001G008082P05AtanH4)) = q11EdgeS001G008082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082P05AtanDown ^ 2) 3 2 q11EdgeS001G008082P05AtanH4 q11EdgeS001G008082P05AtanH3 q11EdgeS001G008082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_99c54d502b67fd21 : q11EdgeS001G008082P05AtanH2 = N3.frac (174531115981871192485702831675811680573107940782819461989406534316346918699) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G008082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P05AtanH2_exact : hsum (-q11EdgeS001G008082P05AtanDown ^ 2) 2 4 = q11EdgeS001G008082P05AtanH2 := by
  have hBridge1 : q11EdgeS001G008082P05AtanDown = N3.frac (61246544485) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61246544485 : Int) * (61246544485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3751139211353083915225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082P05AtanDown * q11EdgeS001G008082P05AtanDown) = N3.frac (3751139211353083915225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P05AtanDown ^ 2) = (q11EdgeS001G008082P05AtanDown * q11EdgeS001G008082P05AtanDown) := pow_two q11EdgeS001G008082P05AtanDown
  have hBridge8 : (q11EdgeS001G008082P05AtanDown ^ 2) = N3.frac (3751139211353083915225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P05AtanDown ^ 2)) = N3.frac (-3751139211353083915225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3751139211353083915225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P05AtanH2 = N3.frac (174531115981871192485702831675811680573107940782819461989406534316346918699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_99c54d502b67fd21
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082P05AtanH3 = N3.frac (144340365195109347540813975773411430261279259614799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8b456a7c12dda8b4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3751139211353083915225 : Int) * (144340365195109347540813975773411430261279259614799 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-77348686237771228608724179547450498762593001573362972926495922324487825 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082P05AtanDown ^ 2)) * q11EdgeS001G008082P05AtanH3) = N3.frac (-77348686237771228608724179547450498762593001573362972926495922324487825) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-77348686237771228608724179547450498762593001573362972926495922324487825 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174531115981871192485702831675811680573107940782819461989406534316346918699 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G008082P05AtanDown ^ 2)) * q11EdgeS001G008082P05AtanH3)) = N3.frac (174531115981871192485702831675811680573107940782819461989406534316346918699) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174531115981871192485702831675811680573107940782819461989406534316346918699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174531115981871192485702831675811680573107940782819461989406534316346918699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G008082P05AtanDown ^ 2)) * q11EdgeS001G008082P05AtanH3)) = q11EdgeS001G008082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082P05AtanDown ^ 2) 2 3 q11EdgeS001G008082P05AtanH3 q11EdgeS001G008082P05AtanH2 q11EdgeS001G008082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_77481d3c3751340b : q11EdgeS001G008082P05AtanH1 = N3.frac (70356634082837870734026933083683747463710537860787053379736268605223808204436845731705227332248553) (((99 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G008082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P05AtanH1_exact : hsum (-q11EdgeS001G008082P05AtanDown ^ 2) 1 5 = q11EdgeS001G008082P05AtanH1 := by
  have hBridge1 : q11EdgeS001G008082P05AtanDown = N3.frac (61246544485) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61246544485 : Int) * (61246544485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3751139211353083915225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082P05AtanDown * q11EdgeS001G008082P05AtanDown) = N3.frac (3751139211353083915225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P05AtanDown ^ 2) = (q11EdgeS001G008082P05AtanDown * q11EdgeS001G008082P05AtanDown) := pow_two q11EdgeS001G008082P05AtanDown
  have hBridge8 : (q11EdgeS001G008082P05AtanDown ^ 2) = N3.frac (3751139211353083915225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P05AtanDown ^ 2)) = N3.frac (-3751139211353083915225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3751139211353083915225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P05AtanH1 = N3.frac (70356634082837870734026933083683747463710537860787053379736268605223808204436845731705227332248553) (((99 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_77481d3c3751340b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082P05AtanH2 = N3.frac (174531115981871192485702831675811680573107940782819461989406534316346918699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_99c54d502b67fd21
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3751139211353083915225 : Int) * (174531115981871192485702831675811680573107940782819461989406534316346918699 : Int) * (((99 * 2 ^ 320 : Nat) : Int) : Int) = (-130938102552161985008783219911472318178711376982488028516104452909442746324292419052521536658455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082P05AtanDown ^ 2)) * q11EdgeS001G008082P05AtanH2) = N3.frac (-130938102552161985008783219911472318178711376982488028516104452909442746324292419052521536658455) (((99 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 320 : Nat) : Int) + (-130938102552161985008783219911472318178711376982488028516104452909442746324292419052521536658455 : Int) * 3) * (((99 * 2 ^ 320 : Nat) : Int) : Int) = (70356634082837870734026933083683747463710537860787053379736268605223808204436845731705227332248553 : Int) * 3 * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G008082P05AtanDown ^ 2)) * q11EdgeS001G008082P05AtanH2)) = N3.frac (70356634082837870734026933083683747463710537860787053379736268605223808204436845731705227332248553) (((99 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (70356634082837870734026933083683747463710537860787053379736268605223808204436845731705227332248553 : Int) * ((99 * 2 ^ 320 : Nat) : Int) = (70356634082837870734026933083683747463710537860787053379736268605223808204436845731705227332248553 : Int) * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G008082P05AtanDown ^ 2)) * q11EdgeS001G008082P05AtanH2)) = q11EdgeS001G008082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082P05AtanDown ^ 2) 1 4 q11EdgeS001G008082P05AtanH2 q11EdgeS001G008082P05AtanH1 q11EdgeS001G008082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f7392bc399117953 : q11EdgeS001G008082P05AtanH0 = N3.frac (255378820401716996421045819175300223635042540951849442314667420218712922922883807040049325471886779028616033341305920924799) (((99 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G008082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P05AtanH0_exact : hsum (-q11EdgeS001G008082P05AtanDown ^ 2) 0 6 = q11EdgeS001G008082P05AtanH0 := by
  have hBridge1 : q11EdgeS001G008082P05AtanDown = N3.frac (61246544485) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61246544485 : Int) * (61246544485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3751139211353083915225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082P05AtanDown * q11EdgeS001G008082P05AtanDown) = N3.frac (3751139211353083915225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082P05AtanDown ^ 2) = (q11EdgeS001G008082P05AtanDown * q11EdgeS001G008082P05AtanDown) := pow_two q11EdgeS001G008082P05AtanDown
  have hBridge8 : (q11EdgeS001G008082P05AtanDown ^ 2) = N3.frac (3751139211353083915225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082P05AtanDown ^ 2)) = N3.frac (-3751139211353083915225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3751139211353083915225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082P05AtanH0 = N3.frac (255378820401716996421045819175300223635042540951849442314667420218712922922883807040049325471886779028616033341305920924799) (((99 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f7392bc399117953
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082P05AtanH1 = N3.frac (70356634082837870734026933083683747463710537860787053379736268605223808204436845731705227332248553) (((99 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_77481d3c3751340b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3751139211353083915225 : Int) * (70356634082837870734026933083683747463710537860787053379736268605223808204436845731705227332248553 : Int) * (((99 * 2 ^ 400 : Nat) : Int) : Int) = (-263917528886953954890178852997951923598332538243685455567856078811191656783471228285564502846866283538380683996080919425 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082P05AtanDown ^ 2)) * q11EdgeS001G008082P05AtanH1) = N3.frac (-263917528886953954890178852997951923598332538243685455567856078811191656783471228285564502846866283538380683996080919425) (((99 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 400 : Nat) : Int) + (-263917528886953954890178852997951923598332538243685455567856078811191656783471228285564502846866283538380683996080919425 : Int) * 1) * (((99 * 2 ^ 400 : Nat) : Int) : Int) = (255378820401716996421045819175300223635042540951849442314667420218712922922883807040049325471886779028616033341305920924799 : Int) * 1 * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G008082P05AtanDown ^ 2)) * q11EdgeS001G008082P05AtanH1)) = N3.frac (255378820401716996421045819175300223635042540951849442314667420218712922922883807040049325471886779028616033341305920924799) (((99 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (255378820401716996421045819175300223635042540951849442314667420218712922922883807040049325471886779028616033341305920924799 : Int) * ((99 * 2 ^ 400 : Nat) : Int) = (255378820401716996421045819175300223635042540951849442314667420218712922922883807040049325471886779028616033341305920924799 : Int) * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G008082P05AtanDown ^ 2)) * q11EdgeS001G008082P05AtanH1)) = q11EdgeS001G008082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082P05AtanDown ^ 2) 0 5 q11EdgeS001G008082P05AtanH1 q11EdgeS001G008082P05AtanH0 q11EdgeS001G008082P05AtanH1_exact hBridge33
theorem q11EdgeS001G008082P05AtanP0_exact : (q11EdgeS001G008082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G008082P05AtanP0 := by
  have hBridge1 : q11EdgeS001G008082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G008082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ad723ef1bee3acb5 : q11EdgeS001G008082P05AtanP1 = N3.frac (3751139211353083915225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G008082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P05AtanP1_exact : (q11EdgeS001G008082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G008082P05AtanP1 := by
  have hBridge1 : q11EdgeS001G008082P05AtanP1 = N3.frac (3751139211353083915225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ad723ef1bee3acb5
  have hBridge2 : q11EdgeS001G008082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G008082P05AtanDown = N3.frac (61246544485) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61246544485 : Int) * (61246544485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3751139211353083915225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082P05AtanDown * q11EdgeS001G008082P05AtanDown) = N3.frac (3751139211353083915225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P05AtanDown ^ 2) = (q11EdgeS001G008082P05AtanDown * q11EdgeS001G008082P05AtanDown) := pow_two q11EdgeS001G008082P05AtanDown
  have hBridge10 : (q11EdgeS001G008082P05AtanDown ^ 2) = N3.frac (3751139211353083915225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3751139211353083915225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3751139211353083915225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P05AtanP0 * (q11EdgeS001G008082P05AtanDown ^ 2)) = N3.frac (3751139211353083915225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3751139211353083915225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3751139211353083915225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082P05AtanP0 * (q11EdgeS001G008082P05AtanDown ^ 2)) = q11EdgeS001G008082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P05AtanDown ^ 2) 0 q11EdgeS001G008082P05AtanP0 q11EdgeS001G008082P05AtanP1 q11EdgeS001G008082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_23c97f952aeeba42 : q11EdgeS001G008082P05AtanP2 = N3.frac (14071045382950636359472463026140614986800625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G008082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P05AtanP2_exact : (q11EdgeS001G008082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G008082P05AtanP2 := by
  have hBridge1 : q11EdgeS001G008082P05AtanP2 = N3.frac (14071045382950636359472463026140614986800625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_23c97f952aeeba42
  have hBridge2 : q11EdgeS001G008082P05AtanP1 = N3.frac (3751139211353083915225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ad723ef1bee3acb5
  have hBridge3 : q11EdgeS001G008082P05AtanDown = N3.frac (61246544485) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61246544485 : Int) * (61246544485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3751139211353083915225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082P05AtanDown * q11EdgeS001G008082P05AtanDown) = N3.frac (3751139211353083915225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P05AtanDown ^ 2) = (q11EdgeS001G008082P05AtanDown * q11EdgeS001G008082P05AtanDown) := pow_two q11EdgeS001G008082P05AtanDown
  have hBridge10 : (q11EdgeS001G008082P05AtanDown ^ 2) = N3.frac (3751139211353083915225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3751139211353083915225 : Int) * (3751139211353083915225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (14071045382950636359472463026140614986800625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P05AtanP1 * (q11EdgeS001G008082P05AtanDown ^ 2)) = N3.frac (14071045382950636359472463026140614986800625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14071045382950636359472463026140614986800625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (14071045382950636359472463026140614986800625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082P05AtanP1 * (q11EdgeS001G008082P05AtanDown ^ 2)) = q11EdgeS001G008082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P05AtanDown ^ 2) 1 q11EdgeS001G008082P05AtanP1 q11EdgeS001G008082P05AtanP2 q11EdgeS001G008082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_63ade2b7ead3c5ef : q11EdgeS001G008082P05AtanP3 = N3.frac (52782450080714902720540317480811556637485851737735751371477015625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G008082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P05AtanP3_exact : (q11EdgeS001G008082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G008082P05AtanP3 := by
  have hBridge1 : q11EdgeS001G008082P05AtanP3 = N3.frac (52782450080714902720540317480811556637485851737735751371477015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_63ade2b7ead3c5ef
  have hBridge2 : q11EdgeS001G008082P05AtanP2 = N3.frac (14071045382950636359472463026140614986800625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_23c97f952aeeba42
  have hBridge3 : q11EdgeS001G008082P05AtanDown = N3.frac (61246544485) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61246544485 : Int) * (61246544485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3751139211353083915225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082P05AtanDown * q11EdgeS001G008082P05AtanDown) = N3.frac (3751139211353083915225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P05AtanDown ^ 2) = (q11EdgeS001G008082P05AtanDown * q11EdgeS001G008082P05AtanDown) := pow_two q11EdgeS001G008082P05AtanDown
  have hBridge10 : (q11EdgeS001G008082P05AtanDown ^ 2) = N3.frac (3751139211353083915225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14071045382950636359472463026140614986800625 : Int) * (3751139211353083915225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (52782450080714902720540317480811556637485851737735751371477015625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P05AtanP2 * (q11EdgeS001G008082P05AtanDown ^ 2)) = N3.frac (52782450080714902720540317480811556637485851737735751371477015625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (52782450080714902720540317480811556637485851737735751371477015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (52782450080714902720540317480811556637485851737735751371477015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082P05AtanP2 * (q11EdgeS001G008082P05AtanDown ^ 2)) = q11EdgeS001G008082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P05AtanDown ^ 2) 2 q11EdgeS001G008082P05AtanP2 q11EdgeS001G008082P05AtanP3 q11EdgeS001G008082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_745035670a14c3bd : q11EdgeS001G008082P05AtanP4 = N3.frac (197994318169056420636736295128234349528409944139143405858198069266895439942973500390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G008082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P05AtanP4_exact : (q11EdgeS001G008082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G008082P05AtanP4 := by
  have hBridge1 : q11EdgeS001G008082P05AtanP4 = N3.frac (197994318169056420636736295128234349528409944139143405858198069266895439942973500390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_745035670a14c3bd
  have hBridge2 : q11EdgeS001G008082P05AtanP3 = N3.frac (52782450080714902720540317480811556637485851737735751371477015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_63ade2b7ead3c5ef
  have hBridge3 : q11EdgeS001G008082P05AtanDown = N3.frac (61246544485) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61246544485 : Int) * (61246544485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3751139211353083915225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082P05AtanDown * q11EdgeS001G008082P05AtanDown) = N3.frac (3751139211353083915225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P05AtanDown ^ 2) = (q11EdgeS001G008082P05AtanDown * q11EdgeS001G008082P05AtanDown) := pow_two q11EdgeS001G008082P05AtanDown
  have hBridge10 : (q11EdgeS001G008082P05AtanDown ^ 2) = N3.frac (3751139211353083915225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (52782450080714902720540317480811556637485851737735751371477015625 : Int) * (3751139211353083915225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (197994318169056420636736295128234349528409944139143405858198069266895439942973500390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P05AtanP3 * (q11EdgeS001G008082P05AtanDown ^ 2)) = N3.frac (197994318169056420636736295128234349528409944139143405858198069266895439942973500390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (197994318169056420636736295128234349528409944139143405858198069266895439942973500390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (197994318169056420636736295128234349528409944139143405858198069266895439942973500390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082P05AtanP3 * (q11EdgeS001G008082P05AtanDown ^ 2)) = q11EdgeS001G008082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P05AtanDown ^ 2) 3 q11EdgeS001G008082P05AtanP3 q11EdgeS001G008082P05AtanP4 q11EdgeS001G008082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6c5b1c1059e3915b : q11EdgeS001G008082P05AtanP5 = N3.frac (742704250509065875373205898164731480262835977515482585112246179349699284467474688664961188543219941884765625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G008082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P05AtanP5_exact : (q11EdgeS001G008082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G008082P05AtanP5 := by
  have hBridge1 : q11EdgeS001G008082P05AtanP5 = N3.frac (742704250509065875373205898164731480262835977515482585112246179349699284467474688664961188543219941884765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6c5b1c1059e3915b
  have hBridge2 : q11EdgeS001G008082P05AtanP4 = N3.frac (197994318169056420636736295128234349528409944139143405858198069266895439942973500390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_745035670a14c3bd
  have hBridge3 : q11EdgeS001G008082P05AtanDown = N3.frac (61246544485) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61246544485 : Int) * (61246544485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3751139211353083915225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082P05AtanDown * q11EdgeS001G008082P05AtanDown) = N3.frac (3751139211353083915225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P05AtanDown ^ 2) = (q11EdgeS001G008082P05AtanDown * q11EdgeS001G008082P05AtanDown) := pow_two q11EdgeS001G008082P05AtanDown
  have hBridge10 : (q11EdgeS001G008082P05AtanDown ^ 2) = N3.frac (3751139211353083915225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (197994318169056420636736295128234349528409944139143405858198069266895439942973500390625 : Int) * (3751139211353083915225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (742704250509065875373205898164731480262835977515482585112246179349699284467474688664961188543219941884765625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P05AtanP4 * (q11EdgeS001G008082P05AtanDown ^ 2)) = N3.frac (742704250509065875373205898164731480262835977515482585112246179349699284467474688664961188543219941884765625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (742704250509065875373205898164731480262835977515482585112246179349699284467474688664961188543219941884765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (742704250509065875373205898164731480262835977515482585112246179349699284467474688664961188543219941884765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082P05AtanP4 * (q11EdgeS001G008082P05AtanDown ^ 2)) = q11EdgeS001G008082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P05AtanDown ^ 2) 4 q11EdgeS001G008082P05AtanP4 q11EdgeS001G008082P05AtanP5 q11EdgeS001G008082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ad34337c8a2ba33b : q11EdgeS001G008082P05AtanP6 = N3.frac (2785987036523160640718462082016410639484062654381853023605348138850331644123426926587310148380048716924595090691391887656494140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G008082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P05AtanP6_exact : (q11EdgeS001G008082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G008082P05AtanP6 := by
  have hBridge1 : q11EdgeS001G008082P05AtanP6 = N3.frac (2785987036523160640718462082016410639484062654381853023605348138850331644123426926587310148380048716924595090691391887656494140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ad34337c8a2ba33b
  have hBridge2 : q11EdgeS001G008082P05AtanP5 = N3.frac (742704250509065875373205898164731480262835977515482585112246179349699284467474688664961188543219941884765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6c5b1c1059e3915b
  have hBridge3 : q11EdgeS001G008082P05AtanDown = N3.frac (61246544485) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61246544485 : Int) * (61246544485 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3751139211353083915225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082P05AtanDown * q11EdgeS001G008082P05AtanDown) = N3.frac (3751139211353083915225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082P05AtanDown ^ 2) = (q11EdgeS001G008082P05AtanDown * q11EdgeS001G008082P05AtanDown) := pow_two q11EdgeS001G008082P05AtanDown
  have hBridge10 : (q11EdgeS001G008082P05AtanDown ^ 2) = N3.frac (3751139211353083915225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (742704250509065875373205898164731480262835977515482585112246179349699284467474688664961188543219941884765625 : Int) * (3751139211353083915225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2785987036523160640718462082016410639484062654381853023605348138850331644123426926587310148380048716924595090691391887656494140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082P05AtanP5 * (q11EdgeS001G008082P05AtanDown ^ 2)) = N3.frac (2785987036523160640718462082016410639484062654381853023605348138850331644123426926587310148380048716924595090691391887656494140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2785987036523160640718462082016410639484062654381853023605348138850331644123426926587310148380048716924595090691391887656494140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2785987036523160640718462082016410639484062654381853023605348138850331644123426926587310148380048716924595090691391887656494140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082P05AtanP5 * (q11EdgeS001G008082P05AtanDown ^ 2)) = q11EdgeS001G008082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082P05AtanDown ^ 2) 5 q11EdgeS001G008082P05AtanP5 q11EdgeS001G008082P05AtanP6 q11EdgeS001G008082P05AtanP5_exact hBridge19
def q11EdgeS001G008082P05AtanSeries : QI := ⟨((245815618269646724867768635792851812663858927403812569449350088776828843450986981984928002497313538910906063329210826020405802706694112480043050017687122442945 : Rat) / (1287 * 2 ^ 520)), ((245815618273664449037176953270357355382352005306065936034172187052802173079413389674530213014522278661099784867713199943457404333663199501217269061196142118207 : Rat) / (1287 * 2 ^ 520))⟩
def q11EdgeS001G008082P05AtanShifted : QI := ⟨((245815618269646724867768635792851812663858927403812569449350088776828843450986981984928002497313538910906063329210826020405802706694112480043050017687122442945 : Rat) / (1287 * 2 ^ 520)), ((245815618273664449037176953270357355382352005306065936034172187052802173079413389674530213014522278661099784867713199943457404333663199501217269061196142118207 : Rat) / (1287 * 2 ^ 520))⟩
def q11EdgeS001G008082P05AtanPositive : QI := ⟨((638310709498388248367669683605911726502963608979640771218548817942163156762489069699556237484101679779015797000899413150302330961556648347564119695719627550846490674510812401 : Rat) / (122737884521484375 * 2 ^ 520)), ((638310709498771408404853045035982201077667525884404731986427017171802631133746193062052775237186882768393587183235324324474832764847127691160450246857371307782464503401294607 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS001G008082P05AtanValue : QI := ⟨((416481377675 : Rat) / 274877906944), ((832962755351 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_d8744c57a7764abc : q11EdgeS001G008082P05AtanSeries.lo = N3.frac (245815618269646724867768635792851812663858927403812569449350088776828843450986981984928002497313538910906063329210826020405802706694112480043050017687122442945) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5932f259f443646e : q11EdgeS001G008082P05AtanSeries.hi = N3.frac (245815618273664449037176953270357355382352005306065936034172187052802173079413389674530213014522278661099784867713199943457404333663199501217269061196142118207) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P05AtanSeries_exact : atser q11EdgeS001G008082P05AtanRatio = q11EdgeS001G008082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G008082P05AtanRatio q11EdgeS001G008082P05AtanDown q11EdgeS001G008082P05AtanUp q11EdgeS001G008082P05AtanH0 q11EdgeS001G008082P05AtanP6 q11EdgeS001G008082P05AtanSeries
    q11EdgeS001G008082P05AtanDown_exact q11EdgeS001G008082P05AtanUp_exact q11EdgeS001G008082P05AtanH0_exact q11EdgeS001G008082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P05AtanDown = N3.frac (61246544485) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G008082P05AtanUp = N3.frac (30623272243) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G008082P05AtanH0 = N3.frac (255378820401716996421045819175300223635042540951849442314667420218712922922883807040049325471886779028616033341305920924799) (((99 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f7392bc399117953
  have hBridge7 : q11EdgeS001G008082P05AtanP6 = N3.frac (2785987036523160640718462082016410639484062654381853023605348138850331644123426926587310148380048716924595090691391887656494140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ad34337c8a2ba33b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (61246544485 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61246544485 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G008082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (61246544485 : Int) * (255378820401716996421045819175300223635042540951849442314667420218712922922883807040049325471886779028616033341305920924799 : Int) * (((99 * 2 ^ 440 : Nat) : Int) : Int) = (15641070284260585591682168554343291160094081389274881111747719520405589463240779312364537189108157228659496974022536273914594293183515 : Int) * 1099511627776 * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G008082P05AtanDown * q11EdgeS001G008082P05AtanH0) = N3.frac (15641070284260585591682168554343291160094081389274881111747719520405589463240779312364537189108157228659496974022536273914594293183515) (((99 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (61246544485 : Int) * (2785987036523160640718462082016410639484062654381853023605348138850331644123426926587310148380048716924595090691391887656494140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (170632078967049077914564390267003812731187940810125341386976709870008793798808656089876520239250604427589385612642942653921590782930908203125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G008082P05AtanDown * q11EdgeS001G008082P05AtanP6) = N3.frac (170632078967049077914564390267003812731187940810125341386976709870008793798808656089876520239250604427589385612642942653921590782930908203125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (170632078967049077914564390267003812731187940810125341386976709870008793798808656089876520239250604427589385612642942653921590782930908203125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (170632078967049077914564390267003812731187940810125341386976709870008793798808656089876520239250604427589385612642942653921590782930908203125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G008082P05AtanDown * q11EdgeS001G008082P05AtanP6) / (13 : Rat)) = N3.frac (170632078967049077914564390267003812731187940810125341386976709870008793798808656089876520239250604427589385612642942653921590782930908203125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt32 : ((15641070284260585591682168554343291160094081389274881111747719520405589463240779312364537189108157228659496974022536273914594293183515 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (170632078967049077914564390267003812731187940810125341386976709870008793798808656089876520239250604427589385612642942653921590782930908203125 : Int) * ((99 * 2 ^ 440 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (245815618269646724867768635792851812663858927403812569449350088776828843450986981984928002497313538910906063329210826020405802706694112480043050017687122442945 : Int) * ((99 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G008082P05AtanDown * q11EdgeS001G008082P05AtanH0) - ((q11EdgeS001G008082P05AtanDown * q11EdgeS001G008082P05AtanP6) / (13 : Rat))) = N3.frac (245815618269646724867768635792851812663858927403812569449350088776828843450986981984928002497313538910906063329210826020405802706694112480043050017687122442945) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt37 : ((15641070284260585591682168554343291160094081389274881111747719520405589463240779312364537189108157228659496974022536273914594293183515 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (170632078967049077914564390267003812731187940810125341386976709870008793798808656089876520239250604427589385612642942653921590782930908203125 : Int) * ((99 * 2 ^ 440 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (245815618269646758652920271268569239747608200270567490224562369181646438072375536246669174661427444706457070700830502683104154009996757956518025038006946661695 : Int) * ((99 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G008082P05AtanDown * q11EdgeS001G008082P05AtanH0) + ((q11EdgeS001G008082P05AtanDown * q11EdgeS001G008082P05AtanP6) / (13 : Rat))) = N3.frac (245815618269646758652920271268569239747608200270567490224562369181646438072375536246669174661427444706457070700830502683104154009996757956518025038006946661695) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((30623272243 : Int) * 1099511627776 - (61246544485 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G008082P05AtanUp - q11EdgeS001G008082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt47 : ((245815618269646758652920271268569239747608200270567490224562369181646438072375536246669174661427444706457070700830502683104154009996757956518025038006946661695 : Int) * 1099511627776 + (1 : Int) * ((1287 * 2 ^ 520 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (245815618273664449037176953270357355382352005306065936034172187052802173079413389674530213014522278661099784867713199943457404333663199501217269061196142118207 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G008082P05AtanDown * q11EdgeS001G008082P05AtanH0) + ((q11EdgeS001G008082P05AtanDown * q11EdgeS001G008082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G008082P05AtanUp - q11EdgeS001G008082P05AtanDown)) = N3.frac (245815618273664449037176953270357355382352005306065936034172187052802173079413389674530213014522278661099784867713199943457404333663199501217269061196142118207) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G008082P05AtanSeries.lo = N3.frac (245815618269646724867768635792851812663858927403812569449350088776828843450986981984928002497313538910906063329210826020405802706694112480043050017687122442945) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d8744c57a7764abc
  have hBridge52 : q11EdgeS001G008082P05AtanSeries.hi = N3.frac (245815618273664449037176953270357355382352005306065936034172187052802173079413389674530213014522278661099784867713199943457404333663199501217269061196142118207) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5932f259f443646e
  have hInt53 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt54 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt55 : (245815618269646724867768635792851812663858927403812569449350088776828843450986981984928002497313538910906063329210826020405802706694112480043050017687122442945 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (245815618269646724867768635792851812663858927403812569449350088776828843450986981984928002497313538910906063329210826020405802706694112480043050017687122442945 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G008082P05AtanDown * q11EdgeS001G008082P05AtanH0) - ((q11EdgeS001G008082P05AtanDown * q11EdgeS001G008082P05AtanP6) / (13 : Rat))) = q11EdgeS001G008082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt58 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt59 : (245815618273664449037176953270357355382352005306065936034172187052802173079413389674530213014522278661099784867713199943457404333663199501217269061196142118207 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (245815618273664449037176953270357355382352005306065936034172187052802173079413389674530213014522278661099784867713199943457404333663199501217269061196142118207 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G008082P05AtanDown * q11EdgeS001G008082P05AtanH0) + ((q11EdgeS001G008082P05AtanDown * q11EdgeS001G008082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G008082P05AtanUp - q11EdgeS001G008082P05AtanDown)) = q11EdgeS001G008082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_af8196eb8d88a2f5 : q11EdgeS001G008082P05AtanShifted.lo = N3.frac (245815618269646724867768635792851812663858927403812569449350088776828843450986981984928002497313538910906063329210826020405802706694112480043050017687122442945) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_52ee58fd9b9f3e72 : q11EdgeS001G008082P05AtanShifted.hi = N3.frac (245815618273664449037176953270357355382352005306065936034172187052802173079413389674530213014522278661099784867713199943457404333663199501217269061196142118207) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P05AtanShifted_exact : atanS q11EdgeS001G008082P05AtanReduced = q11EdgeS001G008082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G008082P05AtanReduced q11EdgeS001G008082P05AtanRatio q11EdgeS001G008082P05AtanIndex q11EdgeS001G008082P05AtanSeries q11EdgeS001G008082P05AtanShifted
    q11EdgeS001G008082P05AtanIndex_exact q11EdgeS001G008082P05AtanRatio_exact q11EdgeS001G008082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P05AtanSeries.lo = N3.frac (245815618269646724867768635792851812663858927403812569449350088776828843450986981984928002497313538910906063329210826020405802706694112480043050017687122442945) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d8744c57a7764abc
  have hBridge5 : q11EdgeS001G008082P05AtanSeries.hi = N3.frac (245815618273664449037176953270357355382352005306065936034172187052802173079413389674530213014522278661099784867713199943457404333663199501217269061196142118207) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5932f259f443646e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt8 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt9 : ((0 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) + (245815618269646724867768635792851812663858927403812569449350088776828843450986981984928002497313538910906063329210826020405802706694112480043050017687122442945 : Int) * 1) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (245815618269646724867768635792851812663858927403812569449350088776828843450986981984928002497313538910906063329210826020405802706694112480043050017687122442945 : Int) * 1 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G008082P05AtanSeries.lo) = N3.frac (245815618269646724867768635792851812663858927403812569449350088776828843450986981984928002497313538910906063329210826020405802706694112480043050017687122442945) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt13 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt14 : ((0 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) + (245815618273664449037176953270357355382352005306065936034172187052802173079413389674530213014522278661099784867713199943457404333663199501217269061196142118207 : Int) * 1) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (245815618273664449037176953270357355382352005306065936034172187052802173079413389674530213014522278661099784867713199943457404333663199501217269061196142118207 : Int) * 1 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G008082P05AtanSeries.hi) = N3.frac (245815618273664449037176953270357355382352005306065936034172187052802173079413389674530213014522278661099784867713199943457404333663199501217269061196142118207) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G008082P05AtanShifted.lo = N3.frac (245815618269646724867768635792851812663858927403812569449350088776828843450986981984928002497313538910906063329210826020405802706694112480043050017687122442945) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af8196eb8d88a2f5
  have hBridge17 : q11EdgeS001G008082P05AtanShifted.hi = N3.frac (245815618273664449037176953270357355382352005306065936034172187052802173079413389674530213014522278661099784867713199943457404333663199501217269061196142118207) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_52ee58fd9b9f3e72
  have hInt18 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt19 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt20 : (245815618269646724867768635792851812663858927403812569449350088776828843450986981984928002497313538910906063329210826020405802706694112480043050017687122442945 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (245815618269646724867768635792851812663858927403812569449350088776828843450986981984928002497313538910906063329210826020405802706694112480043050017687122442945 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G008082P05AtanSeries.lo) = q11EdgeS001G008082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt23 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt24 : (245815618273664449037176953270357355382352005306065936034172187052802173079413389674530213014522278661099784867713199943457404333663199501217269061196142118207 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (245815618273664449037176953270357355382352005306065936034172187052802173079413389674530213014522278661099784867713199943457404333663199501217269061196142118207 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G008082P05AtanSeries.hi) = q11EdgeS001G008082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G008082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_81841799ce020355 : q11EdgeS001G008082P05AtanPositive.lo = N3.frac (638310709498388248367669683605911726502963608979640771218548817942163156762489069699556237484101679779015797000899413150302330961556648347564119695719627550846490674510812401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c9cb25b70e4bef93 : q11EdgeS001G008082P05AtanPositive.hi = N3.frac (638310709498771408404853045035982201077667525884404731986427017171802631133746193062052775237186882768393587183235324324474832764847127691160450246857371307782464503401294607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082P05AtanPositive_exact : atanP q11EdgeS001G008082P05AtanMagnitude = q11EdgeS001G008082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G008082P05AtanMagnitude q11EdgeS001G008082P05AtanReduced q11EdgeS001G008082P05AtanShifted q11EdgeS001G008082P05AtanPositive
    q11EdgeS001G008082P05AtanReduced_exact q11EdgeS001G008082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P05AtanMagnitude = N3.frac (956237531973296446837) (53265689112500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (53265689112500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53265689112499999999 rfl
  have hInt7 : (1 : Int) * 53265689112500000000 < (956237531973296446837 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 902971842860796446836 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G008082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G008082P05AtanShifted.lo = N3.frac (245815618269646724867768635792851812663858927403812569449350088776828843450986981984928002497313538910906063329210826020405802706694112480043050017687122442945) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af8196eb8d88a2f5
  have hBridge24 : q11EdgeS001G008082P05AtanShifted.hi = N3.frac (245815618273664449037176953270357355382352005306065936034172187052802173079413389674530213014522278661099784867713199943457404333663199501217269061196142118207) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_52ee58fd9b9f3e72
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) - (245815618273664449037176953270357355382352005306065936034172187052802173079413389674530213014522278661099784867713199943457404333663199501217269061196142118207 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (638310709498388248367669683605911726502963608979640771218548817942163156762489069699556237484101679779015797000899413150302330961556648347564119695719627550846490674510812401 : Int) * 100000000000000000000 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G008082P05AtanShifted.hi) = N3.frac (638310709498388248367669683605911726502963608979640771218548817942163156762489069699556237484101679779015797000899413150302330961556648347564119695719627550846490674510812401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) - (245815618269646724867768635792851812663858927403812569449350088776828843450986981984928002497313538910906063329210826020405802706694112480043050017687122442945 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (638310709498771408404853045035982201077667525884404731986427017171802631133746193062052775237186882768393587183235324324474832764847127691160450246857371307782464503401294607 : Int) * 200000000000000000000 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G008082P05AtanShifted.lo) = N3.frac (638310709498771408404853045035982201077667525884404731986427017171802631133746193062052775237186882768393587183235324324474832764847127691160450246857371307782464503401294607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G008082P05AtanPositive.lo = N3.frac (638310709498388248367669683605911726502963608979640771218548817942163156762489069699556237484101679779015797000899413150302330961556648347564119695719627550846490674510812401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_81841799ce020355
  have hBridge46 : q11EdgeS001G008082P05AtanPositive.hi = N3.frac (638310709498771408404853045035982201077667525884404731986427017171802631133746193062052775237186882768393587183235324324474832764847127691160450246857371307782464503401294607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c9cb25b70e4bef93
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (638310709498388248367669683605911726502963608979640771218548817942163156762489069699556237484101679779015797000899413150302330961556648347564119695719627550846490674510812401 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (638310709498388248367669683605911726502963608979640771218548817942163156762489069699556237484101679779015797000899413150302330961556648347564119695719627550846490674510812401 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G008082P05AtanShifted.hi) = q11EdgeS001G008082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (638310709498771408404853045035982201077667525884404731986427017171802631133746193062052775237186882768393587183235324324474832764847127691160450246857371307782464503401294607 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (638310709498771408404853045035982201077667525884404731986427017171802631133746193062052775237186882768393587183235324324474832764847127691160450246857371307782464503401294607 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G008082P05AtanShifted.lo) = q11EdgeS001G008082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G008082P05AtanValue_exact : atanI q11EdgeS001G008082P05AtanArgument = q11EdgeS001G008082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G008082P05AtanArgument q11EdgeS001G008082P05AtanMagnitude q11EdgeS001G008082P05AtanPositive q11EdgeS001G008082P05AtanValue
    q11EdgeS001G008082P05AtanMagnitude_exact q11EdgeS001G008082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P05AtanArgument = N3.frac (956237531973296446837) (53265689112500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (53265689112500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53265689112499999999 rfl
  have hInt7 : (0 : Int) * 53265689112500000000 ≤ (956237531973296446837 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 956237531973296446837 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G008082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G008082P05AtanPositive.lo = N3.frac (638310709498388248367669683605911726502963608979640771218548817942163156762489069699556237484101679779015797000899413150302330961556648347564119695719627550846490674510812401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_81841799ce020355
  have hBridge10 : q11EdgeS001G008082P05AtanPositive.hi = N3.frac (638310709498771408404853045035982201077667525884404731986427017171802631133746193062052775237186882768393587183235324324474832764847127691160450246857371307782464503401294607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c9cb25b70e4bef93
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1665925510700 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (638310709498388248367669683605911726502963608979640771218548817942163156762489069699556237484101679779015797000899413150302330961556648347564119695719627550846490674510812401 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 265012430756769648218931501123316279027665047231483073455736919182956086534668952947108899604945763059275931420694213942812474508140623032829986384285328228587535535676850176 rfl
  have hInt13 : (638310709498388248367669683605911726502963608979640771218548817942163156762489069699556237484101679779015797000899413150302330961556648347564119695719627550846490674510812401 : Int) * 1099511627776 < ((1665925510700 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 156272940479463810451766012858395731862616784094259364950762679891016333062612662266367961277398101966043184826522767196073786409314827053133395116467362971412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS001G008082P05AtanPositive.lo) = N3.frac (1665925510700) 1099511627776 := root129_rdn_cert (1665925510700 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1665925510702 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (638310709498771408404853045035982201077667525884404731986427017171802631133746193062052775237186882768393587183235324324474832764847127691160450246857371307782464503401294607 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 265015975702726601708356681171129257337449288856502363733765011674937522671194073792581143592757218835906352308032140358136509631590579088886451864186911843696921888300204031 rfl
  have hInt17 : (638310709498771408404853045035982201077667525884404731986427017171802631133746193062052775237186882768393587183235324324474832764847127691160450246857371307782464503401294607 : Int) * 1099511627776 ≤ (1665925510702 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 156269395533506856962340832810582753552832542469240074672734587399034896926087541420895717289586646189412763939184840780749751285864870997076929636565779356303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS001G008082P05AtanPositive.hi) = N3.frac (1665925510702) 1099511627776 := root129_rup_cert (1665925510702 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G008082P05AtanValue.lo = N3.frac (416481377675) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G008082P05AtanValue.hi = N3.frac (832962755351) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1665925510700 : Int) * 274877906944 = (416481377675 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G008082P05AtanPositive.lo) = q11EdgeS001G008082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1665925510702 : Int) * 549755813888 = (832962755351 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G008082P05AtanPositive.hi) = q11EdgeS001G008082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G008082P05 : EV := ⟨⟨((-411728804165 : Rat) / 549755813888), ((-102932201041 : Rat) / 137438953472)⟩, ⟨((935507686769 : Rat) / 2199023255552), ((935507686771 : Rat) / 2199023255552)⟩, ⟨((416481377675 : Rat) / 274877906944), ((832962755351 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G008082P05AtU_exact : edge q11EdgeS001G008082P05U q11EdgeS001G008082Y = q11EdgeS001G008082P05 := by
  refine q11Edge082_exact q11EdgeS001G008082P05U q11EdgeS001G008082Y q11EdgeS001G008082P05LogArgument q11EdgeS001G008082P05AtanArgument q11EdgeS001G008082P05LogValue q11EdgeS001G008082P05AtanValue q11EdgeS001G008082P05
    q11EdgeS001G008082P05LogArgument_exact q11EdgeS001G008082P05AtanArgument_exact q11EdgeS001G008082P05LogValue_exact q11EdgeS001G008082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082P05U = N3.frac (956237531973296446837) (625865653557065502500) := rfl
  have hBridge5 : q11EdgeS001G008082Y = N3.frac (21306275645000000) (250346261422826201) := rfl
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
  have hInt17 : 0 < (625865653557065502500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625865653557065502499 rfl
  have hInt18 : (0 : Int) * 625865653557065502500 ≤ (956237531973296446837 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 956237531973296446837 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G008082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250346261422826201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250346261422826200 rfl
  have hInt22 : (0 : Int) * 250346261422826201 ≤ (21306275645000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21306275645000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G008082P05LogValue.lo = N3.frac (935507686769) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G008082P05LogValue.hi = N3.frac (935507686771) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (935507686769 : Int) * (2199023255552 : Int) = (935507686769 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P05LogValue.lo) = N3.frac (935507686769) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (935507686771 : Int) * (2199023255552 : Int) = (935507686771 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P05LogValue.hi) = N3.frac (935507686771) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G008082P05AtanValue.lo = N3.frac (416481377675) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G008082P05AtanValue.hi = N3.frac (832962755351) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((935507686769 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1263515568783 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1263515568783) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (625865653557065502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1376293127023238350319260794880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (956237531973296446837 : Int) * (-1263515568783 : Int) * (1376293127023238350319260794880000 : Int) = (-1208221009102891808392724976289371 : Int) * 625865653557065502500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G008082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P05LogValue.lo) - (1 : Rat))) = N3.frac (-1208221009102891808392724976289371) (1376293127023238350319260794880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1075229005486904961186922496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (21306275645000000 : Int) * (416481377675 : Int) * (1075229005486904961186922496 : Int) = (138651047402389050396484375 : Int) * 250346261422826201 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G008082Y * q11EdgeS001G008082P05AtanValue.lo) = N3.frac (138651047402389050396484375) (1075229005486904961186922496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1376293127023238350319260794880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1075229005486904961186922496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1376293127023238350319260794880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1208221009102891808392724976289371 : Int) * 1075229005486904961186922496 + (138651047402389050396484375 : Int) * 1376293127023238350319260794880000) * (1376293127023238350319260794880000 : Int) = (-1030747668427833823885224976289371 : Int) * 1376293127023238350319260794880000 * 1075229005486904961186922496 := rfl
  have hBridge57 : ((q11EdgeS001G008082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082P05AtanValue.lo)) = N3.frac (-1030747668427833823885224976289371) (1376293127023238350319260794880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((935507686771 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1263515568781 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1263515568781) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (625865653557065502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1376293127023238350319260794880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (956237531973296446837 : Int) * (-1263515568781 : Int) * (1376293127023238350319260794880000 : Int) = (-1208221009100979333328778383395697 : Int) * 625865653557065502500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G008082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P05LogValue.hi) - (1 : Rat))) = N3.frac (-1208221009100979333328778383395697) (1376293127023238350319260794880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2150458010973809922373844992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (21306275645000000 : Int) * (832962755351 : Int) * (2150458010973809922373844992 : Int) = (277302094805111011349921875 : Int) * 250346261422826201 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G008082Y * q11EdgeS001G008082P05AtanValue.hi) = N3.frac (277302094805111011349921875) (2150458010973809922373844992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1376293127023238350319260794880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2150458010973809922373844992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1376293127023238350319260794880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1208221009100979333328778383395697 : Int) * 2150458010973809922373844992 + (277302094805111011349921875 : Int) * 1376293127023238350319260794880000) * (1376293127023238350319260794880000 : Int) = (-1030747668425708286064828383395697 : Int) * 1376293127023238350319260794880000 * 2150458010973809922373844992 := rfl
  have hBridge77 : ((q11EdgeS001G008082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082P05AtanValue.hi)) = N3.frac (-1030747668425708286064828383395697) (1376293127023238350319260794880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1376293127023238350319260794880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-823457608330 : Int) * 1376293127023238350319260794880000 ≤ (-1030747668427833823885224976289371 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168453799758963809522196733231104 rfl
  have hInt80 : (-1030747668427833823885224976289371 : Int) * 1099511627776 < ((-823457608330 : Int)+1) * 1376293127023238350319260794880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1207839327264274540797064061648895 rfl
  have hBridge81 : (rdn ((q11EdgeS001G008082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082P05AtanValue.lo))) = N3.frac (-823457608330) 1099511627776 := root129_rdn_cert (-823457608330 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1376293127023238350319260794880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-823457608328 : Int)-1) * 1376293127023238350319260794880000 < (-1030747668425708286064828383395697 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1129214221539434445610829771440127 rfl
  have hInt84 : (-1030747668425708286064828383395697 : Int) * 1099511627776 ≤ (-823457608328 : Int) * 1376293127023238350319260794880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 247078905483803904708431023439872 rfl
  have hBridge85 : (rup ((q11EdgeS001G008082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082P05AtanValue.hi))) = N3.frac (-823457608328) 1099511627776 := root129_rup_cert (-823457608328 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G008082P05.g.lo = N3.frac (-411728804165) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-823457608330 : Int) * 549755813888 = (-411728804165 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G008082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082P05AtanValue.lo))) = q11EdgeS001G008082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G008082P05.g.hi = N3.frac (-102932201041) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-823457608328 : Int) * 137438953472 = (-102932201041 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G008082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082P05AtanValue.hi))) = q11EdgeS001G008082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G008082P05.l.lo = N3.frac (935507686769) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (935507686769 : Int) * 2199023255552 = (935507686769 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P05LogValue.lo) = q11EdgeS001G008082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G008082P05.l.hi = N3.frac (935507686771) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (935507686771 : Int) * 2199023255552 = (935507686771 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082P05LogValue.hi) = q11EdgeS001G008082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G008082P05.a.lo = N3.frac (416481377675) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (416481377675 : Int) * 274877906944 = (416481377675 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G008082P05AtanValue.lo = q11EdgeS001G008082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G008082P05.a.hi = N3.frac (832962755351) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (832962755351 : Int) * 549755813888 = (832962755351 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G008082P05AtanValue.hi = q11EdgeS001G008082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G008082P05_exact : edge (q11EdgeS001G008082X - pinnedEdge 5) q11EdgeS001G008082Y = q11EdgeS001G008082P05 := by
  rw [q11EdgeS001G008082P05U_exact]
  exact q11EdgeS001G008082P05AtU_exact

end Li2Lean.P0.Q11Data
end
