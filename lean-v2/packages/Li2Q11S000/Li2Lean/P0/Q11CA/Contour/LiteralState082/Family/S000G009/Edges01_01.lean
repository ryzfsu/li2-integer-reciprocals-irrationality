/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G009.Coordinates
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
def q11EdgeS000G009082P01U : Rat := ((1269607572013974648007 : Rat) / 625033183522515902500)
def q11EdgeS000G009082P01LogArgument : Rat := ((1612012147984235849539295358794919549072049 : Rat) / 390666480504291044688408183365389506250000)
def q11EdgeS000G009082P01AtanArgument : Rat := ((181372510287710664001 : Rat) / 1489836787500000000)
theorem q11EdgeS000G009082P01U_exact : q11EdgeS000G009082X - pinnedEdge 1 = q11EdgeS000G009082P01U := by
  have hBridge1 : q11EdgeS000G009082X = N3.frac (3007990031669836222889) (1250066367045031805000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250066367045031805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (625033183522515902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007990031669836222889 : Int) * 32 - (12 : Int) * 1250066367045031805000) * (625033183522515902500 : Int) = (1269607572013974648007 : Int) * 1250066367045031805000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G009082X - pinnedEdge 1) = N3.frac (1269607572013974648007) (625033183522515902500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G009082P01U = N3.frac (1269607572013974648007) (625033183522515902500) := rfl
  have hInt9 : (625033183522515902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (625033183522515902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1269607572013974648007 : Int) * 625033183522515902500 = (1269607572013974648007 : Int) * 625033183522515902500 := rfl
  have hBridge12 : (q11EdgeS000G009082X - pinnedEdge 1) = q11EdgeS000G009082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G009082P01LogArgument_exact : q11EdgeS000G009082P01U ^ 2 + q11EdgeS000G009082Y ^ 2 = q11EdgeS000G009082P01LogArgument := by
  have hBridge1 : q11EdgeS000G009082P01U = N3.frac (1269607572013974648007) (625033183522515902500) := rfl
  have hInt2 : (625033183522515902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (625033183522515902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (390666480504291044688408183365389506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1269607572013974648007 : Int) * (1269607572013974648007 : Int) * (390666480504291044688408183365389506250000 : Int) = (1611903386915219821851639108794919549072049 : Int) * 625033183522515902500 * 625033183522515902500 := rfl
  have hBridge6 : (q11EdgeS000G009082P01U * q11EdgeS000G009082P01U) = N3.frac (1611903386915219821851639108794919549072049) (390666480504291044688408183365389506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P01U ^ 2) = (q11EdgeS000G009082P01U * q11EdgeS000G009082P01U) := pow_two q11EdgeS000G009082P01U
  have hBridge8 : (q11EdgeS000G009082P01U ^ 2) = N3.frac (1611903386915219821851639108794919549072049) (390666480504291044688408183365389506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082Y = N3.frac (4171543005000000) (250013273409006361) := rfl
  have hInt10 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62506636880686567150145309338462321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4171543005000000 : Int) * (4171543005000000 : Int) * (62506636880686567150145309338462321 : Int) = (17401771042564430025000000000000 : Int) * 250013273409006361 * 250013273409006361 := rfl
  have hBridge14 : (q11EdgeS000G009082Y * q11EdgeS000G009082Y) = N3.frac (17401771042564430025000000000000) (62506636880686567150145309338462321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G009082Y ^ 2) = (q11EdgeS000G009082Y * q11EdgeS000G009082Y) := pow_two q11EdgeS000G009082Y
  have hBridge16 : (q11EdgeS000G009082Y ^ 2) = N3.frac (17401771042564430025000000000000) (62506636880686567150145309338462321) := hBridge15.trans hBridge14
  have hInt17 : (390666480504291044688408183365389506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62506636880686567150145309338462321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390666480504291044688408183365389506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1611903386915219821851639108794919549072049 : Int) * 62506636880686567150145309338462321 + (17401771042564430025000000000000 : Int) * 390666480504291044688408183365389506250000) * (390666480504291044688408183365389506250000 : Int) = (1612012147984235849539295358794919549072049 : Int) * 390666480504291044688408183365389506250000 * 62506636880686567150145309338462321 := rfl
  have hBridge21 : ((q11EdgeS000G009082P01U ^ 2) + (q11EdgeS000G009082Y ^ 2)) = N3.frac (1612012147984235849539295358794919549072049) (390666480504291044688408183365389506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G009082P01LogArgument = N3.frac (1612012147984235849539295358794919549072049) (390666480504291044688408183365389506250000) := rfl
  have hInt23 : (390666480504291044688408183365389506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (390666480504291044688408183365389506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1612012147984235849539295358794919549072049 : Int) * 390666480504291044688408183365389506250000 = (1612012147984235849539295358794919549072049 : Int) * 390666480504291044688408183365389506250000 := rfl
  have hBridge26 : ((q11EdgeS000G009082P01U ^ 2) + (q11EdgeS000G009082Y ^ 2)) = q11EdgeS000G009082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G009082P01AtanArgument_exact : q11EdgeS000G009082P01U / q11EdgeS000G009082Y = q11EdgeS000G009082P01AtanArgument := by
  have hBridge1 : q11EdgeS000G009082P01U = N3.frac (1269607572013974648007) (625033183522515902500) := rfl
  have hBridge2 : q11EdgeS000G009082Y = N3.frac (4171543005000000) (250013273409006361) := rfl
  have hInt3 : (625033183522515902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1489836787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4171543005000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1269607572013974648007 : Int) * 250013273409006361 * (1489836787500000000 : Int) = (181372510287710664001 : Int) * 625033183522515902500 * (4171543005000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G009082P01U / q11EdgeS000G009082Y) = N3.frac (181372510287710664001) (1489836787500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G009082P01AtanArgument = N3.frac (181372510287710664001) (1489836787500000000) := rfl
  have hInt10 : (1489836787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1489836787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (181372510287710664001 : Int) * 1489836787500000000 = (181372510287710664001 : Int) * 1489836787500000000 := rfl
  have hBridge13 : (q11EdgeS000G009082P01U / q11EdgeS000G009082Y) = q11EdgeS000G009082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G009082P01LogK : Int := 2
def q11EdgeS000G009082P01LogDown : Rat := ((283558065075 : Rat) / 274877906944)
def q11EdgeS000G009082P01LogUp : Rat := ((1134232260301 : Rat) / 1099511627776)
def q11EdgeS000G009082P01LogY : Rat := ((8680158131 : Rat) / 558435972019)
theorem q11EdgeS000G009082P01LogK_exact : logRed q11EdgeS000G009082P01LogArgument = q11EdgeS000G009082P01LogK := by
  have hBridge1 : q11EdgeS000G009082P01LogArgument = N3.frac (1612012147984235849539295358794919549072049) (390666480504291044688408183365389506250000) := rfl
  have hInt2 : (390666480504291044688408183365389506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (148766711083190345318006590006468088350449 : Int) * 1612012147984235849539295358794919549072049 + (-613858002796146730867396993629931627652810 : Int) * 390666480504291044688408183365389506250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G009082P01LogArgument.num = (1612012147984235849539295358794919549072049 : Int) ∧ q11EdgeS000G009082P01LogArgument.den = (390666480504291044688408183365389506250000 : Nat) := N3.canonical hInt2 (148766711083190345318006590006468088350449) (-613858002796146730867396993629931627652810) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1612012147984235849539295358794919549072049 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1612012147984235849539295358794919549072049 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1612012147984235849539295358794919549072049 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 390666480504291044688408183365389506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (390666480504291044688408183365389506250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 390666480504291044688408183365389506250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (390666480504291044688408183365389506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1612012147984235849539295358794919549072049 : Int) * 1 * (1562665922017164178753632733461558025000000 : Int) = (1612012147984235849539295358794919549072049 : Int) * 390666480504291044688408183365389506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G009082P01LogArgument / pow2z (2 : Int)) = N3.frac (1612012147984235849539295358794919549072049) (1562665922017164178753632733461558025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1562665922017164178753632733461558025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562665922017164178753632733461558024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1612012147984235849539295358794919549072049 : Int) * 3 ≤ (4 : Int) * 1562665922017164178753632733461558025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1414627244115949166396644857461473452783853 rfl
  have hBridge42 : (q11EdgeS000G009082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1562665922017164178753632733461558025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562665922017164178753632733461558024999999 rfl
  have hInt45 : (2 : Int) * 1562665922017164178753632733461558025000000 ≤ (1612012147984235849539295358794919549072049 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1710704599918379191110620609461642597216147 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G009082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 138 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G009082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G009082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1612012147984235849539295358794919549072049 : Int) - (Nat.log2 390666480504291044688408183365389506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G009082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G009082P01LogDown_exact : rdn (q11EdgeS000G009082P01LogArgument / pow2z q11EdgeS000G009082P01LogK) = q11EdgeS000G009082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G009082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G009082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G009082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P01LogArgument = N3.frac (1612012147984235849539295358794919549072049) (390666480504291044688408183365389506250000) := rfl
  have hInt10 : (390666480504291044688408183365389506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1612012147984235849539295358794919549072049 : Int) * 1 * (1562665922017164178753632733461558025000000 : Int) = (1612012147984235849539295358794919549072049 : Int) * 390666480504291044688408183365389506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P01LogArgument / pow2z q11EdgeS000G009082P01LogK) = N3.frac (1612012147984235849539295358794919549072049) (1562665922017164178753632733461558025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1562665922017164178753632733461558025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1134232260300 : Int) * 1562665922017164178753632733461558025000000 ≤ (1612012147984235849539295358794919549072049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1521694250518767514473549303818598793633024 rfl
  have hInt18 : (1612012147984235849539295358794919549072049 : Int) * 1099511627776 < ((1134232260300 : Int)+1) * 1562665922017164178753632733461558025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40971671498396664280083429642959231366975 rfl
  have hBridge19 : (rdn (q11EdgeS000G009082P01LogArgument / pow2z q11EdgeS000G009082P01LogK)) = N3.frac (1134232260300) 1099511627776 := root129_rdn_cert (1134232260300 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G009082P01LogDown = N3.frac (283558065075) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1134232260300 : Int) * 274877906944 = (283558065075 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G009082P01LogArgument / pow2z q11EdgeS000G009082P01LogK)) = q11EdgeS000G009082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G009082P01LogUp_exact : rup (q11EdgeS000G009082P01LogArgument / pow2z q11EdgeS000G009082P01LogK) = q11EdgeS000G009082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G009082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G009082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G009082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P01LogArgument = N3.frac (1612012147984235849539295358794919549072049) (390666480504291044688408183365389506250000) := rfl
  have hInt10 : (390666480504291044688408183365389506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1562665922017164178753632733461558025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1612012147984235849539295358794919549072049 : Int) * 1 * (1562665922017164178753632733461558025000000 : Int) = (1612012147984235849539295358794919549072049 : Int) * 390666480504291044688408183365389506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P01LogArgument / pow2z q11EdgeS000G009082P01LogK) = N3.frac (1612012147984235849539295358794919549072049) (1562665922017164178753632733461558025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1562665922017164178753632733461558025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1134232260301 : Int)-1) * 1562665922017164178753632733461558025000000 < (1612012147984235849539295358794919549072049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1521694250518767514473549303818598793633023 rfl
  have hInt18 : (1612012147984235849539295358794919549072049 : Int) * 1099511627776 ≤ (1134232260301 : Int) * 1562665922017164178753632733461558025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40971671498396664280083429642959231366976 rfl
  have hBridge19 : (rup (q11EdgeS000G009082P01LogArgument / pow2z q11EdgeS000G009082P01LogK)) = N3.frac (1134232260301) 1099511627776 := root129_rup_cert (1134232260301 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G009082P01LogUp = N3.frac (1134232260301) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1134232260301 : Int) * 1099511627776 = (1134232260301 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G009082P01LogArgument / pow2z q11EdgeS000G009082P01LogK)) = q11EdgeS000G009082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G009082P01LogY_exact : logCoordinate q11EdgeS000G009082P01LogDown = q11EdgeS000G009082P01LogY := by
  have hBridge1 : q11EdgeS000G009082P01LogDown = N3.frac (283558065075) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((283558065075 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (8680158131 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G009082P01LogDown - (1 : Rat)) = N3.frac (8680158131) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((283558065075 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (558435972019 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G009082P01LogDown + (1 : Rat)) = N3.frac (558435972019) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (558435972019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (558435972019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8680158131 : Int) * 274877906944 * (558435972019 : Int) = (8680158131 : Int) * 274877906944 * (558435972019 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G009082P01LogDown - (1 : Rat)) / (q11EdgeS000G009082P01LogDown + (1 : Rat))) = N3.frac (8680158131) (558435972019) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G009082P01LogDown = ((q11EdgeS000G009082P01LogDown - (1 : Rat)) / (q11EdgeS000G009082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G009082P01LogDown = N3.frac (8680158131) (558435972019) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G009082P01LogY = N3.frac (8680158131) (558435972019) := rfl
  have hInt23 : (558435972019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (558435972019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8680158131 : Int) * 558435972019 = (8680158131 : Int) * 558435972019 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G009082P01LogDown = q11EdgeS000G009082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G009082P01LogH0 : Rat := ((10220498469357297315095491249441661472787473049705328394808895198793705278693778285749950004097730102039843479652293109708 : Rat) / 10219675303576100083040071805306422243776795720647624674243297853741099806400513401192289584413524688518437757977197480465)
def q11EdgeS000G009082P01LogH1 : Rat := ((10925266375687540203491611161420639407407619091618129968537074084260259691746952015759244002244163 : Rat) / 32771047689408175769236366768382354719188308803757132385531881717458684250764695154907676063697065)
def q11EdgeS000G009082P01LogH2 : Rat := ((21020764479455441929720416759783253685854363900742378957911973227763295328 : Rat) / 105085683718901324941895103709028847253179959280929375107341427012224097665)
def q11EdgeS000G009082P01LogH3 : Rat := ((9629646784940006731169367009762425259165416289119 : Rat) / 67394860410508850327003010595318653418854042168453)
def q11EdgeS000G009082P01LogH4 : Rat := ((3431036189599471349018420 : Rat) / 30873222749635729742699739)
def q11EdgeS000G009082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G009082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G009082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G009082P01LogP1 : Rat := ((75345145179165413161 : Rat) / 311850734844805350936361)
def q11EdgeS000G009082P01LogP2 : Rat := ((5676890902069513099301151963151832011921 : Rat) / 97250880823245094266959611248656065539471922321)
def q11EdgeS000G009082P01LogP3 : Rat := ((427726169182710768485450997709101951795173703734891842292281 : Rat) / 30327758649033571411802338732764458081725817974294191950170686006413881)
def q11EdgeS000G009082P01LogP4 : Rat := ((32227090313999610165989896346446600599761288691746269692253550061689978686110241 : Rat) / 9457733820897020424022039471394618966576712497476805883270384334042910317681008702715058027041)
def q11EdgeS000G009082P01LogP5 : Rat := ((2428154798410376108984584186540504926408770852546664679602466686155930007123567663320170260758281801 : Rat) / 2949401242013304497269861992873426332980316225295129776116391876981558385685573853157947932009675234781655918608137801)
def q11EdgeS000G009082P01LogP6 : Rat := ((182949675803716915112038999895227982014799829558485399321723781179589672056441957106661083300618202040828809028632182961 : Rat) / 919772944674030596550296165401740388744077706852002533704065321109339779704584489205379481077877743768320901623952546029701419425869869482161)
theorem q11EdgeS000G009082P01LogH6_exact : hsum (q11EdgeS000G009082P01LogY ^ 2) 6 0 = q11EdgeS000G009082P01LogH6 := by
  have hBridge1 : q11EdgeS000G009082P01LogY = N3.frac (8680158131) (558435972019) := rfl
  have hInt2 : (558435972019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (558435972019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (311850734844805350936361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8680158131 : Int) * (8680158131 : Int) * (311850734844805350936361 : Int) = (75345145179165413161 : Int) * 558435972019 * 558435972019 := rfl
  have hBridge6 : (q11EdgeS000G009082P01LogY * q11EdgeS000G009082P01LogY) = N3.frac (75345145179165413161) (311850734844805350936361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P01LogY ^ 2) = (q11EdgeS000G009082P01LogY * q11EdgeS000G009082P01LogY) := pow_two q11EdgeS000G009082P01LogY
  have hBridge8 : (q11EdgeS000G009082P01LogY ^ 2) = N3.frac (75345145179165413161) (311850734844805350936361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G009082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G009082P01LogH5_exact : hsum (q11EdgeS000G009082P01LogY ^ 2) 5 1 = q11EdgeS000G009082P01LogH5 := by
  have hBridge1 : q11EdgeS000G009082P01LogY = N3.frac (8680158131) (558435972019) := rfl
  have hInt2 : (558435972019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (558435972019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (311850734844805350936361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8680158131 : Int) * (8680158131 : Int) * (311850734844805350936361 : Int) = (75345145179165413161 : Int) * 558435972019 * 558435972019 := rfl
  have hBridge6 : (q11EdgeS000G009082P01LogY * q11EdgeS000G009082P01LogY) = N3.frac (75345145179165413161) (311850734844805350936361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P01LogY ^ 2) = (q11EdgeS000G009082P01LogY * q11EdgeS000G009082P01LogY) := pow_two q11EdgeS000G009082P01LogY
  have hBridge8 : (q11EdgeS000G009082P01LogY ^ 2) = N3.frac (75345145179165413161) (311850734844805350936361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (311850734844805350936361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75345145179165413161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 311850734844805350936361 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G009082P01LogY ^ 2) * q11EdgeS000G009082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G009082P01LogY ^ 2) * q11EdgeS000G009082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G009082P01LogY ^ 2) * q11EdgeS000G009082P01LogH6)) = q11EdgeS000G009082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082P01LogY ^ 2) 5 0 q11EdgeS000G009082P01LogH6 q11EdgeS000G009082P01LogH5 q11EdgeS000G009082P01LogH6_exact hBridge32
theorem q11EdgeS000G009082P01LogH4_exact : hsum (q11EdgeS000G009082P01LogY ^ 2) 4 2 = q11EdgeS000G009082P01LogH4 := by
  have hBridge1 : q11EdgeS000G009082P01LogY = N3.frac (8680158131) (558435972019) := rfl
  have hInt2 : (558435972019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (558435972019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (311850734844805350936361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8680158131 : Int) * (8680158131 : Int) * (311850734844805350936361 : Int) = (75345145179165413161 : Int) * 558435972019 * 558435972019 := rfl
  have hBridge6 : (q11EdgeS000G009082P01LogY * q11EdgeS000G009082P01LogY) = N3.frac (75345145179165413161) (311850734844805350936361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P01LogY ^ 2) = (q11EdgeS000G009082P01LogY * q11EdgeS000G009082P01LogY) := pow_two q11EdgeS000G009082P01LogY
  have hBridge8 : (q11EdgeS000G009082P01LogY ^ 2) = N3.frac (75345145179165413161) (311850734844805350936361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P01LogH4 = N3.frac (3431036189599471349018420) (30873222749635729742699739) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (311850734844805350936361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3430358083292858860299971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75345145179165413161 : Int) * (1 : Int) * (3430358083292858860299971 : Int) = (75345145179165413161 : Int) * 311850734844805350936361 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G009082P01LogY ^ 2) * q11EdgeS000G009082P01LogH5) = N3.frac (75345145179165413161) (3430358083292858860299971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3430358083292858860299971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (30873222749635729742699739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3430358083292858860299971 + (75345145179165413161 : Int) * 9) * (30873222749635729742699739 : Int) = (3431036189599471349018420 : Int) * 9 * 3430358083292858860299971 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G009082P01LogY ^ 2) * q11EdgeS000G009082P01LogH5)) = N3.frac (3431036189599471349018420) (30873222749635729742699739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30873222749635729742699739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30873222749635729742699739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3431036189599471349018420 : Int) * 30873222749635729742699739 = (3431036189599471349018420 : Int) * 30873222749635729742699739 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G009082P01LogY ^ 2) * q11EdgeS000G009082P01LogH5)) = q11EdgeS000G009082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082P01LogY ^ 2) 4 1 q11EdgeS000G009082P01LogH5 q11EdgeS000G009082P01LogH4 q11EdgeS000G009082P01LogH5_exact hBridge32
theorem q11EdgeS000G009082P01LogH3_exact : hsum (q11EdgeS000G009082P01LogY ^ 2) 3 3 = q11EdgeS000G009082P01LogH3 := by
  have hBridge1 : q11EdgeS000G009082P01LogY = N3.frac (8680158131) (558435972019) := rfl
  have hInt2 : (558435972019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (558435972019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (311850734844805350936361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8680158131 : Int) * (8680158131 : Int) * (311850734844805350936361 : Int) = (75345145179165413161 : Int) * 558435972019 * 558435972019 := rfl
  have hBridge6 : (q11EdgeS000G009082P01LogY * q11EdgeS000G009082P01LogY) = N3.frac (75345145179165413161) (311850734844805350936361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P01LogY ^ 2) = (q11EdgeS000G009082P01LogY * q11EdgeS000G009082P01LogY) := pow_two q11EdgeS000G009082P01LogY
  have hBridge8 : (q11EdgeS000G009082P01LogY ^ 2) = N3.frac (75345145179165413161) (311850734844805350936361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P01LogH3 = N3.frac (9629646784940006731169367009762425259165416289119) (67394860410508850327003010595318653418854042168453) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082P01LogH4 = N3.frac (3431036189599471349018420) (30873222749635729742699739) := rfl
  have hInt19 : (311850734844805350936361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30873222749635729742699739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9627837201501264332429001513616950488407720309779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75345145179165413161 : Int) * (3431036189599471349018420 : Int) * (9627837201501264332429001513616950488407720309779 : Int) = (258511919820342677195070877924967251099425620 : Int) * 311850734844805350936361 * 30873222749635729742699739 := rfl
  have hBridge23 : ((q11EdgeS000G009082P01LogY ^ 2) * q11EdgeS000G009082P01LogH4) = N3.frac (258511919820342677195070877924967251099425620) (9627837201501264332429001513616950488407720309779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9627837201501264332429001513616950488407720309779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (67394860410508850327003010595318653418854042168453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9627837201501264332429001513616950488407720309779 + (258511919820342677195070877924967251099425620 : Int) * 7) * (67394860410508850327003010595318653418854042168453 : Int) = (9629646784940006731169367009762425259165416289119 : Int) * 7 * 9627837201501264332429001513616950488407720309779 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G009082P01LogY ^ 2) * q11EdgeS000G009082P01LogH4)) = N3.frac (9629646784940006731169367009762425259165416289119) (67394860410508850327003010595318653418854042168453) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (67394860410508850327003010595318653418854042168453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (67394860410508850327003010595318653418854042168453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9629646784940006731169367009762425259165416289119 : Int) * 67394860410508850327003010595318653418854042168453 = (9629646784940006731169367009762425259165416289119 : Int) * 67394860410508850327003010595318653418854042168453 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G009082P01LogY ^ 2) * q11EdgeS000G009082P01LogH4)) = q11EdgeS000G009082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082P01LogY ^ 2) 3 2 q11EdgeS000G009082P01LogH4 q11EdgeS000G009082P01LogH3 q11EdgeS000G009082P01LogH4_exact hBridge32
theorem q11EdgeS000G009082P01LogH2_exact : hsum (q11EdgeS000G009082P01LogY ^ 2) 2 4 = q11EdgeS000G009082P01LogH2 := by
  have hBridge1 : q11EdgeS000G009082P01LogY = N3.frac (8680158131) (558435972019) := rfl
  have hInt2 : (558435972019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (558435972019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (311850734844805350936361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8680158131 : Int) * (8680158131 : Int) * (311850734844805350936361 : Int) = (75345145179165413161 : Int) * 558435972019 * 558435972019 := rfl
  have hBridge6 : (q11EdgeS000G009082P01LogY * q11EdgeS000G009082P01LogY) = N3.frac (75345145179165413161) (311850734844805350936361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P01LogY ^ 2) = (q11EdgeS000G009082P01LogY * q11EdgeS000G009082P01LogY) := pow_two q11EdgeS000G009082P01LogY
  have hBridge8 : (q11EdgeS000G009082P01LogY ^ 2) = N3.frac (75345145179165413161) (311850734844805350936361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P01LogH2 = N3.frac (21020764479455441929720416759783253685854363900742378957911973227763295328) (105085683718901324941895103709028847253179959280929375107341427012224097665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082P01LogH3 = N3.frac (9629646784940006731169367009762425259165416289119) (67394860410508850327003010595318653418854042168453) := rfl
  have hInt19 : (311850734844805350936361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (67394860410508850327003010595318653418854042168453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21017136743780264988379020741805769450635991856185875021468285402444819533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75345145179165413161 : Int) * (9629646784940006731169367009762425259165416289119 : Int) * (21017136743780264988379020741805769450635991856185875021468285402444819533 : Int) = (725547135035388268279203595496847043674408911300787288737565063695159 : Int) * 311850734844805350936361 * 67394860410508850327003010595318653418854042168453 := rfl
  have hBridge23 : ((q11EdgeS000G009082P01LogY ^ 2) * q11EdgeS000G009082P01LogH3) = N3.frac (725547135035388268279203595496847043674408911300787288737565063695159) (21017136743780264988379020741805769450635991856185875021468285402444819533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21017136743780264988379020741805769450635991856185875021468285402444819533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (105085683718901324941895103709028847253179959280929375107341427012224097665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21017136743780264988379020741805769450635991856185875021468285402444819533 + (725547135035388268279203595496847043674408911300787288737565063695159 : Int) * 5) * (105085683718901324941895103709028847253179959280929375107341427012224097665 : Int) = (21020764479455441929720416759783253685854363900742378957911973227763295328 : Int) * 5 * 21017136743780264988379020741805769450635991856185875021468285402444819533 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G009082P01LogY ^ 2) * q11EdgeS000G009082P01LogH3)) = N3.frac (21020764479455441929720416759783253685854363900742378957911973227763295328) (105085683718901324941895103709028847253179959280929375107341427012224097665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (105085683718901324941895103709028847253179959280929375107341427012224097665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (105085683718901324941895103709028847253179959280929375107341427012224097665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21020764479455441929720416759783253685854363900742378957911973227763295328 : Int) * 105085683718901324941895103709028847253179959280929375107341427012224097665 = (21020764479455441929720416759783253685854363900742378957911973227763295328 : Int) * 105085683718901324941895103709028847253179959280929375107341427012224097665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G009082P01LogY ^ 2) * q11EdgeS000G009082P01LogH3)) = q11EdgeS000G009082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082P01LogY ^ 2) 2 3 q11EdgeS000G009082P01LogH3 q11EdgeS000G009082P01LogH2 q11EdgeS000G009082P01LogH3_exact hBridge32
theorem q11EdgeS000G009082P01LogH1_exact : hsum (q11EdgeS000G009082P01LogY ^ 2) 1 5 = q11EdgeS000G009082P01LogH1 := by
  have hBridge1 : q11EdgeS000G009082P01LogY = N3.frac (8680158131) (558435972019) := rfl
  have hInt2 : (558435972019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (558435972019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (311850734844805350936361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8680158131 : Int) * (8680158131 : Int) * (311850734844805350936361 : Int) = (75345145179165413161 : Int) * 558435972019 * 558435972019 := rfl
  have hBridge6 : (q11EdgeS000G009082P01LogY * q11EdgeS000G009082P01LogY) = N3.frac (75345145179165413161) (311850734844805350936361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P01LogY ^ 2) = (q11EdgeS000G009082P01LogY * q11EdgeS000G009082P01LogY) := pow_two q11EdgeS000G009082P01LogY
  have hBridge8 : (q11EdgeS000G009082P01LogY ^ 2) = N3.frac (75345145179165413161) (311850734844805350936361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P01LogH1 = N3.frac (10925266375687540203491611161420639407407619091618129968537074084260259691746952015759244002244163) (32771047689408175769236366768382354719188308803757132385531881717458684250764695154907676063697065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082P01LogH2 = N3.frac (21020764479455441929720416759783253685854363900742378957911973227763295328) (105085683718901324941895103709028847253179959280929375107341427012224097665) := rfl
  have hInt19 : (311850734844805350936361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (105085683718901324941895103709028847253179959280929375107341427012224097665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32771047689408175769236366768382354719188308803757132385531881717458684250764695154907676063697065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75345145179165413161 : Int) * (21020764479455441929720416759783253685854363900742378957911973227763295328 : Int) * (32771047689408175769236366768382354719188308803757132385531881717458684250764695154907676063697065 : Int) = (1583812551481613746155571959854501011516157032419173359780178440698274825386964123351981011808 : Int) * 311850734844805350936361 * 105085683718901324941895103709028847253179959280929375107341427012224097665 := rfl
  have hBridge23 : ((q11EdgeS000G009082P01LogY ^ 2) * q11EdgeS000G009082P01LogH2) = N3.frac (1583812551481613746155571959854501011516157032419173359780178440698274825386964123351981011808) (32771047689408175769236366768382354719188308803757132385531881717458684250764695154907676063697065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32771047689408175769236366768382354719188308803757132385531881717458684250764695154907676063697065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32771047689408175769236366768382354719188308803757132385531881717458684250764695154907676063697065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 32771047689408175769236366768382354719188308803757132385531881717458684250764695154907676063697065 + (1583812551481613746155571959854501011516157032419173359780178440698274825386964123351981011808 : Int) * 3) * (32771047689408175769236366768382354719188308803757132385531881717458684250764695154907676063697065 : Int) = (10925266375687540203491611161420639407407619091618129968537074084260259691746952015759244002244163 : Int) * 3 * 32771047689408175769236366768382354719188308803757132385531881717458684250764695154907676063697065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G009082P01LogY ^ 2) * q11EdgeS000G009082P01LogH2)) = N3.frac (10925266375687540203491611161420639407407619091618129968537074084260259691746952015759244002244163) (32771047689408175769236366768382354719188308803757132385531881717458684250764695154907676063697065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32771047689408175769236366768382354719188308803757132385531881717458684250764695154907676063697065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32771047689408175769236366768382354719188308803757132385531881717458684250764695154907676063697065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10925266375687540203491611161420639407407619091618129968537074084260259691746952015759244002244163 : Int) * 32771047689408175769236366768382354719188308803757132385531881717458684250764695154907676063697065 = (10925266375687540203491611161420639407407619091618129968537074084260259691746952015759244002244163 : Int) * 32771047689408175769236366768382354719188308803757132385531881717458684250764695154907676063697065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G009082P01LogY ^ 2) * q11EdgeS000G009082P01LogH2)) = q11EdgeS000G009082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082P01LogY ^ 2) 1 4 q11EdgeS000G009082P01LogH2 q11EdgeS000G009082P01LogH1 q11EdgeS000G009082P01LogH2_exact hBridge32
theorem q11EdgeS000G009082P01LogH0_exact : hsum (q11EdgeS000G009082P01LogY ^ 2) 0 6 = q11EdgeS000G009082P01LogH0 := by
  have hBridge1 : q11EdgeS000G009082P01LogY = N3.frac (8680158131) (558435972019) := rfl
  have hInt2 : (558435972019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (558435972019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (311850734844805350936361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8680158131 : Int) * (8680158131 : Int) * (311850734844805350936361 : Int) = (75345145179165413161 : Int) * 558435972019 * 558435972019 := rfl
  have hBridge6 : (q11EdgeS000G009082P01LogY * q11EdgeS000G009082P01LogY) = N3.frac (75345145179165413161) (311850734844805350936361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P01LogY ^ 2) = (q11EdgeS000G009082P01LogY * q11EdgeS000G009082P01LogY) := pow_two q11EdgeS000G009082P01LogY
  have hBridge8 : (q11EdgeS000G009082P01LogY ^ 2) = N3.frac (75345145179165413161) (311850734844805350936361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G009082P01LogH0 = N3.frac (10220498469357297315095491249441661472787473049705328394808895198793705278693778285749950004097730102039843479652293109708) (10219675303576100083040071805306422243776795720647624674243297853741099806400513401192289584413524688518437757977197480465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G009082P01LogH1 = N3.frac (10925266375687540203491611161420639407407619091618129968537074084260259691746952015759244002244163) (32771047689408175769236366768382354719188308803757132385531881717458684250764695154907676063697065) := rfl
  have hInt19 : (311850734844805350936361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32771047689408175769236366768382354719188308803757132385531881717458684250764695154907676063697065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10219675303576100083040071805306422243776795720647624674243297853741099806400513401192289584413524688518437757977197480465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75345145179165413161 : Int) * (10925266375687540203491611161420639407407619091618129968537074084260259691746952015759244002244163 : Int) * (10219675303576100083040071805306422243776795720647624674243297853741099806400513401192289584413524688518437757977197480465 : Int) = (823165781197232055419444135239229010677329057703720565597345052605472293264884557660419684205413521405721675095629243 : Int) * 311850734844805350936361 * 32771047689408175769236366768382354719188308803757132385531881717458684250764695154907676063697065 := rfl
  have hBridge23 : ((q11EdgeS000G009082P01LogY ^ 2) * q11EdgeS000G009082P01LogH1) = N3.frac (823165781197232055419444135239229010677329057703720565597345052605472293264884557660419684205413521405721675095629243) (10219675303576100083040071805306422243776795720647624674243297853741099806400513401192289584413524688518437757977197480465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10219675303576100083040071805306422243776795720647624674243297853741099806400513401192289584413524688518437757977197480465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10219675303576100083040071805306422243776795720647624674243297853741099806400513401192289584413524688518437757977197480465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10219675303576100083040071805306422243776795720647624674243297853741099806400513401192289584413524688518437757977197480465 + (823165781197232055419444135239229010677329057703720565597345052605472293264884557660419684205413521405721675095629243 : Int) * 1) * (10219675303576100083040071805306422243776795720647624674243297853741099806400513401192289584413524688518437757977197480465 : Int) = (10220498469357297315095491249441661472787473049705328394808895198793705278693778285749950004097730102039843479652293109708 : Int) * 1 * 10219675303576100083040071805306422243776795720647624674243297853741099806400513401192289584413524688518437757977197480465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G009082P01LogY ^ 2) * q11EdgeS000G009082P01LogH1)) = N3.frac (10220498469357297315095491249441661472787473049705328394808895198793705278693778285749950004097730102039843479652293109708) (10219675303576100083040071805306422243776795720647624674243297853741099806400513401192289584413524688518437757977197480465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10219675303576100083040071805306422243776795720647624674243297853741099806400513401192289584413524688518437757977197480465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10219675303576100083040071805306422243776795720647624674243297853741099806400513401192289584413524688518437757977197480465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10220498469357297315095491249441661472787473049705328394808895198793705278693778285749950004097730102039843479652293109708 : Int) * 10219675303576100083040071805306422243776795720647624674243297853741099806400513401192289584413524688518437757977197480465 = (10220498469357297315095491249441661472787473049705328394808895198793705278693778285749950004097730102039843479652293109708 : Int) * 10219675303576100083040071805306422243776795720647624674243297853741099806400513401192289584413524688518437757977197480465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G009082P01LogY ^ 2) * q11EdgeS000G009082P01LogH1)) = q11EdgeS000G009082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G009082P01LogY ^ 2) 0 5 q11EdgeS000G009082P01LogH1 q11EdgeS000G009082P01LogH0 q11EdgeS000G009082P01LogH1_exact hBridge32
theorem q11EdgeS000G009082P01LogP0_exact : (q11EdgeS000G009082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G009082P01LogP0 := by
  have hBridge1 : q11EdgeS000G009082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G009082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G009082P01LogP1_exact : (q11EdgeS000G009082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G009082P01LogP1 := by
  have hBridge1 : q11EdgeS000G009082P01LogP1 = N3.frac (75345145179165413161) (311850734844805350936361) := rfl
  have hBridge2 : q11EdgeS000G009082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G009082P01LogY = N3.frac (8680158131) (558435972019) := rfl
  have hInt4 : (558435972019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (558435972019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (311850734844805350936361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8680158131 : Int) * (8680158131 : Int) * (311850734844805350936361 : Int) = (75345145179165413161 : Int) * 558435972019 * 558435972019 := rfl
  have hBridge8 : (q11EdgeS000G009082P01LogY * q11EdgeS000G009082P01LogY) = N3.frac (75345145179165413161) (311850734844805350936361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P01LogY ^ 2) = (q11EdgeS000G009082P01LogY * q11EdgeS000G009082P01LogY) := pow_two q11EdgeS000G009082P01LogY
  have hBridge10 : (q11EdgeS000G009082P01LogY ^ 2) = N3.frac (75345145179165413161) (311850734844805350936361) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (311850734844805350936361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (311850734844805350936361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (75345145179165413161 : Int) * (311850734844805350936361 : Int) = (75345145179165413161 : Int) * 1 * 311850734844805350936361 := rfl
  have hBridge15 : (q11EdgeS000G009082P01LogP0 * (q11EdgeS000G009082P01LogY ^ 2)) = N3.frac (75345145179165413161) (311850734844805350936361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (311850734844805350936361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (311850734844805350936361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (75345145179165413161 : Int) * 311850734844805350936361 = (75345145179165413161 : Int) * 311850734844805350936361 := rfl
  have hBridge19 : (q11EdgeS000G009082P01LogP0 * (q11EdgeS000G009082P01LogY ^ 2)) = q11EdgeS000G009082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P01LogY ^ 2) 0 q11EdgeS000G009082P01LogP0 q11EdgeS000G009082P01LogP1 q11EdgeS000G009082P01LogP0_exact hBridge19
theorem q11EdgeS000G009082P01LogP2_exact : (q11EdgeS000G009082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G009082P01LogP2 := by
  have hBridge1 : q11EdgeS000G009082P01LogP2 = N3.frac (5676890902069513099301151963151832011921) (97250880823245094266959611248656065539471922321) := rfl
  have hBridge2 : q11EdgeS000G009082P01LogP1 = N3.frac (75345145179165413161) (311850734844805350936361) := rfl
  have hBridge3 : q11EdgeS000G009082P01LogY = N3.frac (8680158131) (558435972019) := rfl
  have hInt4 : (558435972019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (558435972019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (311850734844805350936361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8680158131 : Int) * (8680158131 : Int) * (311850734844805350936361 : Int) = (75345145179165413161 : Int) * 558435972019 * 558435972019 := rfl
  have hBridge8 : (q11EdgeS000G009082P01LogY * q11EdgeS000G009082P01LogY) = N3.frac (75345145179165413161) (311850734844805350936361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P01LogY ^ 2) = (q11EdgeS000G009082P01LogY * q11EdgeS000G009082P01LogY) := pow_two q11EdgeS000G009082P01LogY
  have hBridge10 : (q11EdgeS000G009082P01LogY ^ 2) = N3.frac (75345145179165413161) (311850734844805350936361) := hBridge9.trans hBridge8
  have hInt11 : (311850734844805350936361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (311850734844805350936361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (97250880823245094266959611248656065539471922321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75345145179165413161 : Int) * (75345145179165413161 : Int) * (97250880823245094266959611248656065539471922321 : Int) = (5676890902069513099301151963151832011921 : Int) * 311850734844805350936361 * 311850734844805350936361 := rfl
  have hBridge15 : (q11EdgeS000G009082P01LogP1 * (q11EdgeS000G009082P01LogY ^ 2)) = N3.frac (5676890902069513099301151963151832011921) (97250880823245094266959611248656065539471922321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (97250880823245094266959611248656065539471922321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (97250880823245094266959611248656065539471922321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5676890902069513099301151963151832011921 : Int) * 97250880823245094266959611248656065539471922321 = (5676890902069513099301151963151832011921 : Int) * 97250880823245094266959611248656065539471922321 := rfl
  have hBridge19 : (q11EdgeS000G009082P01LogP1 * (q11EdgeS000G009082P01LogY ^ 2)) = q11EdgeS000G009082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P01LogY ^ 2) 1 q11EdgeS000G009082P01LogP1 q11EdgeS000G009082P01LogP2 q11EdgeS000G009082P01LogP1_exact hBridge19
theorem q11EdgeS000G009082P01LogP3_exact : (q11EdgeS000G009082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G009082P01LogP3 := by
  have hBridge1 : q11EdgeS000G009082P01LogP3 = N3.frac (427726169182710768485450997709101951795173703734891842292281) (30327758649033571411802338732764458081725817974294191950170686006413881) := rfl
  have hBridge2 : q11EdgeS000G009082P01LogP2 = N3.frac (5676890902069513099301151963151832011921) (97250880823245094266959611248656065539471922321) := rfl
  have hBridge3 : q11EdgeS000G009082P01LogY = N3.frac (8680158131) (558435972019) := rfl
  have hInt4 : (558435972019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (558435972019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (311850734844805350936361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8680158131 : Int) * (8680158131 : Int) * (311850734844805350936361 : Int) = (75345145179165413161 : Int) * 558435972019 * 558435972019 := rfl
  have hBridge8 : (q11EdgeS000G009082P01LogY * q11EdgeS000G009082P01LogY) = N3.frac (75345145179165413161) (311850734844805350936361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P01LogY ^ 2) = (q11EdgeS000G009082P01LogY * q11EdgeS000G009082P01LogY) := pow_two q11EdgeS000G009082P01LogY
  have hBridge10 : (q11EdgeS000G009082P01LogY ^ 2) = N3.frac (75345145179165413161) (311850734844805350936361) := hBridge9.trans hBridge8
  have hInt11 : (97250880823245094266959611248656065539471922321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (311850734844805350936361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (30327758649033571411802338732764458081725817974294191950170686006413881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5676890902069513099301151963151832011921 : Int) * (75345145179165413161 : Int) * (30327758649033571411802338732764458081725817974294191950170686006413881 : Int) = (427726169182710768485450997709101951795173703734891842292281 : Int) * 97250880823245094266959611248656065539471922321 * 311850734844805350936361 := rfl
  have hBridge15 : (q11EdgeS000G009082P01LogP2 * (q11EdgeS000G009082P01LogY ^ 2)) = N3.frac (427726169182710768485450997709101951795173703734891842292281) (30327758649033571411802338732764458081725817974294191950170686006413881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (30327758649033571411802338732764458081725817974294191950170686006413881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (30327758649033571411802338732764458081725817974294191950170686006413881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (427726169182710768485450997709101951795173703734891842292281 : Int) * 30327758649033571411802338732764458081725817974294191950170686006413881 = (427726169182710768485450997709101951795173703734891842292281 : Int) * 30327758649033571411802338732764458081725817974294191950170686006413881 := rfl
  have hBridge19 : (q11EdgeS000G009082P01LogP2 * (q11EdgeS000G009082P01LogY ^ 2)) = q11EdgeS000G009082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P01LogY ^ 2) 2 q11EdgeS000G009082P01LogP2 q11EdgeS000G009082P01LogP3 q11EdgeS000G009082P01LogP2_exact hBridge19
theorem q11EdgeS000G009082P01LogP4_exact : (q11EdgeS000G009082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G009082P01LogP4 := by
  have hBridge1 : q11EdgeS000G009082P01LogP4 = N3.frac (32227090313999610165989896346446600599761288691746269692253550061689978686110241) (9457733820897020424022039471394618966576712497476805883270384334042910317681008702715058027041) := rfl
  have hBridge2 : q11EdgeS000G009082P01LogP3 = N3.frac (427726169182710768485450997709101951795173703734891842292281) (30327758649033571411802338732764458081725817974294191950170686006413881) := rfl
  have hBridge3 : q11EdgeS000G009082P01LogY = N3.frac (8680158131) (558435972019) := rfl
  have hInt4 : (558435972019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (558435972019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (311850734844805350936361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8680158131 : Int) * (8680158131 : Int) * (311850734844805350936361 : Int) = (75345145179165413161 : Int) * 558435972019 * 558435972019 := rfl
  have hBridge8 : (q11EdgeS000G009082P01LogY * q11EdgeS000G009082P01LogY) = N3.frac (75345145179165413161) (311850734844805350936361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P01LogY ^ 2) = (q11EdgeS000G009082P01LogY * q11EdgeS000G009082P01LogY) := pow_two q11EdgeS000G009082P01LogY
  have hBridge10 : (q11EdgeS000G009082P01LogY ^ 2) = N3.frac (75345145179165413161) (311850734844805350936361) := hBridge9.trans hBridge8
  have hInt11 : (30327758649033571411802338732764458081725817974294191950170686006413881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (311850734844805350936361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9457733820897020424022039471394618966576712497476805883270384334042910317681008702715058027041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (427726169182710768485450997709101951795173703734891842292281 : Int) * (75345145179165413161 : Int) * (9457733820897020424022039471394618966576712497476805883270384334042910317681008702715058027041 : Int) = (32227090313999610165989896346446600599761288691746269692253550061689978686110241 : Int) * 30327758649033571411802338732764458081725817974294191950170686006413881 * 311850734844805350936361 := rfl
  have hBridge15 : (q11EdgeS000G009082P01LogP3 * (q11EdgeS000G009082P01LogY ^ 2)) = N3.frac (32227090313999610165989896346446600599761288691746269692253550061689978686110241) (9457733820897020424022039471394618966576712497476805883270384334042910317681008702715058027041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9457733820897020424022039471394618966576712497476805883270384334042910317681008702715058027041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9457733820897020424022039471394618966576712497476805883270384334042910317681008702715058027041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32227090313999610165989896346446600599761288691746269692253550061689978686110241 : Int) * 9457733820897020424022039471394618966576712497476805883270384334042910317681008702715058027041 = (32227090313999610165989896346446600599761288691746269692253550061689978686110241 : Int) * 9457733820897020424022039471394618966576712497476805883270384334042910317681008702715058027041 := rfl
  have hBridge19 : (q11EdgeS000G009082P01LogP3 * (q11EdgeS000G009082P01LogY ^ 2)) = q11EdgeS000G009082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P01LogY ^ 2) 3 q11EdgeS000G009082P01LogP3 q11EdgeS000G009082P01LogP4 q11EdgeS000G009082P01LogP3_exact hBridge19
theorem q11EdgeS000G009082P01LogP5_exact : (q11EdgeS000G009082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G009082P01LogP5 := by
  have hBridge1 : q11EdgeS000G009082P01LogP5 = N3.frac (2428154798410376108984584186540504926408770852546664679602466686155930007123567663320170260758281801) (2949401242013304497269861992873426332980316225295129776116391876981558385685573853157947932009675234781655918608137801) := rfl
  have hBridge2 : q11EdgeS000G009082P01LogP4 = N3.frac (32227090313999610165989896346446600599761288691746269692253550061689978686110241) (9457733820897020424022039471394618966576712497476805883270384334042910317681008702715058027041) := rfl
  have hBridge3 : q11EdgeS000G009082P01LogY = N3.frac (8680158131) (558435972019) := rfl
  have hInt4 : (558435972019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (558435972019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (311850734844805350936361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8680158131 : Int) * (8680158131 : Int) * (311850734844805350936361 : Int) = (75345145179165413161 : Int) * 558435972019 * 558435972019 := rfl
  have hBridge8 : (q11EdgeS000G009082P01LogY * q11EdgeS000G009082P01LogY) = N3.frac (75345145179165413161) (311850734844805350936361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P01LogY ^ 2) = (q11EdgeS000G009082P01LogY * q11EdgeS000G009082P01LogY) := pow_two q11EdgeS000G009082P01LogY
  have hBridge10 : (q11EdgeS000G009082P01LogY ^ 2) = N3.frac (75345145179165413161) (311850734844805350936361) := hBridge9.trans hBridge8
  have hInt11 : (9457733820897020424022039471394618966576712497476805883270384334042910317681008702715058027041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (311850734844805350936361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2949401242013304497269861992873426332980316225295129776116391876981558385685573853157947932009675234781655918608137801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32227090313999610165989896346446600599761288691746269692253550061689978686110241 : Int) * (75345145179165413161 : Int) * (2949401242013304497269861992873426332980316225295129776116391876981558385685573853157947932009675234781655918608137801 : Int) = (2428154798410376108984584186540504926408770852546664679602466686155930007123567663320170260758281801 : Int) * 9457733820897020424022039471394618966576712497476805883270384334042910317681008702715058027041 * 311850734844805350936361 := rfl
  have hBridge15 : (q11EdgeS000G009082P01LogP4 * (q11EdgeS000G009082P01LogY ^ 2)) = N3.frac (2428154798410376108984584186540504926408770852546664679602466686155930007123567663320170260758281801) (2949401242013304497269861992873426332980316225295129776116391876981558385685573853157947932009675234781655918608137801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2949401242013304497269861992873426332980316225295129776116391876981558385685573853157947932009675234781655918608137801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2949401242013304497269861992873426332980316225295129776116391876981558385685573853157947932009675234781655918608137801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2428154798410376108984584186540504926408770852546664679602466686155930007123567663320170260758281801 : Int) * 2949401242013304497269861992873426332980316225295129776116391876981558385685573853157947932009675234781655918608137801 = (2428154798410376108984584186540504926408770852546664679602466686155930007123567663320170260758281801 : Int) * 2949401242013304497269861992873426332980316225295129776116391876981558385685573853157947932009675234781655918608137801 := rfl
  have hBridge19 : (q11EdgeS000G009082P01LogP4 * (q11EdgeS000G009082P01LogY ^ 2)) = q11EdgeS000G009082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P01LogY ^ 2) 4 q11EdgeS000G009082P01LogP4 q11EdgeS000G009082P01LogP5 q11EdgeS000G009082P01LogP4_exact hBridge19
theorem q11EdgeS000G009082P01LogP6_exact : (q11EdgeS000G009082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G009082P01LogP6 := by
  have hBridge1 : q11EdgeS000G009082P01LogP6 = N3.frac (182949675803716915112038999895227982014799829558485399321723781179589672056441957106661083300618202040828809028632182961) (919772944674030596550296165401740388744077706852002533704065321109339779704584489205379481077877743768320901623952546029701419425869869482161) := rfl
  have hBridge2 : q11EdgeS000G009082P01LogP5 = N3.frac (2428154798410376108984584186540504926408770852546664679602466686155930007123567663320170260758281801) (2949401242013304497269861992873426332980316225295129776116391876981558385685573853157947932009675234781655918608137801) := rfl
  have hBridge3 : q11EdgeS000G009082P01LogY = N3.frac (8680158131) (558435972019) := rfl
  have hInt4 : (558435972019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (558435972019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (311850734844805350936361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8680158131 : Int) * (8680158131 : Int) * (311850734844805350936361 : Int) = (75345145179165413161 : Int) * 558435972019 * 558435972019 := rfl
  have hBridge8 : (q11EdgeS000G009082P01LogY * q11EdgeS000G009082P01LogY) = N3.frac (75345145179165413161) (311850734844805350936361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P01LogY ^ 2) = (q11EdgeS000G009082P01LogY * q11EdgeS000G009082P01LogY) := pow_two q11EdgeS000G009082P01LogY
  have hBridge10 : (q11EdgeS000G009082P01LogY ^ 2) = N3.frac (75345145179165413161) (311850734844805350936361) := hBridge9.trans hBridge8
  have hInt11 : (2949401242013304497269861992873426332980316225295129776116391876981558385685573853157947932009675234781655918608137801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (311850734844805350936361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (919772944674030596550296165401740388744077706852002533704065321109339779704584489205379481077877743768320901623952546029701419425869869482161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2428154798410376108984584186540504926408770852546664679602466686155930007123567663320170260758281801 : Int) * (75345145179165413161 : Int) * (919772944674030596550296165401740388744077706852002533704065321109339779704584489205379481077877743768320901623952546029701419425869869482161 : Int) = (182949675803716915112038999895227982014799829558485399321723781179589672056441957106661083300618202040828809028632182961 : Int) * 2949401242013304497269861992873426332980316225295129776116391876981558385685573853157947932009675234781655918608137801 * 311850734844805350936361 := rfl
  have hBridge15 : (q11EdgeS000G009082P01LogP5 * (q11EdgeS000G009082P01LogY ^ 2)) = N3.frac (182949675803716915112038999895227982014799829558485399321723781179589672056441957106661083300618202040828809028632182961) (919772944674030596550296165401740388744077706852002533704065321109339779704584489205379481077877743768320901623952546029701419425869869482161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (919772944674030596550296165401740388744077706852002533704065321109339779704584489205379481077877743768320901623952546029701419425869869482161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (919772944674030596550296165401740388744077706852002533704065321109339779704584489205379481077877743768320901623952546029701419425869869482161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (182949675803716915112038999895227982014799829558485399321723781179589672056441957106661083300618202040828809028632182961 : Int) * 919772944674030596550296165401740388744077706852002533704065321109339779704584489205379481077877743768320901623952546029701419425869869482161 = (182949675803716915112038999895227982014799829558485399321723781179589672056441957106661083300618202040828809028632182961 : Int) * 919772944674030596550296165401740388744077706852002533704065321109339779704584489205379481077877743768320901623952546029701419425869869482161 := rfl
  have hBridge19 : (q11EdgeS000G009082P01LogP5 * (q11EdgeS000G009082P01LogY ^ 2)) = q11EdgeS000G009082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P01LogY ^ 2) 5 q11EdgeS000G009082P01LogP5 q11EdgeS000G009082P01LogP6 q11EdgeS000G009082P01LogP5_exact hBridge19
def q11EdgeS000G009082P01LogPositive : QI := ⟨((1558430468369 : Rat) / 1099511627776), ((1558430468371 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G009082P01LogPositive_exact : logPos q11EdgeS000G009082P01LogArgument q11EdgeS000G009082P01LogK = q11EdgeS000G009082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G009082P01LogArgument q11EdgeS000G009082P01LogK q11EdgeS000G009082P01LogDown q11EdgeS000G009082P01LogUp q11EdgeS000G009082P01LogY q11EdgeS000G009082P01LogH0 q11EdgeS000G009082P01LogP6 q11EdgeS000G009082P01LogPositive
    q11EdgeS000G009082P01LogDown_exact q11EdgeS000G009082P01LogUp_exact q11EdgeS000G009082P01LogY_exact q11EdgeS000G009082P01LogH0_exact q11EdgeS000G009082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P01LogDown = N3.frac (283558065075) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G009082P01LogUp = N3.frac (1134232260301) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G009082P01LogY = N3.frac (8680158131) (558435972019) := rfl
  have hBridge7 : q11EdgeS000G009082P01LogH0 = N3.frac (10220498469357297315095491249441661472787473049705328394808895198793705278693778285749950004097730102039843479652293109708) (10219675303576100083040071805306422243776795720647624674243297853741099806400513401192289584413524688518437757977197480465) := rfl
  have hBridge8 : q11EdgeS000G009082P01LogP6 = N3.frac (182949675803716915112038999895227982014799829558485399321723781179589672056441957106661083300618202040828809028632182961) (919772944674030596550296165401740388744077706852002533704065321109339779704584489205379481077877743768320901623952546029701419425869869482161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (283558065075 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 283558065074 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G009082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (558435972019 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 558435972018 rfl
  have hInt15 : (0 : Int) * 558435972019 ≤ (8680158131 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8680158131 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G009082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (558435972019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10219675303576100083040071805306422243776795720647624674243297853741099806400513401192289584413524688518437757977197480465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5707034311871088356609709115123848027846737891937055873144544270250047565957363418815451947600096211482647998379347346240990039108835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8680158131 : Int) * (10220498469357297315095491249441661472787473049705328394808895198793705278693778285749950004097730102039843479652293109708 : Int) * (5707034311871088356609709115123848027846737891937055873144544270250047565957363418815451947600096211482647998379347346240990039108835 : Int) = (88715542891664798633810597410280387043165619427343073420225609850936042266471420646163669960912395263864607065871185089027171235748 : Int) * 558435972019 * 10219675303576100083040071805306422243776795720647624674243297853741099806400513401192289584413524688518437757977197480465 := rfl
  have hBridge21 : (q11EdgeS000G009082P01LogY * q11EdgeS000G009082P01LogH0) = N3.frac (88715542891664798633810597410280387043165619427343073420225609850936042266471420646163669960912395263864607065871185089027171235748) (5707034311871088356609709115123848027846737891937055873144544270250047565957363418815451947600096211482647998379347346240990039108835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5707034311871088356609709115123848027846737891937055873144544270250047565957363418815451947600096211482647998379347346240990039108835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5707034311871088356609709115123848027846737891937055873144544270250047565957363418815451947600096211482647998379347346240990039108835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (88715542891664798633810597410280387043165619427343073420225609850936042266471420646163669960912395263864607065871185089027171235748 : Int) * (5707034311871088356609709115123848027846737891937055873144544270250047565957363418815451947600096211482647998379347346240990039108835 : Int) = (177431085783329597267621194820560774086331238854686146840451219701872084532942841292327339921824790527729214131742370178054342471496 : Int) * 1 * 5707034311871088356609709115123848027846737891937055873144544270250047565957363418815451947600096211482647998379347346240990039108835 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G009082P01LogY * q11EdgeS000G009082P01LogH0)) = N3.frac (177431085783329597267621194820560774086331238854686146840451219701872084532942841292327339921824790527729214131742370178054342471496) (5707034311871088356609709115123848027846737891937055873144544270250047565957363418815451947600096211482647998379347346240990039108835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (558435972019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (919772944674030596550296165401740388744077706852002533704065321109339779704584489205379481077877743768320901623952546029701419425869869482161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (513634298395820185291111067348449291622589960855566571485680526085563519258672967899916703439482475678908902637886415654826151401429649478875242215653059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8680158131 : Int) * (182949675803716915112038999895227982014799829558485399321723781179589672056441957106661083300618202040828809028632182961 : Int) * (513634298395820185291111067348449291622589960855566571485680526085563519258672967899916703439482475678908902637886415654826151401429649478875242215653059 : Int) = (1588032115991447340732002100929671316184486502879501178967242564142080063144348144908937436473129403771300980668927854737203805891 : Int) * 558435972019 * 919772944674030596550296165401740388744077706852002533704065321109339779704584489205379481077877743768320901623952546029701419425869869482161 := rfl
  have hBridge31 : (q11EdgeS000G009082P01LogY * q11EdgeS000G009082P01LogP6) = N3.frac (1588032115991447340732002100929671316184486502879501178967242564142080063144348144908937436473129403771300980668927854737203805891) (513634298395820185291111067348449291622589960855566571485680526085563519258672967899916703439482475678908902637886415654826151401429649478875242215653059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (558435972019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (558435972019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (311850734844805350936361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (8680158131 : Int) * (8680158131 : Int) * (311850734844805350936361 : Int) = (75345145179165413161 : Int) * 558435972019 * 558435972019 := rfl
  have hBridge36 : (q11EdgeS000G009082P01LogY * q11EdgeS000G009082P01LogY) = N3.frac (75345145179165413161) (311850734844805350936361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G009082P01LogY ^ 2) = (q11EdgeS000G009082P01LogY * q11EdgeS000G009082P01LogY) := pow_two q11EdgeS000G009082P01LogY
  have hBridge38 : (q11EdgeS000G009082P01LogY ^ 2) = N3.frac (75345145179165413161) (311850734844805350936361) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (311850734844805350936361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (311850734844805350936361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 311850734844805350936361 - (75345145179165413161 : Int) * 1) * (311850734844805350936361 : Int) = (311775389699626185523200 : Int) * 1 * 311850734844805350936361 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G009082P01LogY ^ 2)) = N3.frac (311775389699626185523200) (311850734844805350936361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (513634298395820185291111067348449291622589960855566571485680526085563519258672967899916703439482475678908902637886415654826151401429649478875242215653059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (311850734844805350936361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (513510201042639693073521757936019409065172567363549738113896931834446984511611969451563745468147768729278073160669823691818977368200498903265806437580800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (311775389699626185523200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1588032115991447340732002100929671316184486502879501178967242564142080063144348144908937436473129403771300980668927854737203805891 : Int) * 311850734844805350936361 * (513510201042639693073521757936019409065172567363549738113896931834446984511611969451563745468147768729278073160669823691818977368200498903265806437580800 : Int) = (1588032115991447340732002100929671316184486502879501178967242564142080063144348144908937436473129403771300980668927854737203805891 : Int) * 513634298395820185291111067348449291622589960855566571485680526085563519258672967899916703439482475678908902637886415654826151401429649478875242215653059 * (311775389699626185523200 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G009082P01LogY * q11EdgeS000G009082P01LogP6) / ((1 : Rat) - (q11EdgeS000G009082P01LogY ^ 2))) = N3.frac (1588032115991447340732002100929671316184486502879501178967242564142080063144348144908937436473129403771300980668927854737203805891) (513510201042639693073521757936019409065172567363549738113896931834446984511611969451563745468147768729278073160669823691818977368200498903265806437580800) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (513510201042639693073521757936019409065172567363549738113896931834446984511611969451563745468147768729278073160669823691818977368200498903265806437580800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (256755100521319846536760878968009704532586283681774869056948465917223492255805984725781872734073884364639036580334911845909488684100249451632903218790400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1588032115991447340732002100929671316184486502879501178967242564142080063144348144908937436473129403771300980668927854737203805891 : Int) * (256755100521319846536760878968009704532586283681774869056948465917223492255805984725781872734073884364639036580334911845909488684100249451632903218790400 : Int) = (1588032115991447340732002100929671316184486502879501178967242564142080063144348144908937436473129403771300980668927854737203805891 : Int) * 1 * 513510201042639693073521757936019409065172567363549738113896931834446984511611969451563745468147768729278073160669823691818977368200498903265806437580800 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G009082P01LogY * q11EdgeS000G009082P01LogP6) / ((1 : Rat) - (q11EdgeS000G009082P01LogY ^ 2)))) = N3.frac (1588032115991447340732002100929671316184486502879501178967242564142080063144348144908937436473129403771300980668927854737203805891) (256755100521319846536760878968009704532586283681774869056948465917223492255805984725781872734073884364639036580334911845909488684100249451632903218790400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G009082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G009082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G009082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G009082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1134232260301 : Int) * 274877906944 - (283558065075 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS000G009082P01LogUp - q11EdgeS000G009082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1134232260300 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (283558065075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1134232260300 : Int) = (1 : Int) * 1099511627776 * (283558065075 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G009082P01LogUp - q11EdgeS000G009082P01LogDown) / q11EdgeS000G009082P01LogDown) = N3.frac (1) (1134232260300) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5707034311871088356609709115123848027846737891937055873144544270250047565957363418815451947600096211482647998379347346240990039108835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (256755100521319846536760878968009704532586283681774869056948465917223492255805984725781872734073884364639036580334911845909488684100249451632903218790400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2196682526682403131481176408948527472112127093721851657487225763958467655966340091542800466724854344008578424076198690237225625408413245308414838649651200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((177431085783329597267621194820560774086331238854686146840451219701872084532942841292327339921824790527729214131742370178054342471496 : Int) * 256755100521319846536760878968009704532586283681774869056948465917223492255805984725781872734073884364639036580334911845909488684100249451632903218790400 - (1588032115991447340732002100929671316184486502879501178967242564142080063144348144908937436473129403771300980668927854737203805891 : Int) * 5707034311871088356609709115123848027846737891937055873144544270250047565957363418815451947600096211482647998379347346240990039108835) * (2196682526682403131481176408948527472112127093721851657487225763958467655966340091542800466724854344008578424076198690237225625408413245308414838649651200 : Int) = (68294624586327640300179625769174797107044286255551145148232078915700198501074786019149254331693462331891620701964905090646522784754801932203606026508497 : Int) * 5707034311871088356609709115123848027846737891937055873144544270250047565957363418815451947600096211482647998379347346240990039108835 * 256755100521319846536760878968009704532586283681774869056948465917223492255805984725781872734073884364639036580334911845909488684100249451632903218790400 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G009082P01LogY * q11EdgeS000G009082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G009082P01LogY * q11EdgeS000G009082P01LogP6) / ((1 : Rat) - (q11EdgeS000G009082P01LogY ^ 2))))) = N3.frac (68294624586327640300179625769174797107044286255551145148232078915700198501074786019149254331693462331891620701964905090646522784754801932203606026508497) (2196682526682403131481176408948527472112127093721851657487225763958467655966340091542800466724854344008578424076198690237225625408413245308414838649651200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G009082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2196682526682403131481176408948527472112127093721851657487225763958467655966340091542800466724854344008578424076198690237225625408413245308414838649651200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (41898394139907896642325905016871022646181623339116128110641970900697091216399003821235665640351378326579636079334234051460754879158272653740212224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((68294624586327640300179625769174797107044286255551145148232078915700198501074786019149254331693462331891620701964905090646522784754801932203606026508497 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2196682526682403131481176408948527472112127093721851657487225763958467655966340091542800466724854344008578424076198690237225625408413245308414838649651200) * (41898394139907896642325905016871022646181623339116128110641970900697091216399003821235665640351378326579636079334234051460754879158272653740212224000000000000000000000 : Int) = (59386124124464736307278901816411706497971184728279975790093370371050511445216162900568680903428988184554383051619861052498132807083466727341959775262315986064494004941 : Int) * 2196682526682403131481176408948527472112127093721851657487225763958467655966340091542800466724854344008578424076198690237225625408413245308414838649651200 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G009082P01LogY * q11EdgeS000G009082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G009082P01LogY * q11EdgeS000G009082P01LogP6) / ((1 : Rat) - (q11EdgeS000G009082P01LogY ^ 2))))) + ((q11EdgeS000G009082P01LogK : Rat) * L2.lo)) = N3.frac (59386124124464736307278901816411706497971184728279975790093370371050511445216162900568680903428988184554383051619861052498132807083466727341959775262315986064494004941) (41898394139907896642325905016871022646181623339116128110641970900697091216399003821235665640351378326579636079334234051460754879158272653740212224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5707034311871088356609709115123848027846737891937055873144544270250047565957363418815451947600096211482647998379347346240990039108835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (256755100521319846536760878968009704532586283681774869056948465917223492255805984725781872734073884364639036580334911845909488684100249451632903218790400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (19770142740141628183330587680536747249009143843496664917385031875626208903697060823885204200523689096077205816685788212135030628675719207775733547846860800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((177431085783329597267621194820560774086331238854686146840451219701872084532942841292327339921824790527729214131742370178054342471496 : Int) * 256755100521319846536760878968009704532586283681774869056948465917223492255805984725781872734073884364639036580334911845909488684100249451632903218790400 + (1588032115991447340732002100929671316184486502879501178967242564142080063144348144908937436473129403771300980668927854737203805891 : Int) * 5707034311871088356609709115123848027846737891937055873144544270250047565957363418815451947600096211482647998379347346240990039108835) * (19770142740141628183330587680536747249009143843496664917385031875626208903697060823885204200523689096077205816685788212135030628675719207775733547846860800 : Int) = (614651621276948762701861188868435856853871304623503475716781121162745229691234029527221169314965390601340562682901007743999485413816232279461983624683687 : Int) * 5707034311871088356609709115123848027846737891937055873144544270250047565957363418815451947600096211482647998379347346240990039108835 * 256755100521319846536760878968009704532586283681774869056948465917223492255805984725781872734073884364639036580334911845909488684100249451632903218790400 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G009082P01LogY * q11EdgeS000G009082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G009082P01LogY * q11EdgeS000G009082P01LogP6) / ((1 : Rat) - (q11EdgeS000G009082P01LogY ^ 2))))) = N3.frac (614651621276948762701861188868435856853871304623503475716781121162745229691234029527221169314965390601340562682901007743999485413816232279461983624683687) (19770142740141628183330587680536747249009143843496664917385031875626208903697060823885204200523689096077205816685788212135030628675719207775733547846860800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (19770142740141628183330587680536747249009143843496664917385031875626208903697060823885204200523689096077205816685788212135030628675719207775733547846860800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1134232260300 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (6590047580047209394443529226845582416336381281165554972461677291875402967899020274628401400174563032025735272228596070711676876225239735925244515948953600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((614651621276948762701861188868435856853871304623503475716781121162745229691234029527221169314965390601340562682901007743999485413816232279461983624683687 : Int) * 1134232260300 + (1 : Int) * 19770142740141628183330587680536747249009143843496664917385031875626208903697060823885204200523689096077205816685788212135030628675719207775733547846860800) * (6590047580047209394443529226845582416336381281165554972461677291875402967899020274628401400174563032025735272228596070711676876225239735925244515948953600 : Int) = (204883873764793060332119344807301454171564218879070245753570865469817131039963494888506322527613439456601383155579499843441406629240537456741362200147341 : Int) * 19770142740141628183330587680536747249009143843496664917385031875626208903697060823885204200523689096077205816685788212135030628675719207775733547846860800 * 1134232260300 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G009082P01LogY * q11EdgeS000G009082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G009082P01LogY * q11EdgeS000G009082P01LogP6) / ((1 : Rat) - (q11EdgeS000G009082P01LogY ^ 2))))) + ((q11EdgeS000G009082P01LogUp - q11EdgeS000G009082P01LogDown) / q11EdgeS000G009082P01LogDown)) = N3.frac (204883873764793060332119344807301454171564218879070245753570865469817131039963494888506322527613439456601383155579499843441406629240537456741362200147341) (6590047580047209394443529226845582416336381281165554972461677291875402967899020274628401400174563032025735272228596070711676876225239735925244515948953600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G009082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (6590047580047209394443529226845582416336381281165554972461677291875402967899020274628401400174563032025735272228596070711676876225239735925244515948953600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125695182419723689926977715050613067938544870017348384331925912702091273649197011463706996921054134979738908238002702154382264637474817961220636672000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((204883873764793060332119344807301454171564218879070245753570865469817131039963494888506322527613439456601383155579499843441406629240537456741362200147341 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 6590047580047209394443529226845582416336381281165554972461677291875402967899020274628401400174563032025735272228596070711676876225239735925244515948953600) * (125695182419723689926977715050613067938544870017348384331925912702091273649197011463706996921054134979738908238002702154382264637474817961220636672000000000000000000000 : Int) = (178158372373505028537100845819792360583530681003804084000634942642483650376482200162102034330700384143853718533713074189819252486562467667864843747499295550964067819417 : Int) * 6590047580047209394443529226845582416336381281165554972461677291875402967899020274628401400174563032025735272228596070711676876225239735925244515948953600 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G009082P01LogY * q11EdgeS000G009082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G009082P01LogY * q11EdgeS000G009082P01LogP6) / ((1 : Rat) - (q11EdgeS000G009082P01LogY ^ 2))))) + ((q11EdgeS000G009082P01LogUp - q11EdgeS000G009082P01LogDown) / q11EdgeS000G009082P01LogDown)) + ((q11EdgeS000G009082P01LogK : Rat) * L2.hi)) = N3.frac (178158372373505028537100845819792360583530681003804084000634942642483650376482200162102034330700384143853718533713074189819252486562467667864843747499295550964067819417) (125695182419723689926977715050613067938544870017348384331925912702091273649197011463706996921054134979738908238002702154382264637474817961220636672000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (41898394139907896642325905016871022646181623339116128110641970900697091216399003821235665640351378326579636079334234051460754879158272653740212224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1558430468369 : Int) * 41898394139907896642325905016871022646181623339116128110641970900697091216399003821235665640351378326579636079334234051460754879158272653740212224000000000000000000000 ≤ (59386124124464736307278901816411706497971184728279975790093370371050511445216162900568680903428988184554383051619861052498132807083466727341959775262315986064494004941 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32176763105230028400403853613420732314819191681859587657160293278326060275732823994054227597843113387558444889313918968041836227530262386805044573438335490472296841216 rfl
  have hInt114 : (59386124124464736307278901816411706497971184728279975790093370371050511445216162900568680903428988184554383051619861052498132807083466727341959775262315986064494004941 : Int) * 1099511627776 < ((1558430468369 : Int)+1) * 41898394139907896642325905016871022646181623339116128110641970900697091216399003821235665640351378326579636079334234051460754879158272653740212224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9721631034677868241922051403450290331362431657256540453481677622371030940666179827181438042508264939021191190020315083418918651628010266935167650561664509527703158783 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G009082P01LogY * q11EdgeS000G009082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G009082P01LogY * q11EdgeS000G009082P01LogP6) / ((1 : Rat) - (q11EdgeS000G009082P01LogY ^ 2))))) + ((q11EdgeS000G009082P01LogK : Rat) * L2.lo))) = N3.frac (1558430468369) 1099511627776 := root129_rdn_cert (1558430468369 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (125695182419723689926977715050613067938544870017348384331925912702091273649197011463706996921054134979738908238002702154382264637474817961220636672000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1558430468371 : Int)-1) * 125695182419723689926977715050613067938544870017348384331925912702091273649197011463706996921054134979738908238002702154382264637474817961220636672000000000000000000000 < (178158372373505028537100845819792360583530681003804084000634942642483650376482200162102034330700384143853718533713074189819252486562467667864843747499295550964067819417 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92682562464551430306981820418248130333417427868694325921757365304481479133504364624870569557394984970399584001657981722665582815879569522288316013816974213644489326591 rfl
  have hInt118 : (178158372373505028537100845819792360583530681003804084000634942642483650376482200162102034330700384143853718533713074189819252486562467667864843747499295550964067819417 : Int) * 1099511627776 ≤ (1558430468371 : Int) * 125695182419723689926977715050613067938544870017348384331925912702091273649197011463706996921054134979738908238002702154382264637474817961220636672000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33012619955172259619995894632364937605127442148654058410168547397609794515692646838836427363659150009339324236344720431716681821595248438932320658183025786355510673408 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G009082P01LogY * q11EdgeS000G009082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G009082P01LogY * q11EdgeS000G009082P01LogP6) / ((1 : Rat) - (q11EdgeS000G009082P01LogY ^ 2))))) + ((q11EdgeS000G009082P01LogUp - q11EdgeS000G009082P01LogDown) / q11EdgeS000G009082P01LogDown)) + ((q11EdgeS000G009082P01LogK : Rat) * L2.hi))) = N3.frac (1558430468371) 1099511627776 := root129_rup_cert (1558430468371 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G009082P01LogPositive.lo = N3.frac (1558430468369) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G009082P01LogPositive.hi = N3.frac (1558430468371) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1558430468369 : Int) * 1099511627776 = (1558430468369 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G009082P01LogY * q11EdgeS000G009082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G009082P01LogY * q11EdgeS000G009082P01LogP6) / ((1 : Rat) - (q11EdgeS000G009082P01LogY ^ 2))))) + ((q11EdgeS000G009082P01LogK : Rat) * L2.lo))) = q11EdgeS000G009082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1558430468371 : Int) * 1099511627776 = (1558430468371 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G009082P01LogY * q11EdgeS000G009082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G009082P01LogY * q11EdgeS000G009082P01LogP6) / ((1 : Rat) - (q11EdgeS000G009082P01LogY ^ 2))))) + ((q11EdgeS000G009082P01LogUp - q11EdgeS000G009082P01LogDown) / q11EdgeS000G009082P01LogDown)) + ((q11EdgeS000G009082P01LogK : Rat) * L2.hi))) = q11EdgeS000G009082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G009082P01LogValue : QI := ⟨((1558430468369 : Rat) / 1099511627776), ((1558430468371 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G009082P01LogValue_exact : logI q11EdgeS000G009082P01LogArgument = q11EdgeS000G009082P01LogValue := by
  refine q11LogI082_exact q11EdgeS000G009082P01LogArgument q11EdgeS000G009082P01LogK q11EdgeS000G009082P01LogPositive q11EdgeS000G009082P01LogValue q11EdgeS000G009082P01LogK_exact q11EdgeS000G009082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P01LogArgument = N3.frac (1612012147984235849539295358794919549072049) (390666480504291044688408183365389506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (390666480504291044688408183365389506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390666480504291044688408183365389506249999 rfl
  have hInt7 : (0 : Int) * 390666480504291044688408183365389506250000 < (1612012147984235849539295358794919549072049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1612012147984235849539295358794919549072048 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G009082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G009082P01LogPositive.lo = N3.frac (1558430468369) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G009082P01LogPositive.hi = N3.frac (1558430468371) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G009082P01LogValue.lo = N3.frac (1558430468369) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G009082P01LogValue.hi = N3.frac (1558430468371) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1558430468369 : Int) * 1099511627776 = (1558430468369 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G009082P01LogPositive.lo = q11EdgeS000G009082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1558430468371 : Int) * 1099511627776 = (1558430468371 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G009082P01LogPositive.hi = q11EdgeS000G009082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G009082P01AtanMagnitude : Rat := ((181372510287710664001 : Rat) / 1489836787500000000)
def q11EdgeS000G009082P01AtanReduced : Rat := ((1489836787500000000 : Rat) / 181372510287710664001)
def q11EdgeS000G009082P01AtanRatio : Rat := ((1489836787500000000 : Rat) / 181372510287710664001)
def q11EdgeS000G009082P01AtanDown : Rat := ((9031649111 : Rat) / 1099511627776)
def q11EdgeS000G009082P01AtanUp : Rat := ((1128956139 : Rat) / 137438953472)
def q11EdgeS000G009082P01AtanIndex : Nat := 0
theorem q11EdgeS000G009082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G009082P01AtanArgument = q11EdgeS000G009082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G009082P01AtanArgument = N3.frac (181372510287710664001) (1489836787500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1489836787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1489836787499999999 rfl
  have hInt5 : (0 : Int) * 1489836787500000000 ≤ (181372510287710664001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 181372510287710664001 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G009082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G009082P01AtanMagnitude = N3.frac (181372510287710664001) (1489836787500000000) := rfl
  have hInt8 : (1489836787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1489836787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (181372510287710664001 : Int) * 1489836787500000000 = (181372510287710664001 : Int) * 1489836787500000000 := rfl
  have hBridge11 : q11EdgeS000G009082P01AtanArgument = q11EdgeS000G009082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G009082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G009082P01AtanMagnitude = q11EdgeS000G009082P01AtanReduced := by
  have hBridge1 : q11EdgeS000G009082P01AtanMagnitude = N3.frac (181372510287710664001) (1489836787500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1489836787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1489836787499999999 rfl
  have hInt5 : (1 : Int) * 1489836787500000000 < (181372510287710664001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 179882673500210664000 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G009082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1489836787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (181372510287710664001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (181372510287710664001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1489836787500000000 * (181372510287710664001 : Int) = (1489836787500000000 : Int) * 1 * (181372510287710664001 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G009082P01AtanMagnitude) = N3.frac (1489836787500000000) (181372510287710664001) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G009082P01AtanReduced = N3.frac (1489836787500000000) (181372510287710664001) := rfl
  have hInt14 : (181372510287710664001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (181372510287710664001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1489836787500000000 : Int) * 181372510287710664001 = (1489836787500000000 : Int) * 181372510287710664001 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G009082P01AtanMagnitude) = q11EdgeS000G009082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G009082P01AtanIndex_exact : atIdx q11EdgeS000G009082P01AtanReduced = q11EdgeS000G009082P01AtanIndex := by
  have hBridge1 : q11EdgeS000G009082P01AtanReduced = N3.frac (1489836787500000000) (181372510287710664001) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (181372510287710664001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 181372510287710664000 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1489836787500000000 : Int) * 8 < (1 : Int) * 181372510287710664001 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 169453815987710664000 rfl
  have hBridge13 : q11EdgeS000G009082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G009082P01AtanIndex]
theorem q11EdgeS000G009082P01AtanRatio_exact : (q11EdgeS000G009082P01AtanReduced - (q11EdgeS000G009082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G009082P01AtanReduced * ((q11EdgeS000G009082P01AtanIndex : Rat) / 4)) = q11EdgeS000G009082P01AtanRatio := by
  have hBridge1 : q11EdgeS000G009082P01AtanReduced = N3.frac (1489836787500000000) (181372510287710664001) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G009082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G009082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G009082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G009082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (181372510287710664001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (181372510287710664001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1489836787500000000 : Int) * 1 - (0 : Int) * 181372510287710664001) * (181372510287710664001 : Int) = (1489836787500000000 : Int) * 181372510287710664001 * 1 := rfl
  have hBridge16 : (q11EdgeS000G009082P01AtanReduced - ((q11EdgeS000G009082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1489836787500000000) (181372510287710664001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (181372510287710664001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1489836787500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 181372510287710664001 * 1 := rfl
  have hBridge22 : (q11EdgeS000G009082P01AtanReduced * ((q11EdgeS000G009082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G009082P01AtanReduced * ((q11EdgeS000G009082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (181372510287710664001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (181372510287710664001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1489836787500000000 : Int) * 1 * (181372510287710664001 : Int) = (1489836787500000000 : Int) * 181372510287710664001 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G009082P01AtanReduced - ((q11EdgeS000G009082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G009082P01AtanReduced * ((q11EdgeS000G009082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1489836787500000000) (181372510287710664001) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G009082P01AtanRatio = N3.frac (1489836787500000000) (181372510287710664001) := rfl
  have hInt35 : (181372510287710664001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (181372510287710664001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1489836787500000000 : Int) * 181372510287710664001 = (1489836787500000000 : Int) * 181372510287710664001 := rfl
  have hBridge38 : ((q11EdgeS000G009082P01AtanReduced - ((q11EdgeS000G009082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G009082P01AtanReduced * ((q11EdgeS000G009082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G009082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G009082P01AtanDown_exact : rdn q11EdgeS000G009082P01AtanRatio = q11EdgeS000G009082P01AtanDown := by
  have hBridge1 : q11EdgeS000G009082P01AtanRatio = N3.frac (1489836787500000000) (181372510287710664001) := rfl
  have hInt2 : 0 < (181372510287710664001 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (9031649111 : Int) * 181372510287710664001 ≤ (1489836787500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44851236850148646889 rfl
  have hInt4 : (1489836787500000000 : Int) * 1099511627776 < ((9031649111 : Int)+1) * 181372510287710664001 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136521273437562017111 rfl
  have hBridge5 : (rdn q11EdgeS000G009082P01AtanRatio) = N3.frac (9031649111) 1099511627776 := root129_rdn_cert (9031649111 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G009082P01AtanDown = N3.frac (9031649111) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9031649111 : Int) * 1099511627776 = (9031649111 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G009082P01AtanRatio) = q11EdgeS000G009082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G009082P01AtanUp_exact : rup q11EdgeS000G009082P01AtanRatio = q11EdgeS000G009082P01AtanUp := by
  have hBridge1 : q11EdgeS000G009082P01AtanRatio = N3.frac (1489836787500000000) (181372510287710664001) := rfl
  have hInt2 : 0 < (181372510287710664001 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((9031649112 : Int)-1) * 181372510287710664001 < (1489836787500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44851236850148646888 rfl
  have hInt4 : (1489836787500000000 : Int) * 1099511627776 ≤ (9031649112 : Int) * 181372510287710664001 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 136521273437562017112 rfl
  have hBridge5 : (rup q11EdgeS000G009082P01AtanRatio) = N3.frac (9031649112) 1099511627776 := root129_rup_cert (9031649112 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G009082P01AtanUp = N3.frac (1128956139) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9031649112 : Int) * 137438953472 = (1128956139 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G009082P01AtanRatio) = q11EdgeS000G009082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G009082P01AtanH0 : Rat := ((8947294595532007433569965944455693118885345301446061576352745580177129036279197362436569990319140061137981841320082113020373 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G009082P01AtanH1 : Rat := ((2466965154113938132965146311729260583496376374739317847446136041758655151243333218579216140102392827 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G009082P01AtanH2 : Rat := ((1224366007221284590649503048124652827751661018052395223864457459642836560693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G009082P01AtanH3 : Rat := ((144681069321029541982951673269893967837153194154015 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G009082P01AtanH4 : Rat := ((13297449879589942877955047 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G009082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G009082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G009082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G009082P01AtanP1 : Rat := ((81570685664227090321 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G009082P01AtanP2 : Rat := ((6653776759732142947279307286301891883041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G009082P01AtanP3 : Rat := ((542753132548050093489864810878512019768354398954851075146161 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G009082P01AtanP4 : Rat := ((44272745168351575535281667501680605066719196358269361124780360982498040823407681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G009082P01AtanP5 : Rat := ((3611358179620035040939445599810515688321049230539159072069421726966089186732039035646643938592155601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G009082P01AtanP6 : Rat := ((294580962890721233769392777696049700016599910245815176931488662313349200552569659124039691377021170039935600967513037921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G009082P01AtanH6_exact : hsum (-q11EdgeS000G009082P01AtanDown ^ 2) 6 0 = q11EdgeS000G009082P01AtanH6 := by
  have hBridge1 : q11EdgeS000G009082P01AtanDown = N3.frac (9031649111) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9031649111 : Int) * (9031649111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (81570685664227090321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G009082P01AtanDown * q11EdgeS000G009082P01AtanDown) = N3.frac (81570685664227090321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P01AtanDown ^ 2) = (q11EdgeS000G009082P01AtanDown * q11EdgeS000G009082P01AtanDown) := pow_two q11EdgeS000G009082P01AtanDown
  have hBridge8 : (q11EdgeS000G009082P01AtanDown ^ 2) = N3.frac (81570685664227090321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P01AtanDown ^ 2)) = N3.frac (-81570685664227090321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (81570685664227090321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G009082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G009082P01AtanH5_exact : hsum (-q11EdgeS000G009082P01AtanDown ^ 2) 5 1 = q11EdgeS000G009082P01AtanH5 := by
  have hBridge1 : q11EdgeS000G009082P01AtanDown = N3.frac (9031649111) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9031649111 : Int) * (9031649111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (81570685664227090321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G009082P01AtanDown * q11EdgeS000G009082P01AtanDown) = N3.frac (81570685664227090321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P01AtanDown ^ 2) = (q11EdgeS000G009082P01AtanDown * q11EdgeS000G009082P01AtanDown) := pow_two q11EdgeS000G009082P01AtanDown
  have hBridge8 : (q11EdgeS000G009082P01AtanDown ^ 2) = N3.frac (81570685664227090321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P01AtanDown ^ 2)) = N3.frac (-81570685664227090321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (81570685664227090321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-81570685664227090321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G009082P01AtanDown ^ 2)) * q11EdgeS000G009082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G009082P01AtanDown ^ 2)) * q11EdgeS000G009082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G009082P01AtanDown ^ 2)) * q11EdgeS000G009082P01AtanH6)) = q11EdgeS000G009082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082P01AtanDown ^ 2) 5 0 q11EdgeS000G009082P01AtanH6 q11EdgeS000G009082P01AtanH5 q11EdgeS000G009082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b82a789ef95e1947 : q11EdgeS000G009082P01AtanH4 = N3.frac (13297449879589942877955047) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G009082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P01AtanH4_exact : hsum (-q11EdgeS000G009082P01AtanDown ^ 2) 4 2 = q11EdgeS000G009082P01AtanH4 := by
  have hBridge1 : q11EdgeS000G009082P01AtanDown = N3.frac (9031649111) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9031649111 : Int) * (9031649111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (81570685664227090321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G009082P01AtanDown * q11EdgeS000G009082P01AtanDown) = N3.frac (81570685664227090321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P01AtanDown ^ 2) = (q11EdgeS000G009082P01AtanDown * q11EdgeS000G009082P01AtanDown) := pow_two q11EdgeS000G009082P01AtanDown
  have hBridge8 : (q11EdgeS000G009082P01AtanDown ^ 2) = N3.frac (81570685664227090321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P01AtanDown ^ 2)) = N3.frac (-81570685664227090321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (81570685664227090321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P01AtanH4 = N3.frac (13297449879589942877955047) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b82a789ef95e1947
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-81570685664227090321 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-81570685664227090321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G009082P01AtanDown ^ 2)) * q11EdgeS000G009082P01AtanH5) = N3.frac (-81570685664227090321) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-81570685664227090321 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297449879589942877955047 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G009082P01AtanDown ^ 2)) * q11EdgeS000G009082P01AtanH5)) = N3.frac (13297449879589942877955047) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297449879589942877955047 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297449879589942877955047 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G009082P01AtanDown ^ 2)) * q11EdgeS000G009082P01AtanH5)) = q11EdgeS000G009082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082P01AtanDown ^ 2) 4 1 q11EdgeS000G009082P01AtanH5 q11EdgeS000G009082P01AtanH4 q11EdgeS000G009082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_246dbb7de5c4a501 : q11EdgeS000G009082P01AtanH3 = N3.frac (144681069321029541982951673269893967837153194154015) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G009082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P01AtanH3_exact : hsum (-q11EdgeS000G009082P01AtanDown ^ 2) 3 3 = q11EdgeS000G009082P01AtanH3 := by
  have hBridge1 : q11EdgeS000G009082P01AtanDown = N3.frac (9031649111) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9031649111 : Int) * (9031649111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (81570685664227090321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G009082P01AtanDown * q11EdgeS000G009082P01AtanDown) = N3.frac (81570685664227090321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P01AtanDown ^ 2) = (q11EdgeS000G009082P01AtanDown * q11EdgeS000G009082P01AtanDown) := pow_two q11EdgeS000G009082P01AtanDown
  have hBridge8 : (q11EdgeS000G009082P01AtanDown ^ 2) = N3.frac (81570685664227090321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P01AtanDown ^ 2)) = N3.frac (-81570685664227090321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (81570685664227090321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P01AtanH3 = N3.frac (144681069321029541982951673269893967837153194154015) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_246dbb7de5c4a501
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082P01AtanH4 = N3.frac (13297449879589942877955047) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b82a789ef95e1947
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-81570685664227090321 : Int) * (13297449879589942877955047 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-1084682104263845601875024145435872683446800087 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082P01AtanDown ^ 2)) * q11EdgeS000G009082P01AtanH4) = N3.frac (-1084682104263845601875024145435872683446800087) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-1084682104263845601875024145435872683446800087 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144681069321029541982951673269893967837153194154015 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G009082P01AtanDown ^ 2)) * q11EdgeS000G009082P01AtanH4)) = N3.frac (144681069321029541982951673269893967837153194154015) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144681069321029541982951673269893967837153194154015 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144681069321029541982951673269893967837153194154015 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G009082P01AtanDown ^ 2)) * q11EdgeS000G009082P01AtanH4)) = q11EdgeS000G009082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082P01AtanDown ^ 2) 3 2 q11EdgeS000G009082P01AtanH4 q11EdgeS000G009082P01AtanH3 q11EdgeS000G009082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_74b07f151f83499a : q11EdgeS000G009082P01AtanH2 = N3.frac (1224366007221284590649503048124652827751661018052395223864457459642836560693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G009082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P01AtanH2_exact : hsum (-q11EdgeS000G009082P01AtanDown ^ 2) 2 4 = q11EdgeS000G009082P01AtanH2 := by
  have hBridge1 : q11EdgeS000G009082P01AtanDown = N3.frac (9031649111) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9031649111 : Int) * (9031649111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (81570685664227090321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G009082P01AtanDown * q11EdgeS000G009082P01AtanDown) = N3.frac (81570685664227090321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P01AtanDown ^ 2) = (q11EdgeS000G009082P01AtanDown * q11EdgeS000G009082P01AtanDown) := pow_two q11EdgeS000G009082P01AtanDown
  have hBridge8 : (q11EdgeS000G009082P01AtanDown ^ 2) = N3.frac (81570685664227090321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P01AtanDown ^ 2)) = N3.frac (-81570685664227090321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (81570685664227090321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P01AtanH2 = N3.frac (1224366007221284590649503048124652827751661018052395223864457459642836560693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_74b07f151f83499a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082P01AtanH3 = N3.frac (144681069321029541982951673269893967837153194154015) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_246dbb7de5c4a501
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-81570685664227090321 : Int) * (144681069321029541982951673269893967837153194154015 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-11801734027149950344423978037940743357064496481742822763127570589788815 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082P01AtanDown ^ 2)) * q11EdgeS000G009082P01AtanH3) = N3.frac (-11801734027149950344423978037940743357064496481742822763127570589788815) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-11801734027149950344423978037940743357064496481742822763127570589788815 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224366007221284590649503048124652827751661018052395223864457459642836560693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G009082P01AtanDown ^ 2)) * q11EdgeS000G009082P01AtanH3)) = N3.frac (1224366007221284590649503048124652827751661018052395223864457459642836560693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224366007221284590649503048124652827751661018052395223864457459642836560693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224366007221284590649503048124652827751661018052395223864457459642836560693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G009082P01AtanDown ^ 2)) * q11EdgeS000G009082P01AtanH3)) = q11EdgeS000G009082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082P01AtanDown ^ 2) 2 3 q11EdgeS000G009082P01AtanH3 q11EdgeS000G009082P01AtanH2 q11EdgeS000G009082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a96582f74799943f : q11EdgeS000G009082P01AtanH1 = N3.frac (2466965154113938132965146311729260583496376374739317847446136041758655151243333218579216140102392827) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G009082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P01AtanH1_exact : hsum (-q11EdgeS000G009082P01AtanDown ^ 2) 1 5 = q11EdgeS000G009082P01AtanH1 := by
  have hBridge1 : q11EdgeS000G009082P01AtanDown = N3.frac (9031649111) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9031649111 : Int) * (9031649111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (81570685664227090321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G009082P01AtanDown * q11EdgeS000G009082P01AtanDown) = N3.frac (81570685664227090321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P01AtanDown ^ 2) = (q11EdgeS000G009082P01AtanDown * q11EdgeS000G009082P01AtanDown) := pow_two q11EdgeS000G009082P01AtanDown
  have hBridge8 : (q11EdgeS000G009082P01AtanDown ^ 2) = N3.frac (81570685664227090321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P01AtanDown ^ 2)) = N3.frac (-81570685664227090321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (81570685664227090321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P01AtanH1 = N3.frac (2466965154113938132965146311729260583496376374739317847446136041758655151243333218579216140102392827) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a96582f74799943f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082P01AtanH2 = N3.frac (1224366007221284590649503048124652827751661018052395223864457459642836560693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_74b07f151f83499a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-81570685664227090321 : Int) * (1224366007221284590649503048124652827751661018052395223864457459642836560693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-99872374713012201103758896572108869747348582616101842697015276008632033306616697305070309352453 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082P01AtanDown ^ 2)) * q11EdgeS000G009082P01AtanH2) = N3.frac (-99872374713012201103758896572108869747348582616101842697015276008632033306616697305070309352453) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-99872374713012201103758896572108869747348582616101842697015276008632033306616697305070309352453 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466965154113938132965146311729260583496376374739317847446136041758655151243333218579216140102392827 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G009082P01AtanDown ^ 2)) * q11EdgeS000G009082P01AtanH2)) = N3.frac (2466965154113938132965146311729260583496376374739317847446136041758655151243333218579216140102392827) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466965154113938132965146311729260583496376374739317847446136041758655151243333218579216140102392827 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466965154113938132965146311729260583496376374739317847446136041758655151243333218579216140102392827 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G009082P01AtanDown ^ 2)) * q11EdgeS000G009082P01AtanH2)) = q11EdgeS000G009082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082P01AtanDown ^ 2) 1 4 q11EdgeS000G009082P01AtanH2 q11EdgeS000G009082P01AtanH1 q11EdgeS000G009082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_402a46c79e638f85 : q11EdgeS000G009082P01AtanH0 = N3.frac (8947294595532007433569965944455693118885345301446061576352745580177129036279197362436569990319140061137981841320082113020373) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G009082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P01AtanH0_exact : hsum (-q11EdgeS000G009082P01AtanDown ^ 2) 0 6 = q11EdgeS000G009082P01AtanH0 := by
  have hBridge1 : q11EdgeS000G009082P01AtanDown = N3.frac (9031649111) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9031649111 : Int) * (9031649111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (81570685664227090321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G009082P01AtanDown * q11EdgeS000G009082P01AtanDown) = N3.frac (81570685664227090321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G009082P01AtanDown ^ 2) = (q11EdgeS000G009082P01AtanDown * q11EdgeS000G009082P01AtanDown) := pow_two q11EdgeS000G009082P01AtanDown
  have hBridge8 : (q11EdgeS000G009082P01AtanDown ^ 2) = N3.frac (81570685664227090321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G009082P01AtanDown ^ 2)) = N3.frac (-81570685664227090321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (81570685664227090321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G009082P01AtanH0 = N3.frac (8947294595532007433569965944455693118885345301446061576352745580177129036279197362436569990319140061137981841320082113020373) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_402a46c79e638f85
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G009082P01AtanH1 = N3.frac (2466965154113938132965146311729260583496376374739317847446136041758655151243333218579216140102392827) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a96582f74799943f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-81570685664227090321 : Int) * (2466965154113938132965146311729260583496376374739317847446136041758655151243333218579216140102392827 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-201232039130829587793986534743025667085270707197895605489090236214974009157376955151158796537524787422649565487951527467 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G009082P01AtanDown ^ 2)) * q11EdgeS000G009082P01AtanH1) = N3.frac (-201232039130829587793986534743025667085270707197895605489090236214974009157376955151158796537524787422649565487951527467) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-201232039130829587793986534743025667085270707197895605489090236214974009157376955151158796537524787422649565487951527467 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947294595532007433569965944455693118885345301446061576352745580177129036279197362436569990319140061137981841320082113020373 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G009082P01AtanDown ^ 2)) * q11EdgeS000G009082P01AtanH1)) = N3.frac (8947294595532007433569965944455693118885345301446061576352745580177129036279197362436569990319140061137981841320082113020373) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947294595532007433569965944455693118885345301446061576352745580177129036279197362436569990319140061137981841320082113020373 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947294595532007433569965944455693118885345301446061576352745580177129036279197362436569990319140061137981841320082113020373 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G009082P01AtanDown ^ 2)) * q11EdgeS000G009082P01AtanH1)) = q11EdgeS000G009082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G009082P01AtanDown ^ 2) 0 5 q11EdgeS000G009082P01AtanH1 q11EdgeS000G009082P01AtanH0 q11EdgeS000G009082P01AtanH1_exact hBridge33
theorem q11EdgeS000G009082P01AtanP0_exact : (q11EdgeS000G009082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G009082P01AtanP0 := by
  have hBridge1 : q11EdgeS000G009082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G009082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a9a24f2474b45661 : q11EdgeS000G009082P01AtanP1 = N3.frac (81570685664227090321) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G009082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P01AtanP1_exact : (q11EdgeS000G009082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G009082P01AtanP1 := by
  have hBridge1 : q11EdgeS000G009082P01AtanP1 = N3.frac (81570685664227090321) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a9a24f2474b45661
  have hBridge2 : q11EdgeS000G009082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G009082P01AtanDown = N3.frac (9031649111) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9031649111 : Int) * (9031649111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (81570685664227090321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G009082P01AtanDown * q11EdgeS000G009082P01AtanDown) = N3.frac (81570685664227090321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P01AtanDown ^ 2) = (q11EdgeS000G009082P01AtanDown * q11EdgeS000G009082P01AtanDown) := pow_two q11EdgeS000G009082P01AtanDown
  have hBridge10 : (q11EdgeS000G009082P01AtanDown ^ 2) = N3.frac (81570685664227090321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (81570685664227090321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (81570685664227090321 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P01AtanP0 * (q11EdgeS000G009082P01AtanDown ^ 2)) = N3.frac (81570685664227090321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (81570685664227090321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (81570685664227090321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082P01AtanP0 * (q11EdgeS000G009082P01AtanDown ^ 2)) = q11EdgeS000G009082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P01AtanDown ^ 2) 0 q11EdgeS000G009082P01AtanP0 q11EdgeS000G009082P01AtanP1 q11EdgeS000G009082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4961f4e7a3b8bc3d : q11EdgeS000G009082P01AtanP2 = N3.frac (6653776759732142947279307286301891883041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G009082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P01AtanP2_exact : (q11EdgeS000G009082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G009082P01AtanP2 := by
  have hBridge1 : q11EdgeS000G009082P01AtanP2 = N3.frac (6653776759732142947279307286301891883041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4961f4e7a3b8bc3d
  have hBridge2 : q11EdgeS000G009082P01AtanP1 = N3.frac (81570685664227090321) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a9a24f2474b45661
  have hBridge3 : q11EdgeS000G009082P01AtanDown = N3.frac (9031649111) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9031649111 : Int) * (9031649111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (81570685664227090321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G009082P01AtanDown * q11EdgeS000G009082P01AtanDown) = N3.frac (81570685664227090321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P01AtanDown ^ 2) = (q11EdgeS000G009082P01AtanDown * q11EdgeS000G009082P01AtanDown) := pow_two q11EdgeS000G009082P01AtanDown
  have hBridge10 : (q11EdgeS000G009082P01AtanDown ^ 2) = N3.frac (81570685664227090321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (81570685664227090321 : Int) * (81570685664227090321 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (6653776759732142947279307286301891883041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P01AtanP1 * (q11EdgeS000G009082P01AtanDown ^ 2)) = N3.frac (6653776759732142947279307286301891883041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6653776759732142947279307286301891883041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (6653776759732142947279307286301891883041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082P01AtanP1 * (q11EdgeS000G009082P01AtanDown ^ 2)) = q11EdgeS000G009082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P01AtanDown ^ 2) 1 q11EdgeS000G009082P01AtanP1 q11EdgeS000G009082P01AtanP2 q11EdgeS000G009082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d17f60f9ea27d7db : q11EdgeS000G009082P01AtanP3 = N3.frac (542753132548050093489864810878512019768354398954851075146161) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G009082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P01AtanP3_exact : (q11EdgeS000G009082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G009082P01AtanP3 := by
  have hBridge1 : q11EdgeS000G009082P01AtanP3 = N3.frac (542753132548050093489864810878512019768354398954851075146161) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d17f60f9ea27d7db
  have hBridge2 : q11EdgeS000G009082P01AtanP2 = N3.frac (6653776759732142947279307286301891883041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4961f4e7a3b8bc3d
  have hBridge3 : q11EdgeS000G009082P01AtanDown = N3.frac (9031649111) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9031649111 : Int) * (9031649111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (81570685664227090321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G009082P01AtanDown * q11EdgeS000G009082P01AtanDown) = N3.frac (81570685664227090321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P01AtanDown ^ 2) = (q11EdgeS000G009082P01AtanDown * q11EdgeS000G009082P01AtanDown) := pow_two q11EdgeS000G009082P01AtanDown
  have hBridge10 : (q11EdgeS000G009082P01AtanDown ^ 2) = N3.frac (81570685664227090321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6653776759732142947279307286301891883041 : Int) * (81570685664227090321 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (542753132548050093489864810878512019768354398954851075146161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P01AtanP2 * (q11EdgeS000G009082P01AtanDown ^ 2)) = N3.frac (542753132548050093489864810878512019768354398954851075146161) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (542753132548050093489864810878512019768354398954851075146161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (542753132548050093489864810878512019768354398954851075146161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082P01AtanP2 * (q11EdgeS000G009082P01AtanDown ^ 2)) = q11EdgeS000G009082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P01AtanDown ^ 2) 2 q11EdgeS000G009082P01AtanP2 q11EdgeS000G009082P01AtanP3 q11EdgeS000G009082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_dbc8be02897bd45e : q11EdgeS000G009082P01AtanP4 = N3.frac (44272745168351575535281667501680605066719196358269361124780360982498040823407681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G009082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P01AtanP4_exact : (q11EdgeS000G009082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G009082P01AtanP4 := by
  have hBridge1 : q11EdgeS000G009082P01AtanP4 = N3.frac (44272745168351575535281667501680605066719196358269361124780360982498040823407681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dbc8be02897bd45e
  have hBridge2 : q11EdgeS000G009082P01AtanP3 = N3.frac (542753132548050093489864810878512019768354398954851075146161) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d17f60f9ea27d7db
  have hBridge3 : q11EdgeS000G009082P01AtanDown = N3.frac (9031649111) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9031649111 : Int) * (9031649111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (81570685664227090321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G009082P01AtanDown * q11EdgeS000G009082P01AtanDown) = N3.frac (81570685664227090321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P01AtanDown ^ 2) = (q11EdgeS000G009082P01AtanDown * q11EdgeS000G009082P01AtanDown) := pow_two q11EdgeS000G009082P01AtanDown
  have hBridge10 : (q11EdgeS000G009082P01AtanDown ^ 2) = N3.frac (81570685664227090321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (542753132548050093489864810878512019768354398954851075146161 : Int) * (81570685664227090321 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (44272745168351575535281667501680605066719196358269361124780360982498040823407681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P01AtanP3 * (q11EdgeS000G009082P01AtanDown ^ 2)) = N3.frac (44272745168351575535281667501680605066719196358269361124780360982498040823407681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44272745168351575535281667501680605066719196358269361124780360982498040823407681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (44272745168351575535281667501680605066719196358269361124780360982498040823407681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082P01AtanP3 * (q11EdgeS000G009082P01AtanDown ^ 2)) = q11EdgeS000G009082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P01AtanDown ^ 2) 3 q11EdgeS000G009082P01AtanP3 q11EdgeS000G009082P01AtanP4 q11EdgeS000G009082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7d97c7657d7a1d46 : q11EdgeS000G009082P01AtanP5 = N3.frac (3611358179620035040939445599810515688321049230539159072069421726966089186732039035646643938592155601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G009082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P01AtanP5_exact : (q11EdgeS000G009082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G009082P01AtanP5 := by
  have hBridge1 : q11EdgeS000G009082P01AtanP5 = N3.frac (3611358179620035040939445599810515688321049230539159072069421726966089186732039035646643938592155601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7d97c7657d7a1d46
  have hBridge2 : q11EdgeS000G009082P01AtanP4 = N3.frac (44272745168351575535281667501680605066719196358269361124780360982498040823407681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dbc8be02897bd45e
  have hBridge3 : q11EdgeS000G009082P01AtanDown = N3.frac (9031649111) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9031649111 : Int) * (9031649111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (81570685664227090321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G009082P01AtanDown * q11EdgeS000G009082P01AtanDown) = N3.frac (81570685664227090321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P01AtanDown ^ 2) = (q11EdgeS000G009082P01AtanDown * q11EdgeS000G009082P01AtanDown) := pow_two q11EdgeS000G009082P01AtanDown
  have hBridge10 : (q11EdgeS000G009082P01AtanDown ^ 2) = N3.frac (81570685664227090321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44272745168351575535281667501680605066719196358269361124780360982498040823407681 : Int) * (81570685664227090321 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3611358179620035040939445599810515688321049230539159072069421726966089186732039035646643938592155601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P01AtanP4 * (q11EdgeS000G009082P01AtanDown ^ 2)) = N3.frac (3611358179620035040939445599810515688321049230539159072069421726966089186732039035646643938592155601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3611358179620035040939445599810515688321049230539159072069421726966089186732039035646643938592155601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3611358179620035040939445599810515688321049230539159072069421726966089186732039035646643938592155601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082P01AtanP4 * (q11EdgeS000G009082P01AtanDown ^ 2)) = q11EdgeS000G009082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P01AtanDown ^ 2) 4 q11EdgeS000G009082P01AtanP4 q11EdgeS000G009082P01AtanP5 q11EdgeS000G009082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c0feb84d436ad424 : q11EdgeS000G009082P01AtanP6 = N3.frac (294580962890721233769392777696049700016599910245815176931488662313349200552569659124039691377021170039935600967513037921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G009082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P01AtanP6_exact : (q11EdgeS000G009082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G009082P01AtanP6 := by
  have hBridge1 : q11EdgeS000G009082P01AtanP6 = N3.frac (294580962890721233769392777696049700016599910245815176931488662313349200552569659124039691377021170039935600967513037921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c0feb84d436ad424
  have hBridge2 : q11EdgeS000G009082P01AtanP5 = N3.frac (3611358179620035040939445599810515688321049230539159072069421726966089186732039035646643938592155601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7d97c7657d7a1d46
  have hBridge3 : q11EdgeS000G009082P01AtanDown = N3.frac (9031649111) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9031649111 : Int) * (9031649111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (81570685664227090321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G009082P01AtanDown * q11EdgeS000G009082P01AtanDown) = N3.frac (81570685664227090321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G009082P01AtanDown ^ 2) = (q11EdgeS000G009082P01AtanDown * q11EdgeS000G009082P01AtanDown) := pow_two q11EdgeS000G009082P01AtanDown
  have hBridge10 : (q11EdgeS000G009082P01AtanDown ^ 2) = N3.frac (81570685664227090321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3611358179620035040939445599810515688321049230539159072069421726966089186732039035646643938592155601 : Int) * (81570685664227090321 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (294580962890721233769392777696049700016599910245815176931488662313349200552569659124039691377021170039935600967513037921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G009082P01AtanP5 * (q11EdgeS000G009082P01AtanDown ^ 2)) = N3.frac (294580962890721233769392777696049700016599910245815176931488662313349200552569659124039691377021170039935600967513037921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (294580962890721233769392777696049700016599910245815176931488662313349200552569659124039691377021170039935600967513037921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (294580962890721233769392777696049700016599910245815176931488662313349200552569659124039691377021170039935600967513037921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G009082P01AtanP5 * (q11EdgeS000G009082P01AtanDown ^ 2)) = q11EdgeS000G009082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G009082P01AtanDown ^ 2) 5 q11EdgeS000G009082P01AtanP5 q11EdgeS000G009082P01AtanP6 q11EdgeS000G009082P01AtanP5_exact hBridge19
def q11EdgeS000G009082P01AtanSeries : QI := ⟨((1269994379331935834735353022230477523527089934021603754237785271486436316028655639303756794518674358142885386236445575677324476278976726953753072350186792029649 : Rat) / (45045 * 2 ^ 520)), ((1269994379472554998184336910730686179597002608640614413214379853448404005052054798309753021157344355035393323288258373052822418007496121498371404085163574948399 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G009082P01AtanShifted : QI := ⟨((1269994379331935834735353022230477523527089934021603754237785271486436316028655639303756794518674358142885386236445575677324476278976726953753072350186792029649 : Rat) / (45045 * 2 ^ 520)), ((1269994379472554998184336910730686179597002608640614413214379853448404005052054798309753021157344355035393323288258373052822418007496121498371404085163574948399 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G009082P01AtanPositive : QI := ⟨((4608051375258434015088062641307739149935443245208248592575512171865124855911478469897221810932087448877135144647350114635280278783636938004257603530451161608764446867571780557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4608051375261116112794324198219239450201676917891116864453875759524948381711016761357326337611680316519769721150832949421654918725712524946364303123205427841638239377812968499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G009082P01AtanValue : QI := ⟨((1718077380191 : Rat) / 1099511627776), ((1718077380193 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_255adc4ab2c85d1c : q11EdgeS000G009082P01AtanSeries.lo = N3.frac (1269994379331935834735353022230477523527089934021603754237785271486436316028655639303756794518674358142885386236445575677324476278976726953753072350186792029649) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G009082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_45fa5b718b3ec1b2 : q11EdgeS000G009082P01AtanSeries.hi = N3.frac (1269994379472554998184336910730686179597002608640614413214379853448404005052054798309753021157344355035393323288258373052822418007496121498371404085163574948399) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G009082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P01AtanSeries_exact : atser q11EdgeS000G009082P01AtanRatio = q11EdgeS000G009082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G009082P01AtanRatio q11EdgeS000G009082P01AtanDown q11EdgeS000G009082P01AtanUp q11EdgeS000G009082P01AtanH0 q11EdgeS000G009082P01AtanP6 q11EdgeS000G009082P01AtanSeries
    q11EdgeS000G009082P01AtanDown_exact q11EdgeS000G009082P01AtanUp_exact q11EdgeS000G009082P01AtanH0_exact q11EdgeS000G009082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P01AtanDown = N3.frac (9031649111) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G009082P01AtanUp = N3.frac (1128956139) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G009082P01AtanH0 = N3.frac (8947294595532007433569965944455693118885345301446061576352745580177129036279197362436569990319140061137981841320082113020373) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_402a46c79e638f85
  have hBridge7 : q11EdgeS000G009082P01AtanP6 = N3.frac (294580962890721233769392777696049700016599910245815176931488662313349200552569659124039691377021170039935600967513037921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c0feb84d436ad424
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (9031649111 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9031649111 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G009082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (9031649111 : Int) * (8947294595532007433569965944455693118885345301446061576352745580177129036279197362436569990319140061137981841320082113020373 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (80808825279591759509447574478543536136069646202733349050517533241615946683043299606243792146955139939461339345492662682507453330338403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G009082P01AtanDown * q11EdgeS000G009082P01AtanH0) = N3.frac (80808825279591759509447574478543536136069646202733349050517533241615946683043299606243792146955139939461339345492662682507453330338403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (9031649111 : Int) * (294580962890721233769392777696049700016599910245815176931488662313349200552569659124039691377021170039935600967513037921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2660551891609506421122159459688347901366741264614296434203587284888939510603176470593206117353987616219364204975489868820108938231 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G009082P01AtanDown * q11EdgeS000G009082P01AtanP6) = N3.frac (2660551891609506421122159459688347901366741264614296434203587284888939510603176470593206117353987616219364204975489868820108938231) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2660551891609506421122159459688347901366741264614296434203587284888939510603176470593206117353987616219364204975489868820108938231 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2660551891609506421122159459688347901366741264614296434203587284888939510603176470593206117353987616219364204975489868820108938231 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G009082P01AtanDown * q11EdgeS000G009082P01AtanP6) / (13 : Rat)) = N3.frac (2660551891609506421122159459688347901366741264614296434203587284888939510603176470593206117353987616219364204975489868820108938231) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((80808825279591759509447574478543536136069646202733349050517533241615946683043299606243792146955139939461339345492662682507453330338403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2660551891609506421122159459688347901366741264614296434203587284888939510603176470593206117353987616219364204975489868820108938231 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1269994379331935834735353022230477523527089934021603754237785271486436316028655639303756794518674358142885386236445575677324476278976726953753072350186792029649 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G009082P01AtanDown * q11EdgeS000G009082P01AtanH0) - ((q11EdgeS000G009082P01AtanDown * q11EdgeS000G009082P01AtanP6) / (13 : Rat))) = N3.frac (1269994379331935834735353022230477523527089934021603754237785271486436316028655639303756794518674358142885386236445575677324476278976726953753072350186792029649) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((80808825279591759509447574478543536136069646202733349050517533241615946683043299606243792146955139939461339345492662682507453330338403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2660551891609506421122159459688347901366741264614296434203587284888939510603176470593206117353987616219364204975489868820108938231 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1269994379331935834735353040668102132380969432398168809878036227957953279805729928334616678799025166622898327447363968940458656679170667433897863273541733970479 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G009082P01AtanDown * q11EdgeS000G009082P01AtanH0) + ((q11EdgeS000G009082P01AtanDown * q11EdgeS000G009082P01AtanP6) / (13 : Rat))) = N3.frac (1269994379331935834735353040668102132380969432398168809878036227957953279805729928334616678799025166622898327447363968940458656679170667433897863273541733970479) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1128956139 : Int) * 1099511627776 - (9031649111 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G009082P01AtanUp - q11EdgeS000G009082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1269994379331935834735353040668102132380969432398168809878036227957953279805729928334616678799025166622898327447363968940458656679170667433897863273541733970479 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1269994379472554998184336910730686179597002608640614413214379853448404005052054798309753021157344355035393323288258373052822418007496121498371404085163574948399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G009082P01AtanDown * q11EdgeS000G009082P01AtanH0) + ((q11EdgeS000G009082P01AtanDown * q11EdgeS000G009082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G009082P01AtanUp - q11EdgeS000G009082P01AtanDown)) = N3.frac (1269994379472554998184336910730686179597002608640614413214379853448404005052054798309753021157344355035393323288258373052822418007496121498371404085163574948399) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G009082P01AtanSeries.lo = N3.frac (1269994379331935834735353022230477523527089934021603754237785271486436316028655639303756794518674358142885386236445575677324476278976726953753072350186792029649) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_255adc4ab2c85d1c
  have hBridge52 : q11EdgeS000G009082P01AtanSeries.hi = N3.frac (1269994379472554998184336910730686179597002608640614413214379853448404005052054798309753021157344355035393323288258373052822418007496121498371404085163574948399) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45fa5b718b3ec1b2
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1269994379331935834735353022230477523527089934021603754237785271486436316028655639303756794518674358142885386236445575677324476278976726953753072350186792029649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1269994379331935834735353022230477523527089934021603754237785271486436316028655639303756794518674358142885386236445575677324476278976726953753072350186792029649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G009082P01AtanDown * q11EdgeS000G009082P01AtanH0) - ((q11EdgeS000G009082P01AtanDown * q11EdgeS000G009082P01AtanP6) / (13 : Rat))) = q11EdgeS000G009082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1269994379472554998184336910730686179597002608640614413214379853448404005052054798309753021157344355035393323288258373052822418007496121498371404085163574948399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1269994379472554998184336910730686179597002608640614413214379853448404005052054798309753021157344355035393323288258373052822418007496121498371404085163574948399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G009082P01AtanDown * q11EdgeS000G009082P01AtanH0) + ((q11EdgeS000G009082P01AtanDown * q11EdgeS000G009082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G009082P01AtanUp - q11EdgeS000G009082P01AtanDown)) = q11EdgeS000G009082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_32bf289187bec365 : q11EdgeS000G009082P01AtanShifted.lo = N3.frac (1269994379331935834735353022230477523527089934021603754237785271486436316028655639303756794518674358142885386236445575677324476278976726953753072350186792029649) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G009082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4dc44608d312cbea : q11EdgeS000G009082P01AtanShifted.hi = N3.frac (1269994379472554998184336910730686179597002608640614413214379853448404005052054798309753021157344355035393323288258373052822418007496121498371404085163574948399) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G009082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P01AtanShifted_exact : atanS q11EdgeS000G009082P01AtanReduced = q11EdgeS000G009082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G009082P01AtanReduced q11EdgeS000G009082P01AtanRatio q11EdgeS000G009082P01AtanIndex q11EdgeS000G009082P01AtanSeries q11EdgeS000G009082P01AtanShifted
    q11EdgeS000G009082P01AtanIndex_exact q11EdgeS000G009082P01AtanRatio_exact q11EdgeS000G009082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P01AtanSeries.lo = N3.frac (1269994379331935834735353022230477523527089934021603754237785271486436316028655639303756794518674358142885386236445575677324476278976726953753072350186792029649) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_255adc4ab2c85d1c
  have hBridge5 : q11EdgeS000G009082P01AtanSeries.hi = N3.frac (1269994379472554998184336910730686179597002608640614413214379853448404005052054798309753021157344355035393323288258373052822418007496121498371404085163574948399) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45fa5b718b3ec1b2
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1269994379331935834735353022230477523527089934021603754237785271486436316028655639303756794518674358142885386236445575677324476278976726953753072350186792029649 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1269994379331935834735353022230477523527089934021603754237785271486436316028655639303756794518674358142885386236445575677324476278976726953753072350186792029649 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G009082P01AtanSeries.lo) = N3.frac (1269994379331935834735353022230477523527089934021603754237785271486436316028655639303756794518674358142885386236445575677324476278976726953753072350186792029649) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1269994379472554998184336910730686179597002608640614413214379853448404005052054798309753021157344355035393323288258373052822418007496121498371404085163574948399 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1269994379472554998184336910730686179597002608640614413214379853448404005052054798309753021157344355035393323288258373052822418007496121498371404085163574948399 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G009082P01AtanSeries.hi) = N3.frac (1269994379472554998184336910730686179597002608640614413214379853448404005052054798309753021157344355035393323288258373052822418007496121498371404085163574948399) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G009082P01AtanShifted.lo = N3.frac (1269994379331935834735353022230477523527089934021603754237785271486436316028655639303756794518674358142885386236445575677324476278976726953753072350186792029649) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32bf289187bec365
  have hBridge17 : q11EdgeS000G009082P01AtanShifted.hi = N3.frac (1269994379472554998184336910730686179597002608640614413214379853448404005052054798309753021157344355035393323288258373052822418007496121498371404085163574948399) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4dc44608d312cbea
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1269994379331935834735353022230477523527089934021603754237785271486436316028655639303756794518674358142885386236445575677324476278976726953753072350186792029649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1269994379331935834735353022230477523527089934021603754237785271486436316028655639303756794518674358142885386236445575677324476278976726953753072350186792029649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G009082P01AtanSeries.lo) = q11EdgeS000G009082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1269994379472554998184336910730686179597002608640614413214379853448404005052054798309753021157344355035393323288258373052822418007496121498371404085163574948399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1269994379472554998184336910730686179597002608640614413214379853448404005052054798309753021157344355035393323288258373052822418007496121498371404085163574948399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G009082P01AtanSeries.hi) = q11EdgeS000G009082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G009082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ce8ff27d6c5ce949 : q11EdgeS000G009082P01AtanPositive.lo = N3.frac (4608051375258434015088062641307739149935443245208248592575512171865124855911478469897221810932087448877135144647350114635280278783636938004257603530451161608764446867571780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G009082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_afe9e400f52fa72c : q11EdgeS000G009082P01AtanPositive.hi = N3.frac (4608051375261116112794324198219239450201676917891116864453875759524948381711016761357326337611680316519769721150832949421654918725712524946364303123205427841638239377812968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G009082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G009082P01AtanPositive_exact : atanP q11EdgeS000G009082P01AtanMagnitude = q11EdgeS000G009082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G009082P01AtanMagnitude q11EdgeS000G009082P01AtanReduced q11EdgeS000G009082P01AtanShifted q11EdgeS000G009082P01AtanPositive
    q11EdgeS000G009082P01AtanReduced_exact q11EdgeS000G009082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P01AtanMagnitude = N3.frac (181372510287710664001) (1489836787500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1489836787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1489836787499999999 rfl
  have hInt7 : (1 : Int) * 1489836787500000000 < (181372510287710664001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 179882673500210664000 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G009082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G009082P01AtanShifted.lo = N3.frac (1269994379331935834735353022230477523527089934021603754237785271486436316028655639303756794518674358142885386236445575677324476278976726953753072350186792029649) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32bf289187bec365
  have hBridge24 : q11EdgeS000G009082P01AtanShifted.hi = N3.frac (1269994379472554998184336910730686179597002608640614413214379853448404005052054798309753021157344355035393323288258373052822418007496121498371404085163574948399) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4dc44608d312cbea
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1269994379472554998184336910730686179597002608640614413214379853448404005052054798309753021157344355035393323288258373052822418007496121498371404085163574948399 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4608051375258434015088062641307739149935443245208248592575512171865124855911478469897221810932087448877135144647350114635280278783636938004257603530451161608764446867571780557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G009082P01AtanShifted.hi) = N3.frac (4608051375258434015088062641307739149935443245208248592575512171865124855911478469897221810932087448877135144647350114635280278783636938004257603530451161608764446867571780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1269994379331935834735353022230477523527089934021603754237785271486436316028655639303756794518674358142885386236445575677324476278976726953753072350186792029649 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4608051375261116112794324198219239450201676917891116864453875759524948381711016761357326337611680316519769721150832949421654918725712524946364303123205427841638239377812968499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G009082P01AtanShifted.lo) = N3.frac (4608051375261116112794324198219239450201676917891116864453875759524948381711016761357326337611680316519769721150832949421654918725712524946364303123205427841638239377812968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G009082P01AtanPositive.lo = N3.frac (4608051375258434015088062641307739149935443245208248592575512171865124855911478469897221810932087448877135144647350114635280278783636938004257603530451161608764446867571780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce8ff27d6c5ce949
  have hBridge46 : q11EdgeS000G009082P01AtanPositive.hi = N3.frac (4608051375261116112794324198219239450201676917891116864453875759524948381711016761357326337611680316519769721150832949421654918725712524946364303123205427841638239377812968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_afe9e400f52fa72c
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4608051375258434015088062641307739149935443245208248592575512171865124855911478469897221810932087448877135144647350114635280278783636938004257603530451161608764446867571780557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4608051375258434015088062641307739149935443245208248592575512171865124855911478469897221810932087448877135144647350114635280278783636938004257603530451161608764446867571780557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G009082P01AtanShifted.hi) = q11EdgeS000G009082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4608051375261116112794324198219239450201676917891116864453875759524948381711016761357326337611680316519769721150832949421654918725712524946364303123205427841638239377812968499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4608051375261116112794324198219239450201676917891116864453875759524948381711016761357326337611680316519769721150832949421654918725712524946364303123205427841638239377812968499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G009082P01AtanShifted.lo) = q11EdgeS000G009082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G009082P01AtanValue_exact : atanI q11EdgeS000G009082P01AtanArgument = q11EdgeS000G009082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G009082P01AtanArgument q11EdgeS000G009082P01AtanMagnitude q11EdgeS000G009082P01AtanPositive q11EdgeS000G009082P01AtanValue
    q11EdgeS000G009082P01AtanMagnitude_exact q11EdgeS000G009082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P01AtanArgument = N3.frac (181372510287710664001) (1489836787500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1489836787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1489836787499999999 rfl
  have hInt7 : (0 : Int) * 1489836787500000000 ≤ (181372510287710664001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 181372510287710664001 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G009082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G009082P01AtanPositive.lo = N3.frac (4608051375258434015088062641307739149935443245208248592575512171865124855911478469897221810932087448877135144647350114635280278783636938004257603530451161608764446867571780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce8ff27d6c5ce949
  have hBridge10 : q11EdgeS000G009082P01AtanPositive.hi = N3.frac (4608051375261116112794324198219239450201676917891116864453875759524948381711016761357326337611680316519769721150832949421654918725712524946364303123205427841638239377812968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_afe9e400f52fa72c
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1718077380191 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4608051375258434015088062641307739149935443245208248592575512171865124855911478469897221810932087448877135144647350114635280278783636938004257603530451161608764446867571780557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1450263070287091328311736804024635714544047716493333098407810309098255480937388370118568532366992438355596878838253175289004518934548857982597943700895709120112748749737951232 rfl
  have hInt13 : (4608051375258434015088062641307739149935443245208248592575512171865124855911478469897221810932087448877135144647350114635280278783636938004257603530451161608764446867571780557 : Int) * 1099511627776 < ((1718077380191 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1498734528366542882383145793847348361687925102786863970437686884419551456243582936375769493809414616821636934892265692683199307487639292619145726804373129279887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G009082P01AtanPositive.lo) = N3.frac (1718077380191) 1099511627776 := root129_rdn_cert (1718077380191 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1718077380193 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4608051375261116112794324198219239450201676917891116864453875759524948381711016761357326337611680316519769721150832949421654918725712524946364303123205427841638239377812968499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1450263086499377464992612526192003258635353538776809372582144524330327256297864956209404808903448451663177274349391895794235643258708251285133834071161956025878453218101428223 rfl
  have hInt17 : (4608051375261116112794324198219239450201676917891116864453875759524948381711016761357326337611680316519769721150832949421654918725712524946364303123205427841638239377812968499 : Int) * 1099511627776 ≤ (1718077380193 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1498734512154256745702270071679980817596619280503387696263352669187479680883106350284933217272958603514056539381126972177968183163479899316609836434106882374121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G009082P01AtanPositive.hi) = N3.frac (1718077380193) 1099511627776 := root129_rup_cert (1718077380193 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G009082P01AtanValue.lo = N3.frac (1718077380191) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G009082P01AtanValue.hi = N3.frac (1718077380193) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1718077380191 : Int) * 1099511627776 = (1718077380191 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G009082P01AtanPositive.lo) = q11EdgeS000G009082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1718077380193 : Int) * 1099511627776 = (1718077380193 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G009082P01AtanPositive.hi) = q11EdgeS000G009082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G009082P01 : EV := ⟨⟨((-621940006783 : Rat) / 1099511627776), ((-155485001695 : Rat) / 274877906944)⟩, ⟨((1558430468369 : Rat) / 2199023255552), ((1558430468371 : Rat) / 2199023255552)⟩, ⟨((1718077380191 : Rat) / 1099511627776), ((1718077380193 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G009082P01AtU_exact : edge q11EdgeS000G009082P01U q11EdgeS000G009082Y = q11EdgeS000G009082P01 := by
  refine q11Edge082_exact q11EdgeS000G009082P01U q11EdgeS000G009082Y q11EdgeS000G009082P01LogArgument q11EdgeS000G009082P01AtanArgument q11EdgeS000G009082P01LogValue q11EdgeS000G009082P01AtanValue q11EdgeS000G009082P01
    q11EdgeS000G009082P01LogArgument_exact q11EdgeS000G009082P01AtanArgument_exact q11EdgeS000G009082P01LogValue_exact q11EdgeS000G009082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G009082P01U = N3.frac (1269607572013974648007) (625033183522515902500) := rfl
  have hBridge5 : q11EdgeS000G009082Y = N3.frac (4171543005000000) (250013273409006361) := rfl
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
  have hInt17 : 0 < (625033183522515902500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625033183522515902499 rfl
  have hInt18 : (0 : Int) * 625033183522515902500 ≤ (1269607572013974648007 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1269607572013974648007 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G009082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250013273409006361 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250013273409006360 rfl
  have hInt22 : (0 : Int) * 250013273409006361 ≤ (4171543005000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4171543005000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G009082P01LogValue.lo = N3.frac (1558430468369) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G009082P01LogValue.hi = N3.frac (1558430468371) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1558430468369 : Int) * (2199023255552 : Int) = (1558430468369 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P01LogValue.lo) = N3.frac (1558430468369) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1558430468371 : Int) * (2199023255552 : Int) = (1558430468371 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P01LogValue.hi) = N3.frac (1558430468371) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G009082P01AtanValue.lo = N3.frac (1718077380191) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G009082P01AtanValue.hi = N3.frac (1718077380193) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1558430468369 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-640592787183 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P01LogValue.lo) - (1 : Rat)) = N3.frac (-640592787183) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (625033183522515902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1374462506057713603009241415680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1269607572013974648007 : Int) * (-640592787183 : Int) * (1374462506057713603009241415680000 : Int) = (-813301453185073408392705486094281 : Int) * 625033183522515902500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G009082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P01LogValue.lo) - (1 : Rat))) = N3.frac (-813301453185073408392705486094281) (1374462506057713603009241415680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4295195331430355009403879424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4171543005000000 : Int) * (1718077380191 : Int) * (4295195331430355009403879424 : Int) = (111984901209132681468046875 : Int) * 250013273409006361 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G009082Y * q11EdgeS000G009082P01AtanValue.lo) = N3.frac (111984901209132681468046875) (4295195331430355009403879424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1374462506057713603009241415680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4295195331430355009403879424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1374462506057713603009241415680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-813301453185073408392705486094281 : Int) * 4295195331430355009403879424 + (111984901209132681468046875 : Int) * 1374462506057713603009241415680000) * (1374462506057713603009241415680000 : Int) = (-777466284798150950322930486094281 : Int) * 1374462506057713603009241415680000 * 4295195331430355009403879424 := rfl
  have hBridge57 : ((q11EdgeS000G009082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082P01AtanValue.lo)) = N3.frac (-777466284798150950322930486094281) (1374462506057713603009241415680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1558430468371 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-640592787181 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P01LogValue.hi) - (1 : Rat)) = N3.frac (-640592787181) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (625033183522515902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1374462506057713603009241415680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1269607572013974648007 : Int) * (-640592787181 : Int) * (1374462506057713603009241415680000 : Int) = (-813301453182534193248677536798267 : Int) * 625033183522515902500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G009082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P01LogValue.hi) - (1 : Rat))) = N3.frac (-813301453182534193248677536798267) (1374462506057713603009241415680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250013273409006361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4295195331430355009403879424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4171543005000000 : Int) * (1718077380193 : Int) * (4295195331430355009403879424 : Int) = (111984901209263042186953125 : Int) * 250013273409006361 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G009082Y * q11EdgeS000G009082P01AtanValue.hi) = N3.frac (111984901209263042186953125) (4295195331430355009403879424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1374462506057713603009241415680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4295195331430355009403879424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1374462506057713603009241415680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-813301453182534193248677536798267 : Int) * 4295195331430355009403879424 + (111984901209263042186953125 : Int) * 1374462506057713603009241415680000) * (1374462506057713603009241415680000 : Int) = (-777466284795570019748852536798267 : Int) * 1374462506057713603009241415680000 * 4295195331430355009403879424 := rfl
  have hBridge77 : ((q11EdgeS000G009082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082P01AtanValue.hi)) = N3.frac (-777466284795570019748852536798267) (1374462506057713603009241415680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1374462506057713603009241415680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-621940006783 : Int) * 1374462506057713603009241415680000 ≤ (-777466284798150950322930486094281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1139421860512363655685887643090944 rfl
  have hInt80 : (-777466284798150950322930486094281 : Int) * 1099511627776 < ((-621940006783 : Int)+1) * 1374462506057713603009241415680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 235040645545349947323353772589055 rfl
  have hBridge81 : (rdn ((q11EdgeS000G009082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082P01AtanValue.lo))) = N3.frac (-621940006783) 1099511627776 := root129_rdn_cert (-621940006783 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1374462506057713603009241415680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-621940006780 : Int)-1) * 1374462506057713603009241415680000 < (-777466284795570019748852536798267 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1228260025078228630435751220215807 rfl
  have hInt84 : (-777466284795570019748852536798267 : Int) * 1099511627776 ≤ (-621940006780 : Int) * 1374462506057713603009241415680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 146202480979484972573490195464192 rfl
  have hBridge85 : (rup ((q11EdgeS000G009082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082P01AtanValue.hi))) = N3.frac (-621940006780) 1099511627776 := root129_rup_cert (-621940006780 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G009082P01.g.lo = N3.frac (-621940006783) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-621940006783 : Int) * 1099511627776 = (-621940006783 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G009082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082P01AtanValue.lo))) = q11EdgeS000G009082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G009082P01.g.hi = N3.frac (-155485001695) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-621940006780 : Int) * 274877906944 = (-155485001695 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G009082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G009082Y * q11EdgeS000G009082P01AtanValue.hi))) = q11EdgeS000G009082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G009082P01.l.lo = N3.frac (1558430468369) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1558430468369 : Int) * 2199023255552 = (1558430468369 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P01LogValue.lo) = q11EdgeS000G009082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G009082P01.l.hi = N3.frac (1558430468371) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1558430468371 : Int) * 2199023255552 = (1558430468371 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G009082P01LogValue.hi) = q11EdgeS000G009082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G009082P01.a.lo = N3.frac (1718077380191) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1718077380191 : Int) * 1099511627776 = (1718077380191 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G009082P01AtanValue.lo = q11EdgeS000G009082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G009082P01.a.hi = N3.frac (1718077380193) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1718077380193 : Int) * 1099511627776 = (1718077380193 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G009082P01AtanValue.hi = q11EdgeS000G009082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G009082P01_exact : edge (q11EdgeS000G009082X - pinnedEdge 1) q11EdgeS000G009082Y = q11EdgeS000G009082P01 := by
  rw [q11EdgeS000G009082P01U_exact]
  exact q11EdgeS000G009082P01AtU_exact

end Li2Lean.P0.Q11Data
end
