/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G024.Coordinates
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
def q11EdgeS004G024082P05U : Rat := ((3373323079276216878037 : Rat) / 2943988412723159502500)
def q11EdgeS004G024082P05LogArgument : Rat := ((17200107685081379647710001395558506932973369 : Rat) / 8667067774248228135298329726056047506250000)
def q11EdgeS004G024082P05AtanArgument : Rat := ((3373323079276216878037 : Rat) / 2412633226975000000000)
theorem q11EdgeS004G024082P05U_exact : q11EdgeS004G024082X - pinnedEdge 5 = q11EdgeS004G024082P05U := by
  have hBridge1 : q11EdgeS004G024082X = N3.frac (11898625880817962885449) (5887976825446319005000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2943988412723159502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11898625880817962885449 : Int) * 32 - (28 : Int) * 5887976825446319005000) * (2943988412723159502500 : Int) = (3373323079276216878037 : Int) * 5887976825446319005000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G024082X - pinnedEdge 5) = N3.frac (3373323079276216878037) (2943988412723159502500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G024082P05U = N3.frac (3373323079276216878037) (2943988412723159502500) := rfl
  have hInt9 : (2943988412723159502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2943988412723159502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3373323079276216878037 : Int) * 2943988412723159502500 = (3373323079276216878037 : Int) * 2943988412723159502500 := rfl
  have hBridge12 : (q11EdgeS004G024082X - pinnedEdge 5) = q11EdgeS004G024082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G024082P05LogArgument_exact : q11EdgeS004G024082P05U ^ 2 + q11EdgeS004G024082Y ^ 2 = q11EdgeS004G024082P05LogArgument := by
  have hBridge1 : q11EdgeS004G024082P05U = N3.frac (3373323079276216878037) (2943988412723159502500) := rfl
  have hInt2 : (2943988412723159502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2943988412723159502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (8667067774248228135298329726056047506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3373323079276216878037 : Int) * (3373323079276216878037 : Int) * (8667067774248228135298329726056047506250000 : Int) = (11379308597177577780059376395558506932973369 : Int) * 2943988412723159502500 * 2943988412723159502500 := rfl
  have hBridge6 : (q11EdgeS004G024082P05U * q11EdgeS004G024082P05U) = N3.frac (11379308597177577780059376395558506932973369) (8667067774248228135298329726056047506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P05U ^ 2) = (q11EdgeS004G024082P05U * q11EdgeS004G024082P05U) := pow_two q11EdgeS004G024082P05U
  have hBridge8 : (q11EdgeS004G024082P05U ^ 2) = N3.frac (11379308597177577780059376395558506932973369) (8667067774248228135298329726056047506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082Y = N3.frac (965053290790000000) (1177595365089263801) := rfl
  have hInt10 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1386730843879716501647732756168967601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (965053290790000000 : Int) * (965053290790000000 : Int) * (1386730843879716501647732756168967601 : Int) = (931327854064608298824100000000000000 : Int) * 1177595365089263801 * 1177595365089263801 := rfl
  have hBridge14 : (q11EdgeS004G024082Y * q11EdgeS004G024082Y) = N3.frac (931327854064608298824100000000000000) (1386730843879716501647732756168967601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G024082Y ^ 2) = (q11EdgeS004G024082Y * q11EdgeS004G024082Y) := pow_two q11EdgeS004G024082Y
  have hBridge16 : (q11EdgeS004G024082Y ^ 2) = N3.frac (931327854064608298824100000000000000) (1386730843879716501647732756168967601) := hBridge15.trans hBridge14
  have hInt17 : (8667067774248228135298329726056047506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1386730843879716501647732756168967601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8667067774248228135298329726056047506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((11379308597177577780059376395558506932973369 : Int) * 1386730843879716501647732756168967601 + (931327854064608298824100000000000000 : Int) * 8667067774248228135298329726056047506250000) * (8667067774248228135298329726056047506250000 : Int) = (17200107685081379647710001395558506932973369 : Int) * 8667067774248228135298329726056047506250000 * 1386730843879716501647732756168967601 := rfl
  have hBridge21 : ((q11EdgeS004G024082P05U ^ 2) + (q11EdgeS004G024082Y ^ 2)) = N3.frac (17200107685081379647710001395558506932973369) (8667067774248228135298329726056047506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G024082P05LogArgument = N3.frac (17200107685081379647710001395558506932973369) (8667067774248228135298329726056047506250000) := rfl
  have hInt23 : (8667067774248228135298329726056047506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8667067774248228135298329726056047506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17200107685081379647710001395558506932973369 : Int) * 8667067774248228135298329726056047506250000 = (17200107685081379647710001395558506932973369 : Int) * 8667067774248228135298329726056047506250000 := rfl
  have hBridge26 : ((q11EdgeS004G024082P05U ^ 2) + (q11EdgeS004G024082Y ^ 2)) = q11EdgeS004G024082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G024082P05AtanArgument_exact : q11EdgeS004G024082P05U / q11EdgeS004G024082Y = q11EdgeS004G024082P05AtanArgument := by
  have hBridge1 : q11EdgeS004G024082P05U = N3.frac (3373323079276216878037) (2943988412723159502500) := rfl
  have hBridge2 : q11EdgeS004G024082Y = N3.frac (965053290790000000) (1177595365089263801) := rfl
  have hInt3 : (2943988412723159502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2412633226975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (965053290790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3373323079276216878037 : Int) * 1177595365089263801 * (2412633226975000000000 : Int) = (3373323079276216878037 : Int) * 2943988412723159502500 * (965053290790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G024082P05U / q11EdgeS004G024082Y) = N3.frac (3373323079276216878037) (2412633226975000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G024082P05AtanArgument = N3.frac (3373323079276216878037) (2412633226975000000000) := rfl
  have hInt10 : (2412633226975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2412633226975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3373323079276216878037 : Int) * 2412633226975000000000 = (3373323079276216878037 : Int) * 2412633226975000000000 := rfl
  have hBridge13 : (q11EdgeS004G024082P05U / q11EdgeS004G024082Y) = q11EdgeS004G024082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G024082P05LogK : Int := 1
def q11EdgeS004G024082P05LogDown : Rat := ((1091010183105 : Rat) / 1099511627776)
def q11EdgeS004G024082P05LogUp : Rat := ((545505091553 : Rat) / 549755813888)
def q11EdgeS004G024082P05LogY : Rat := ((-8501444671 : Rat) / 2190521810881)
theorem q11EdgeS004G024082P05LogK_exact : logRed q11EdgeS004G024082P05LogArgument = q11EdgeS004G024082P05LogK := by
  have hBridge1 : q11EdgeS004G024082P05LogArgument = N3.frac (17200107685081379647710001395558506932973369) (8667067774248228135298329726056047506250000) := rfl
  have hInt2 : (8667067774248228135298329726056047506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2013585690230680631257117861037275408806729 : Int) * 17200107685081379647710001395558506932973369 + (-3996033215294745930868530574030305765828836 : Int) * 8667067774248228135298329726056047506250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G024082P05LogArgument.num = (17200107685081379647710001395558506932973369 : Int) ∧ q11EdgeS004G024082P05LogArgument.den = (8667067774248228135298329726056047506250000 : Nat) := N3.canonical hInt2 (2013585690230680631257117861037275408806729) (-3996033215294745930868530574030305765828836) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 17200107685081379647710001395558506932973369 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (17200107685081379647710001395558506932973369 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 17200107685081379647710001395558506932973369 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 8667067774248228135298329726056047506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (8667067774248228135298329726056047506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 8667067774248228135298329726056047506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (8667067774248228135298329726056047506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (17334135548496456270596659452112095012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17200107685081379647710001395558506932973369 : Int) * 1 * (17334135548496456270596659452112095012500000 : Int) = (17200107685081379647710001395558506932973369 : Int) * 8667067774248228135298329726056047506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G024082P05LogArgument / pow2z (1 : Int)) = N3.frac (17200107685081379647710001395558506932973369) (17334135548496456270596659452112095012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (17334135548496456270596659452112095012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17334135548496456270596659452112095012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (17200107685081379647710001395558506932973369 : Int) * 3 ≤ (4 : Int) * 17334135548496456270596659452112095012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17736219138741686139256633621772859251079893 rfl
  have hBridge42 : (q11EdgeS004G024082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (17334135548496456270596659452112095012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17334135548496456270596659452112095012499999 rfl
  have hInt45 : (2 : Int) * 17334135548496456270596659452112095012500000 ≤ (17200107685081379647710001395558506932973369 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16932051958251226401936685282451330773920107 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G024082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G024082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G024082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 17200107685081379647710001395558506932973369 : Int) - (Nat.log2 8667067774248228135298329726056047506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G024082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G024082P05LogDown_exact : rdn (q11EdgeS004G024082P05LogArgument / pow2z q11EdgeS004G024082P05LogK) = q11EdgeS004G024082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G024082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G024082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G024082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P05LogArgument = N3.frac (17200107685081379647710001395558506932973369) (8667067774248228135298329726056047506250000) := rfl
  have hInt10 : (8667067774248228135298329726056047506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (17334135548496456270596659452112095012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17200107685081379647710001395558506932973369 : Int) * 1 * (17334135548496456270596659452112095012500000 : Int) = (17200107685081379647710001395558506932973369 : Int) * 8667067774248228135298329726056047506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P05LogArgument / pow2z q11EdgeS004G024082P05LogK) = N3.frac (17200107685081379647710001395558506932973369) (17334135548496456270596659452112095012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (17334135548496456270596659452112095012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1091010183105 : Int) * 17334135548496456270596659452112095012500000 ≤ (17200107685081379647710001395558506932973369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14306564254174208775619855944948013036197344 rfl
  have hInt18 : (17200107685081379647710001395558506932973369 : Int) * 1099511627776 < ((1091010183105 : Int)+1) * 17334135548496456270596659452112095012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3027571294322247494976803507164081976302655 rfl
  have hBridge19 : (rdn (q11EdgeS004G024082P05LogArgument / pow2z q11EdgeS004G024082P05LogK)) = N3.frac (1091010183105) 1099511627776 := root129_rdn_cert (1091010183105 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G024082P05LogDown = N3.frac (1091010183105) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1091010183105 : Int) * 1099511627776 = (1091010183105 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G024082P05LogArgument / pow2z q11EdgeS004G024082P05LogK)) = q11EdgeS004G024082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G024082P05LogUp_exact : rup (q11EdgeS004G024082P05LogArgument / pow2z q11EdgeS004G024082P05LogK) = q11EdgeS004G024082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G024082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G024082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G024082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P05LogArgument = N3.frac (17200107685081379647710001395558506932973369) (8667067774248228135298329726056047506250000) := rfl
  have hInt10 : (8667067774248228135298329726056047506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (17334135548496456270596659452112095012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17200107685081379647710001395558506932973369 : Int) * 1 * (17334135548496456270596659452112095012500000 : Int) = (17200107685081379647710001395558506932973369 : Int) * 8667067774248228135298329726056047506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P05LogArgument / pow2z q11EdgeS004G024082P05LogK) = N3.frac (17200107685081379647710001395558506932973369) (17334135548496456270596659452112095012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (17334135548496456270596659452112095012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1091010183106 : Int)-1) * 17334135548496456270596659452112095012500000 < (17200107685081379647710001395558506932973369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14306564254174208775619855944948013036197343 rfl
  have hInt18 : (17200107685081379647710001395558506932973369 : Int) * 1099511627776 ≤ (1091010183106 : Int) * 17334135548496456270596659452112095012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3027571294322247494976803507164081976302656 rfl
  have hBridge19 : (rup (q11EdgeS004G024082P05LogArgument / pow2z q11EdgeS004G024082P05LogK)) = N3.frac (1091010183106) 1099511627776 := root129_rup_cert (1091010183106 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G024082P05LogUp = N3.frac (545505091553) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1091010183106 : Int) * 549755813888 = (545505091553 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G024082P05LogArgument / pow2z q11EdgeS004G024082P05LogK)) = q11EdgeS004G024082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G024082P05LogY_exact : logCoordinate q11EdgeS004G024082P05LogDown = q11EdgeS004G024082P05LogY := by
  have hBridge1 : q11EdgeS004G024082P05LogDown = N3.frac (1091010183105) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1091010183105 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-8501444671 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G024082P05LogDown - (1 : Rat)) = N3.frac (-8501444671) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1091010183105 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2190521810881 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G024082P05LogDown + (1 : Rat)) = N3.frac (2190521810881) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2190521810881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2190521810881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-8501444671 : Int) * 1099511627776 * (2190521810881 : Int) = (-8501444671 : Int) * 1099511627776 * (2190521810881 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G024082P05LogDown - (1 : Rat)) / (q11EdgeS004G024082P05LogDown + (1 : Rat))) = N3.frac (-8501444671) (2190521810881) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G024082P05LogDown = ((q11EdgeS004G024082P05LogDown - (1 : Rat)) / (q11EdgeS004G024082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G024082P05LogDown = N3.frac (-8501444671) (2190521810881) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G024082P05LogY = N3.frac (-8501444671) (2190521810881) := rfl
  have hInt23 : (2190521810881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2190521810881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-8501444671 : Int) * 2190521810881 = (-8501444671 : Int) * 2190521810881 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G024082P05LogDown = q11EdgeS004G024082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G024082P05LogH0 : Rat := ((8814166238731568055792540429464434137801182046149364076531316127805817332512351092482418037754874969662590574380185881361140588 : Rat) / 8814121984782800944245896393267366017197246655094849708967453444004286137002591173151577217000119238067006990121118964060915465)
def q11EdgeS004G024082P05LogH1 : Rat := ((612303248228491473851490370213299501331952938581358812308263930593349088443415785343933912998040274403 : Rat) / 1836893143843408273529901466418594539155290163423191610100152720098334814690151902295648023352668765065)
def q11EdgeS004G024082P05LogH2 : Rat := ((76563785482158002183410864018996648686059735491807364242167532198667796543328 : Rat) / 382814808749446552332176950810238787200679779908258505139038086242140535238665)
def q11EdgeS004G024082P05LogH3 : Rat := ((2279452830050733033355872336537738567026839014846959 : Rat) / 15955982882188623942245489188098421196529707593379253)
def q11EdgeS004G024082P05LogH4 : Rat := ((52782894314452577498641940 : Rat) / 475040194590592177469619939)
def q11EdgeS004G024082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G024082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G024082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G024082P05LogP1 : Rat := ((72274561494074298241 : Rat) / 4798385803945375529996161)
def q11EdgeS004G024082P05LogP2 : Rat := ((5223612239160727257612106584336615694081 : Rat) / 23024506323504507853168094066520088306680674737921)
def q11EdgeS004G024082P05LogP3 : Rat := ((377534284000421122331083890280040361557223455014977212411521 : Rat) / 110480464285554560557626825630660544646660831142354546937673329362811121281)
def q11EdgeS004G024082P05LogP4 : Rat := ((27286124825109746861032844988365971344840784195651818952996729984109633378434561 : Rat) / 530127891441099068839798403006809390809607550771483870158774233794613222132799971802495822035402241)
def q11EdgeS004G024082P05LogP5 : Rat := ((1972092706607381705884703914289156122365598394122998791022114386814103459164034956160566709215907201 : Rat) / 2543758148566464918974284673381635214198339582999956625964633028572665551804499617071162255988490400596538813887768820796801)
def q11EdgeS004G024082P05LogP6 : Rat := ((142532135595710632235484512265636932312916528951416469041011224911516092896870243753200375890819543741729818688253533441 : Rat) / 12205932988751696776986827924304305183379274685268238734455731863997161614801182607426432228664693661065393169960654527754251763187938623176491080961)
theorem q11EdgeS004G024082P05LogH6_exact : hsum (q11EdgeS004G024082P05LogY ^ 2) 6 0 = q11EdgeS004G024082P05LogH6 := by
  have hBridge1 : q11EdgeS004G024082P05LogY = N3.frac (-8501444671) (2190521810881) := rfl
  have hInt2 : (2190521810881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2190521810881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4798385803945375529996161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8501444671 : Int) * (-8501444671 : Int) * (4798385803945375529996161 : Int) = (72274561494074298241 : Int) * 2190521810881 * 2190521810881 := rfl
  have hBridge6 : (q11EdgeS004G024082P05LogY * q11EdgeS004G024082P05LogY) = N3.frac (72274561494074298241) (4798385803945375529996161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P05LogY ^ 2) = (q11EdgeS004G024082P05LogY * q11EdgeS004G024082P05LogY) := pow_two q11EdgeS004G024082P05LogY
  have hBridge8 : (q11EdgeS004G024082P05LogY ^ 2) = N3.frac (72274561494074298241) (4798385803945375529996161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G024082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G024082P05LogH5_exact : hsum (q11EdgeS004G024082P05LogY ^ 2) 5 1 = q11EdgeS004G024082P05LogH5 := by
  have hBridge1 : q11EdgeS004G024082P05LogY = N3.frac (-8501444671) (2190521810881) := rfl
  have hInt2 : (2190521810881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2190521810881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4798385803945375529996161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8501444671 : Int) * (-8501444671 : Int) * (4798385803945375529996161 : Int) = (72274561494074298241 : Int) * 2190521810881 * 2190521810881 := rfl
  have hBridge6 : (q11EdgeS004G024082P05LogY * q11EdgeS004G024082P05LogY) = N3.frac (72274561494074298241) (4798385803945375529996161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P05LogY ^ 2) = (q11EdgeS004G024082P05LogY * q11EdgeS004G024082P05LogY) := pow_two q11EdgeS004G024082P05LogY
  have hBridge8 : (q11EdgeS004G024082P05LogY ^ 2) = N3.frac (72274561494074298241) (4798385803945375529996161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4798385803945375529996161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (72274561494074298241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4798385803945375529996161 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G024082P05LogY ^ 2) * q11EdgeS004G024082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G024082P05LogY ^ 2) * q11EdgeS004G024082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G024082P05LogY ^ 2) * q11EdgeS004G024082P05LogH6)) = q11EdgeS004G024082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082P05LogY ^ 2) 5 0 q11EdgeS004G024082P05LogH6 q11EdgeS004G024082P05LogH5 q11EdgeS004G024082P05LogH6_exact hBridge32
theorem q11EdgeS004G024082P05LogH4_exact : hsum (q11EdgeS004G024082P05LogY ^ 2) 4 2 = q11EdgeS004G024082P05LogH4 := by
  have hBridge1 : q11EdgeS004G024082P05LogY = N3.frac (-8501444671) (2190521810881) := rfl
  have hInt2 : (2190521810881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2190521810881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4798385803945375529996161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8501444671 : Int) * (-8501444671 : Int) * (4798385803945375529996161 : Int) = (72274561494074298241 : Int) * 2190521810881 * 2190521810881 := rfl
  have hBridge6 : (q11EdgeS004G024082P05LogY * q11EdgeS004G024082P05LogY) = N3.frac (72274561494074298241) (4798385803945375529996161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P05LogY ^ 2) = (q11EdgeS004G024082P05LogY * q11EdgeS004G024082P05LogY) := pow_two q11EdgeS004G024082P05LogY
  have hBridge8 : (q11EdgeS004G024082P05LogY ^ 2) = N3.frac (72274561494074298241) (4798385803945375529996161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P05LogH4 = N3.frac (52782894314452577498641940) (475040194590592177469619939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4798385803945375529996161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52782243843399130829957771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (72274561494074298241 : Int) * (1 : Int) * (52782243843399130829957771 : Int) = (72274561494074298241 : Int) * 4798385803945375529996161 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G024082P05LogY ^ 2) * q11EdgeS004G024082P05LogH5) = N3.frac (72274561494074298241) (52782243843399130829957771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52782243843399130829957771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (475040194590592177469619939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52782243843399130829957771 + (72274561494074298241 : Int) * 9) * (475040194590592177469619939 : Int) = (52782894314452577498641940 : Int) * 9 * 52782243843399130829957771 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G024082P05LogY ^ 2) * q11EdgeS004G024082P05LogH5)) = N3.frac (52782894314452577498641940) (475040194590592177469619939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (475040194590592177469619939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (475040194590592177469619939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52782894314452577498641940 : Int) * 475040194590592177469619939 = (52782894314452577498641940 : Int) * 475040194590592177469619939 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G024082P05LogY ^ 2) * q11EdgeS004G024082P05LogH5)) = q11EdgeS004G024082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082P05LogY ^ 2) 4 1 q11EdgeS004G024082P05LogH5 q11EdgeS004G024082P05LogH4 q11EdgeS004G024082P05LogH5_exact hBridge32
theorem q11EdgeS004G024082P05LogH3_exact : hsum (q11EdgeS004G024082P05LogY ^ 2) 3 3 = q11EdgeS004G024082P05LogH3 := by
  have hBridge1 : q11EdgeS004G024082P05LogY = N3.frac (-8501444671) (2190521810881) := rfl
  have hInt2 : (2190521810881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2190521810881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4798385803945375529996161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8501444671 : Int) * (-8501444671 : Int) * (4798385803945375529996161 : Int) = (72274561494074298241 : Int) * 2190521810881 * 2190521810881 := rfl
  have hBridge6 : (q11EdgeS004G024082P05LogY * q11EdgeS004G024082P05LogY) = N3.frac (72274561494074298241) (4798385803945375529996161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P05LogY ^ 2) = (q11EdgeS004G024082P05LogY * q11EdgeS004G024082P05LogY) := pow_two q11EdgeS004G024082P05LogY
  have hBridge8 : (q11EdgeS004G024082P05LogY ^ 2) = N3.frac (72274561494074298241) (4798385803945375529996161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P05LogH3 = N3.frac (2279452830050733033355872336537738567026839014846959) (15955982882188623942245489188098421196529707593379253) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082P05LogH4 = N3.frac (52782894314452577498641940) (475040194590592177469619939) := rfl
  have hInt19 : (4798385803945375529996161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (475040194590592177469619939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2279426126026946277463641312585488742361386799054179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (72274561494074298241 : Int) * (52782894314452577498641940 : Int) * (2279426126026946277463641312585488742361386799054179 : Int) = (3814860540965127461574850321403523636030827540 : Int) * 4798385803945375529996161 * 475040194590592177469619939 := rfl
  have hBridge23 : ((q11EdgeS004G024082P05LogY ^ 2) * q11EdgeS004G024082P05LogH4) = N3.frac (3814860540965127461574850321403523636030827540) (2279426126026946277463641312585488742361386799054179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2279426126026946277463641312585488742361386799054179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15955982882188623942245489188098421196529707593379253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2279426126026946277463641312585488742361386799054179 + (3814860540965127461574850321403523636030827540 : Int) * 7) * (15955982882188623942245489188098421196529707593379253 : Int) = (2279452830050733033355872336537738567026839014846959 : Int) * 7 * 2279426126026946277463641312585488742361386799054179 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G024082P05LogY ^ 2) * q11EdgeS004G024082P05LogH4)) = N3.frac (2279452830050733033355872336537738567026839014846959) (15955982882188623942245489188098421196529707593379253) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15955982882188623942245489188098421196529707593379253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15955982882188623942245489188098421196529707593379253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2279452830050733033355872336537738567026839014846959 : Int) * 15955982882188623942245489188098421196529707593379253 = (2279452830050733033355872336537738567026839014846959 : Int) * 15955982882188623942245489188098421196529707593379253 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G024082P05LogY ^ 2) * q11EdgeS004G024082P05LogH4)) = q11EdgeS004G024082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082P05LogY ^ 2) 3 2 q11EdgeS004G024082P05LogH4 q11EdgeS004G024082P05LogH3 q11EdgeS004G024082P05LogH4_exact hBridge32
theorem q11EdgeS004G024082P05LogH2_exact : hsum (q11EdgeS004G024082P05LogY ^ 2) 2 4 = q11EdgeS004G024082P05LogH2 := by
  have hBridge1 : q11EdgeS004G024082P05LogY = N3.frac (-8501444671) (2190521810881) := rfl
  have hInt2 : (2190521810881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2190521810881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4798385803945375529996161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8501444671 : Int) * (-8501444671 : Int) * (4798385803945375529996161 : Int) = (72274561494074298241 : Int) * 2190521810881 * 2190521810881 := rfl
  have hBridge6 : (q11EdgeS004G024082P05LogY * q11EdgeS004G024082P05LogY) = N3.frac (72274561494074298241) (4798385803945375529996161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P05LogY ^ 2) = (q11EdgeS004G024082P05LogY * q11EdgeS004G024082P05LogY) := pow_two q11EdgeS004G024082P05LogY
  have hBridge8 : (q11EdgeS004G024082P05LogY ^ 2) = N3.frac (72274561494074298241) (4798385803945375529996161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P05LogH2 = N3.frac (76563785482158002183410864018996648686059735491807364242167532198667796543328) (382814808749446552332176950810238787200679779908258505139038086242140535238665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082P05LogH3 = N3.frac (2279452830050733033355872336537738567026839014846959) (15955982882188623942245489188098421196529707593379253) := rfl
  have hInt19 : (4798385803945375529996161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15955982882188623942245489188098421196529707593379253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (76562961749889310466435390162047757440135955981651701027807617248428107047733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (72274561494074298241 : Int) * (2279452830050733033355872336537738567026839014846959 : Int) * (76562961749889310466435390162047757440135955981651701027807617248428107047733 : Int) = (164746453738343395094771389778249184755902031132642871982990047937899119 : Int) * 4798385803945375529996161 * 15955982882188623942245489188098421196529707593379253 := rfl
  have hBridge23 : ((q11EdgeS004G024082P05LogY ^ 2) * q11EdgeS004G024082P05LogH3) = N3.frac (164746453738343395094771389778249184755902031132642871982990047937899119) (76562961749889310466435390162047757440135955981651701027807617248428107047733) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (76562961749889310466435390162047757440135955981651701027807617248428107047733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (382814808749446552332176950810238787200679779908258505139038086242140535238665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 76562961749889310466435390162047757440135955981651701027807617248428107047733 + (164746453738343395094771389778249184755902031132642871982990047937899119 : Int) * 5) * (382814808749446552332176950810238787200679779908258505139038086242140535238665 : Int) = (76563785482158002183410864018996648686059735491807364242167532198667796543328 : Int) * 5 * 76562961749889310466435390162047757440135955981651701027807617248428107047733 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G024082P05LogY ^ 2) * q11EdgeS004G024082P05LogH3)) = N3.frac (76563785482158002183410864018996648686059735491807364242167532198667796543328) (382814808749446552332176950810238787200679779908258505139038086242140535238665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (382814808749446552332176950810238787200679779908258505139038086242140535238665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (382814808749446552332176950810238787200679779908258505139038086242140535238665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (76563785482158002183410864018996648686059735491807364242167532198667796543328 : Int) * 382814808749446552332176950810238787200679779908258505139038086242140535238665 = (76563785482158002183410864018996648686059735491807364242167532198667796543328 : Int) * 382814808749446552332176950810238787200679779908258505139038086242140535238665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G024082P05LogY ^ 2) * q11EdgeS004G024082P05LogH3)) = q11EdgeS004G024082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082P05LogY ^ 2) 2 3 q11EdgeS004G024082P05LogH3 q11EdgeS004G024082P05LogH2 q11EdgeS004G024082P05LogH3_exact hBridge32
theorem q11EdgeS004G024082P05LogH1_exact : hsum (q11EdgeS004G024082P05LogY ^ 2) 1 5 = q11EdgeS004G024082P05LogH1 := by
  have hBridge1 : q11EdgeS004G024082P05LogY = N3.frac (-8501444671) (2190521810881) := rfl
  have hInt2 : (2190521810881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2190521810881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4798385803945375529996161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8501444671 : Int) * (-8501444671 : Int) * (4798385803945375529996161 : Int) = (72274561494074298241 : Int) * 2190521810881 * 2190521810881 := rfl
  have hBridge6 : (q11EdgeS004G024082P05LogY * q11EdgeS004G024082P05LogY) = N3.frac (72274561494074298241) (4798385803945375529996161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P05LogY ^ 2) = (q11EdgeS004G024082P05LogY * q11EdgeS004G024082P05LogY) := pow_two q11EdgeS004G024082P05LogY
  have hBridge8 : (q11EdgeS004G024082P05LogY ^ 2) = N3.frac (72274561494074298241) (4798385803945375529996161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P05LogH1 = N3.frac (612303248228491473851490370213299501331952938581358812308263930593349088443415785343933912998040274403) (1836893143843408273529901466418594539155290163423191610100152720098334814690151902295648023352668765065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082P05LogH2 = N3.frac (76563785482158002183410864018996648686059735491807364242167532198667796543328) (382814808749446552332176950810238787200679779908258505139038086242140535238665) := rfl
  have hInt19 : (4798385803945375529996161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (382814808749446552332176950810238787200679779908258505139038086242140535238665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1836893143843408273529901466418594539155290163423191610100152720098334814690151902295648023352668765065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (72274561494074298241 : Int) * (76563785482158002183410864018996648686059735491807364242167532198667796543328 : Int) * (1836893143843408273529901466418594539155290163423191610100152720098334814690151902295648023352668765065 : Int) = (5533614022049341523214740434654946856217440294942274879690560570816880031817912051238547150686048 : Int) * 4798385803945375529996161 * 382814808749446552332176950810238787200679779908258505139038086242140535238665 := rfl
  have hBridge23 : ((q11EdgeS004G024082P05LogY ^ 2) * q11EdgeS004G024082P05LogH2) = N3.frac (5533614022049341523214740434654946856217440294942274879690560570816880031817912051238547150686048) (1836893143843408273529901466418594539155290163423191610100152720098334814690151902295648023352668765065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1836893143843408273529901466418594539155290163423191610100152720098334814690151902295648023352668765065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1836893143843408273529901466418594539155290163423191610100152720098334814690151902295648023352668765065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1836893143843408273529901466418594539155290163423191610100152720098334814690151902295648023352668765065 + (5533614022049341523214740434654946856217440294942274879690560570816880031817912051238547150686048 : Int) * 3) * (1836893143843408273529901466418594539155290163423191610100152720098334814690151902295648023352668765065 : Int) = (612303248228491473851490370213299501331952938581358812308263930593349088443415785343933912998040274403 : Int) * 3 * 1836893143843408273529901466418594539155290163423191610100152720098334814690151902295648023352668765065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G024082P05LogY ^ 2) * q11EdgeS004G024082P05LogH2)) = N3.frac (612303248228491473851490370213299501331952938581358812308263930593349088443415785343933912998040274403) (1836893143843408273529901466418594539155290163423191610100152720098334814690151902295648023352668765065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1836893143843408273529901466418594539155290163423191610100152720098334814690151902295648023352668765065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1836893143843408273529901466418594539155290163423191610100152720098334814690151902295648023352668765065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (612303248228491473851490370213299501331952938581358812308263930593349088443415785343933912998040274403 : Int) * 1836893143843408273529901466418594539155290163423191610100152720098334814690151902295648023352668765065 = (612303248228491473851490370213299501331952938581358812308263930593349088443415785343933912998040274403 : Int) * 1836893143843408273529901466418594539155290163423191610100152720098334814690151902295648023352668765065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G024082P05LogY ^ 2) * q11EdgeS004G024082P05LogH2)) = q11EdgeS004G024082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082P05LogY ^ 2) 1 4 q11EdgeS004G024082P05LogH2 q11EdgeS004G024082P05LogH1 q11EdgeS004G024082P05LogH2_exact hBridge32
theorem q11EdgeS004G024082P05LogH0_exact : hsum (q11EdgeS004G024082P05LogY ^ 2) 0 6 = q11EdgeS004G024082P05LogH0 := by
  have hBridge1 : q11EdgeS004G024082P05LogY = N3.frac (-8501444671) (2190521810881) := rfl
  have hInt2 : (2190521810881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2190521810881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4798385803945375529996161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8501444671 : Int) * (-8501444671 : Int) * (4798385803945375529996161 : Int) = (72274561494074298241 : Int) * 2190521810881 * 2190521810881 := rfl
  have hBridge6 : (q11EdgeS004G024082P05LogY * q11EdgeS004G024082P05LogY) = N3.frac (72274561494074298241) (4798385803945375529996161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P05LogY ^ 2) = (q11EdgeS004G024082P05LogY * q11EdgeS004G024082P05LogY) := pow_two q11EdgeS004G024082P05LogY
  have hBridge8 : (q11EdgeS004G024082P05LogY ^ 2) = N3.frac (72274561494074298241) (4798385803945375529996161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P05LogH0 = N3.frac (8814166238731568055792540429464434137801182046149364076531316127805817332512351092482418037754874969662590574380185881361140588) (8814121984782800944245896393267366017197246655094849708967453444004286137002591173151577217000119238067006990121118964060915465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082P05LogH1 = N3.frac (612303248228491473851490370213299501331952938581358812308263930593349088443415785343933912998040274403) (1836893143843408273529901466418594539155290163423191610100152720098334814690151902295648023352668765065) := rfl
  have hInt19 : (4798385803945375529996161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1836893143843408273529901466418594539155290163423191610100152720098334814690151902295648023352668765065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8814121984782800944245896393267366017197246655094849708967453444004286137002591173151577217000119238067006990121118964060915465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (72274561494074298241 : Int) * (612303248228491473851490370213299501331952938581358812308263930593349088443415785343933912998040274403 : Int) * (8814121984782800944245896393267366017197246655094849708967453444004286137002591173151577217000119238067006990121118964060915465 : Int) = (44253948767111546644036197068120603935391054514367563862683801531195509759919330840820754755731595583584259066917300225123 : Int) * 4798385803945375529996161 * 1836893143843408273529901466418594539155290163423191610100152720098334814690151902295648023352668765065 := rfl
  have hBridge23 : ((q11EdgeS004G024082P05LogY ^ 2) * q11EdgeS004G024082P05LogH1) = N3.frac (44253948767111546644036197068120603935391054514367563862683801531195509759919330840820754755731595583584259066917300225123) (8814121984782800944245896393267366017197246655094849708967453444004286137002591173151577217000119238067006990121118964060915465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8814121984782800944245896393267366017197246655094849708967453444004286137002591173151577217000119238067006990121118964060915465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8814121984782800944245896393267366017197246655094849708967453444004286137002591173151577217000119238067006990121118964060915465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8814121984782800944245896393267366017197246655094849708967453444004286137002591173151577217000119238067006990121118964060915465 + (44253948767111546644036197068120603935391054514367563862683801531195509759919330840820754755731595583584259066917300225123 : Int) * 1) * (8814121984782800944245896393267366017197246655094849708967453444004286137002591173151577217000119238067006990121118964060915465 : Int) = (8814166238731568055792540429464434137801182046149364076531316127805817332512351092482418037754874969662590574380185881361140588 : Int) * 1 * 8814121984782800944245896393267366017197246655094849708967453444004286137002591173151577217000119238067006990121118964060915465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G024082P05LogY ^ 2) * q11EdgeS004G024082P05LogH1)) = N3.frac (8814166238731568055792540429464434137801182046149364076531316127805817332512351092482418037754874969662590574380185881361140588) (8814121984782800944245896393267366017197246655094849708967453444004286137002591173151577217000119238067006990121118964060915465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8814121984782800944245896393267366017197246655094849708967453444004286137002591173151577217000119238067006990121118964060915465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8814121984782800944245896393267366017197246655094849708967453444004286137002591173151577217000119238067006990121118964060915465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8814166238731568055792540429464434137801182046149364076531316127805817332512351092482418037754874969662590574380185881361140588 : Int) * 8814121984782800944245896393267366017197246655094849708967453444004286137002591173151577217000119238067006990121118964060915465 = (8814166238731568055792540429464434137801182046149364076531316127805817332512351092482418037754874969662590574380185881361140588 : Int) * 8814121984782800944245896393267366017197246655094849708967453444004286137002591173151577217000119238067006990121118964060915465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G024082P05LogY ^ 2) * q11EdgeS004G024082P05LogH1)) = q11EdgeS004G024082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082P05LogY ^ 2) 0 5 q11EdgeS004G024082P05LogH1 q11EdgeS004G024082P05LogH0 q11EdgeS004G024082P05LogH1_exact hBridge32
theorem q11EdgeS004G024082P05LogP0_exact : (q11EdgeS004G024082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G024082P05LogP0 := by
  have hBridge1 : q11EdgeS004G024082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G024082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G024082P05LogP1_exact : (q11EdgeS004G024082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G024082P05LogP1 := by
  have hBridge1 : q11EdgeS004G024082P05LogP1 = N3.frac (72274561494074298241) (4798385803945375529996161) := rfl
  have hBridge2 : q11EdgeS004G024082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G024082P05LogY = N3.frac (-8501444671) (2190521810881) := rfl
  have hInt4 : (2190521810881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2190521810881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4798385803945375529996161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8501444671 : Int) * (-8501444671 : Int) * (4798385803945375529996161 : Int) = (72274561494074298241 : Int) * 2190521810881 * 2190521810881 := rfl
  have hBridge8 : (q11EdgeS004G024082P05LogY * q11EdgeS004G024082P05LogY) = N3.frac (72274561494074298241) (4798385803945375529996161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P05LogY ^ 2) = (q11EdgeS004G024082P05LogY * q11EdgeS004G024082P05LogY) := pow_two q11EdgeS004G024082P05LogY
  have hBridge10 : (q11EdgeS004G024082P05LogY ^ 2) = N3.frac (72274561494074298241) (4798385803945375529996161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4798385803945375529996161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4798385803945375529996161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (72274561494074298241 : Int) * (4798385803945375529996161 : Int) = (72274561494074298241 : Int) * 1 * 4798385803945375529996161 := rfl
  have hBridge15 : (q11EdgeS004G024082P05LogP0 * (q11EdgeS004G024082P05LogY ^ 2)) = N3.frac (72274561494074298241) (4798385803945375529996161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4798385803945375529996161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4798385803945375529996161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (72274561494074298241 : Int) * 4798385803945375529996161 = (72274561494074298241 : Int) * 4798385803945375529996161 := rfl
  have hBridge19 : (q11EdgeS004G024082P05LogP0 * (q11EdgeS004G024082P05LogY ^ 2)) = q11EdgeS004G024082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P05LogY ^ 2) 0 q11EdgeS004G024082P05LogP0 q11EdgeS004G024082P05LogP1 q11EdgeS004G024082P05LogP0_exact hBridge19
theorem q11EdgeS004G024082P05LogP2_exact : (q11EdgeS004G024082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G024082P05LogP2 := by
  have hBridge1 : q11EdgeS004G024082P05LogP2 = N3.frac (5223612239160727257612106584336615694081) (23024506323504507853168094066520088306680674737921) := rfl
  have hBridge2 : q11EdgeS004G024082P05LogP1 = N3.frac (72274561494074298241) (4798385803945375529996161) := rfl
  have hBridge3 : q11EdgeS004G024082P05LogY = N3.frac (-8501444671) (2190521810881) := rfl
  have hInt4 : (2190521810881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2190521810881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4798385803945375529996161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8501444671 : Int) * (-8501444671 : Int) * (4798385803945375529996161 : Int) = (72274561494074298241 : Int) * 2190521810881 * 2190521810881 := rfl
  have hBridge8 : (q11EdgeS004G024082P05LogY * q11EdgeS004G024082P05LogY) = N3.frac (72274561494074298241) (4798385803945375529996161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P05LogY ^ 2) = (q11EdgeS004G024082P05LogY * q11EdgeS004G024082P05LogY) := pow_two q11EdgeS004G024082P05LogY
  have hBridge10 : (q11EdgeS004G024082P05LogY ^ 2) = N3.frac (72274561494074298241) (4798385803945375529996161) := hBridge9.trans hBridge8
  have hInt11 : (4798385803945375529996161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4798385803945375529996161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23024506323504507853168094066520088306680674737921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (72274561494074298241 : Int) * (72274561494074298241 : Int) * (23024506323504507853168094066520088306680674737921 : Int) = (5223612239160727257612106584336615694081 : Int) * 4798385803945375529996161 * 4798385803945375529996161 := rfl
  have hBridge15 : (q11EdgeS004G024082P05LogP1 * (q11EdgeS004G024082P05LogY ^ 2)) = N3.frac (5223612239160727257612106584336615694081) (23024506323504507853168094066520088306680674737921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23024506323504507853168094066520088306680674737921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (23024506323504507853168094066520088306680674737921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5223612239160727257612106584336615694081 : Int) * 23024506323504507853168094066520088306680674737921 = (5223612239160727257612106584336615694081 : Int) * 23024506323504507853168094066520088306680674737921 := rfl
  have hBridge19 : (q11EdgeS004G024082P05LogP1 * (q11EdgeS004G024082P05LogY ^ 2)) = q11EdgeS004G024082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P05LogY ^ 2) 1 q11EdgeS004G024082P05LogP1 q11EdgeS004G024082P05LogP2 q11EdgeS004G024082P05LogP1_exact hBridge19
theorem q11EdgeS004G024082P05LogP3_exact : (q11EdgeS004G024082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G024082P05LogP3 := by
  have hBridge1 : q11EdgeS004G024082P05LogP3 = N3.frac (377534284000421122331083890280040361557223455014977212411521) (110480464285554560557626825630660544646660831142354546937673329362811121281) := rfl
  have hBridge2 : q11EdgeS004G024082P05LogP2 = N3.frac (5223612239160727257612106584336615694081) (23024506323504507853168094066520088306680674737921) := rfl
  have hBridge3 : q11EdgeS004G024082P05LogY = N3.frac (-8501444671) (2190521810881) := rfl
  have hInt4 : (2190521810881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2190521810881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4798385803945375529996161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8501444671 : Int) * (-8501444671 : Int) * (4798385803945375529996161 : Int) = (72274561494074298241 : Int) * 2190521810881 * 2190521810881 := rfl
  have hBridge8 : (q11EdgeS004G024082P05LogY * q11EdgeS004G024082P05LogY) = N3.frac (72274561494074298241) (4798385803945375529996161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P05LogY ^ 2) = (q11EdgeS004G024082P05LogY * q11EdgeS004G024082P05LogY) := pow_two q11EdgeS004G024082P05LogY
  have hBridge10 : (q11EdgeS004G024082P05LogY ^ 2) = N3.frac (72274561494074298241) (4798385803945375529996161) := hBridge9.trans hBridge8
  have hInt11 : (23024506323504507853168094066520088306680674737921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4798385803945375529996161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (110480464285554560557626825630660544646660831142354546937673329362811121281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5223612239160727257612106584336615694081 : Int) * (72274561494074298241 : Int) * (110480464285554560557626825630660544646660831142354546937673329362811121281 : Int) = (377534284000421122331083890280040361557223455014977212411521 : Int) * 23024506323504507853168094066520088306680674737921 * 4798385803945375529996161 := rfl
  have hBridge15 : (q11EdgeS004G024082P05LogP2 * (q11EdgeS004G024082P05LogY ^ 2)) = N3.frac (377534284000421122331083890280040361557223455014977212411521) (110480464285554560557626825630660544646660831142354546937673329362811121281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (110480464285554560557626825630660544646660831142354546937673329362811121281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (110480464285554560557626825630660544646660831142354546937673329362811121281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (377534284000421122331083890280040361557223455014977212411521 : Int) * 110480464285554560557626825630660544646660831142354546937673329362811121281 = (377534284000421122331083890280040361557223455014977212411521 : Int) * 110480464285554560557626825630660544646660831142354546937673329362811121281 := rfl
  have hBridge19 : (q11EdgeS004G024082P05LogP2 * (q11EdgeS004G024082P05LogY ^ 2)) = q11EdgeS004G024082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P05LogY ^ 2) 2 q11EdgeS004G024082P05LogP2 q11EdgeS004G024082P05LogP3 q11EdgeS004G024082P05LogP2_exact hBridge19
theorem q11EdgeS004G024082P05LogP4_exact : (q11EdgeS004G024082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G024082P05LogP4 := by
  have hBridge1 : q11EdgeS004G024082P05LogP4 = N3.frac (27286124825109746861032844988365971344840784195651818952996729984109633378434561) (530127891441099068839798403006809390809607550771483870158774233794613222132799971802495822035402241) := rfl
  have hBridge2 : q11EdgeS004G024082P05LogP3 = N3.frac (377534284000421122331083890280040361557223455014977212411521) (110480464285554560557626825630660544646660831142354546937673329362811121281) := rfl
  have hBridge3 : q11EdgeS004G024082P05LogY = N3.frac (-8501444671) (2190521810881) := rfl
  have hInt4 : (2190521810881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2190521810881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4798385803945375529996161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8501444671 : Int) * (-8501444671 : Int) * (4798385803945375529996161 : Int) = (72274561494074298241 : Int) * 2190521810881 * 2190521810881 := rfl
  have hBridge8 : (q11EdgeS004G024082P05LogY * q11EdgeS004G024082P05LogY) = N3.frac (72274561494074298241) (4798385803945375529996161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P05LogY ^ 2) = (q11EdgeS004G024082P05LogY * q11EdgeS004G024082P05LogY) := pow_two q11EdgeS004G024082P05LogY
  have hBridge10 : (q11EdgeS004G024082P05LogY ^ 2) = N3.frac (72274561494074298241) (4798385803945375529996161) := hBridge9.trans hBridge8
  have hInt11 : (110480464285554560557626825630660544646660831142354546937673329362811121281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4798385803945375529996161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (530127891441099068839798403006809390809607550771483870158774233794613222132799971802495822035402241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (377534284000421122331083890280040361557223455014977212411521 : Int) * (72274561494074298241 : Int) * (530127891441099068839798403006809390809607550771483870158774233794613222132799971802495822035402241 : Int) = (27286124825109746861032844988365971344840784195651818952996729984109633378434561 : Int) * 110480464285554560557626825630660544646660831142354546937673329362811121281 * 4798385803945375529996161 := rfl
  have hBridge15 : (q11EdgeS004G024082P05LogP3 * (q11EdgeS004G024082P05LogY ^ 2)) = N3.frac (27286124825109746861032844988365971344840784195651818952996729984109633378434561) (530127891441099068839798403006809390809607550771483870158774233794613222132799971802495822035402241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (530127891441099068839798403006809390809607550771483870158774233794613222132799971802495822035402241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (530127891441099068839798403006809390809607550771483870158774233794613222132799971802495822035402241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27286124825109746861032844988365971344840784195651818952996729984109633378434561 : Int) * 530127891441099068839798403006809390809607550771483870158774233794613222132799971802495822035402241 = (27286124825109746861032844988365971344840784195651818952996729984109633378434561 : Int) * 530127891441099068839798403006809390809607550771483870158774233794613222132799971802495822035402241 := rfl
  have hBridge19 : (q11EdgeS004G024082P05LogP3 * (q11EdgeS004G024082P05LogY ^ 2)) = q11EdgeS004G024082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P05LogY ^ 2) 3 q11EdgeS004G024082P05LogP3 q11EdgeS004G024082P05LogP4 q11EdgeS004G024082P05LogP3_exact hBridge19
theorem q11EdgeS004G024082P05LogP5_exact : (q11EdgeS004G024082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G024082P05LogP5 := by
  have hBridge1 : q11EdgeS004G024082P05LogP5 = N3.frac (1972092706607381705884703914289156122365598394122998791022114386814103459164034956160566709215907201) (2543758148566464918974284673381635214198339582999956625964633028572665551804499617071162255988490400596538813887768820796801) := rfl
  have hBridge2 : q11EdgeS004G024082P05LogP4 = N3.frac (27286124825109746861032844988365971344840784195651818952996729984109633378434561) (530127891441099068839798403006809390809607550771483870158774233794613222132799971802495822035402241) := rfl
  have hBridge3 : q11EdgeS004G024082P05LogY = N3.frac (-8501444671) (2190521810881) := rfl
  have hInt4 : (2190521810881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2190521810881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4798385803945375529996161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8501444671 : Int) * (-8501444671 : Int) * (4798385803945375529996161 : Int) = (72274561494074298241 : Int) * 2190521810881 * 2190521810881 := rfl
  have hBridge8 : (q11EdgeS004G024082P05LogY * q11EdgeS004G024082P05LogY) = N3.frac (72274561494074298241) (4798385803945375529996161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P05LogY ^ 2) = (q11EdgeS004G024082P05LogY * q11EdgeS004G024082P05LogY) := pow_two q11EdgeS004G024082P05LogY
  have hBridge10 : (q11EdgeS004G024082P05LogY ^ 2) = N3.frac (72274561494074298241) (4798385803945375529996161) := hBridge9.trans hBridge8
  have hInt11 : (530127891441099068839798403006809390809607550771483870158774233794613222132799971802495822035402241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4798385803945375529996161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2543758148566464918974284673381635214198339582999956625964633028572665551804499617071162255988490400596538813887768820796801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27286124825109746861032844988365971344840784195651818952996729984109633378434561 : Int) * (72274561494074298241 : Int) * (2543758148566464918974284673381635214198339582999956625964633028572665551804499617071162255988490400596538813887768820796801 : Int) = (1972092706607381705884703914289156122365598394122998791022114386814103459164034956160566709215907201 : Int) * 530127891441099068839798403006809390809607550771483870158774233794613222132799971802495822035402241 * 4798385803945375529996161 := rfl
  have hBridge15 : (q11EdgeS004G024082P05LogP4 * (q11EdgeS004G024082P05LogY ^ 2)) = N3.frac (1972092706607381705884703914289156122365598394122998791022114386814103459164034956160566709215907201) (2543758148566464918974284673381635214198339582999956625964633028572665551804499617071162255988490400596538813887768820796801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2543758148566464918974284673381635214198339582999956625964633028572665551804499617071162255988490400596538813887768820796801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2543758148566464918974284673381635214198339582999956625964633028572665551804499617071162255988490400596538813887768820796801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1972092706607381705884703914289156122365598394122998791022114386814103459164034956160566709215907201 : Int) * 2543758148566464918974284673381635214198339582999956625964633028572665551804499617071162255988490400596538813887768820796801 = (1972092706607381705884703914289156122365598394122998791022114386814103459164034956160566709215907201 : Int) * 2543758148566464918974284673381635214198339582999956625964633028572665551804499617071162255988490400596538813887768820796801 := rfl
  have hBridge19 : (q11EdgeS004G024082P05LogP4 * (q11EdgeS004G024082P05LogY ^ 2)) = q11EdgeS004G024082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P05LogY ^ 2) 4 q11EdgeS004G024082P05LogP4 q11EdgeS004G024082P05LogP5 q11EdgeS004G024082P05LogP4_exact hBridge19
theorem q11EdgeS004G024082P05LogP6_exact : (q11EdgeS004G024082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G024082P05LogP6 := by
  have hBridge1 : q11EdgeS004G024082P05LogP6 = N3.frac (142532135595710632235484512265636932312916528951416469041011224911516092896870243753200375890819543741729818688253533441) (12205932988751696776986827924304305183379274685268238734455731863997161614801182607426432228664693661065393169960654527754251763187938623176491080961) := rfl
  have hBridge2 : q11EdgeS004G024082P05LogP5 = N3.frac (1972092706607381705884703914289156122365598394122998791022114386814103459164034956160566709215907201) (2543758148566464918974284673381635214198339582999956625964633028572665551804499617071162255988490400596538813887768820796801) := rfl
  have hBridge3 : q11EdgeS004G024082P05LogY = N3.frac (-8501444671) (2190521810881) := rfl
  have hInt4 : (2190521810881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2190521810881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4798385803945375529996161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8501444671 : Int) * (-8501444671 : Int) * (4798385803945375529996161 : Int) = (72274561494074298241 : Int) * 2190521810881 * 2190521810881 := rfl
  have hBridge8 : (q11EdgeS004G024082P05LogY * q11EdgeS004G024082P05LogY) = N3.frac (72274561494074298241) (4798385803945375529996161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P05LogY ^ 2) = (q11EdgeS004G024082P05LogY * q11EdgeS004G024082P05LogY) := pow_two q11EdgeS004G024082P05LogY
  have hBridge10 : (q11EdgeS004G024082P05LogY ^ 2) = N3.frac (72274561494074298241) (4798385803945375529996161) := hBridge9.trans hBridge8
  have hInt11 : (2543758148566464918974284673381635214198339582999956625964633028572665551804499617071162255988490400596538813887768820796801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4798385803945375529996161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12205932988751696776986827924304305183379274685268238734455731863997161614801182607426432228664693661065393169960654527754251763187938623176491080961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1972092706607381705884703914289156122365598394122998791022114386814103459164034956160566709215907201 : Int) * (72274561494074298241 : Int) * (12205932988751696776986827924304305183379274685268238734455731863997161614801182607426432228664693661065393169960654527754251763187938623176491080961 : Int) = (142532135595710632235484512265636932312916528951416469041011224911516092896870243753200375890819543741729818688253533441 : Int) * 2543758148566464918974284673381635214198339582999956625964633028572665551804499617071162255988490400596538813887768820796801 * 4798385803945375529996161 := rfl
  have hBridge15 : (q11EdgeS004G024082P05LogP5 * (q11EdgeS004G024082P05LogY ^ 2)) = N3.frac (142532135595710632235484512265636932312916528951416469041011224911516092896870243753200375890819543741729818688253533441) (12205932988751696776986827924304305183379274685268238734455731863997161614801182607426432228664693661065393169960654527754251763187938623176491080961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12205932988751696776986827924304305183379274685268238734455731863997161614801182607426432228664693661065393169960654527754251763187938623176491080961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12205932988751696776986827924304305183379274685268238734455731863997161614801182607426432228664693661065393169960654527754251763187938623176491080961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (142532135595710632235484512265636932312916528951416469041011224911516092896870243753200375890819543741729818688253533441 : Int) * 12205932988751696776986827924304305183379274685268238734455731863997161614801182607426432228664693661065393169960654527754251763187938623176491080961 = (142532135595710632235484512265636932312916528951416469041011224911516092896870243753200375890819543741729818688253533441 : Int) * 12205932988751696776986827924304305183379274685268238734455731863997161614801182607426432228664693661065393169960654527754251763187938623176491080961 := rfl
  have hBridge19 : (q11EdgeS004G024082P05LogP5 * (q11EdgeS004G024082P05LogY ^ 2)) = q11EdgeS004G024082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P05LogY ^ 2) 5 q11EdgeS004G024082P05LogP5 q11EdgeS004G024082P05LogP6 q11EdgeS004G024082P05LogP5_exact hBridge19
def q11EdgeS004G024082P05LogPositive : QI := ⟨((753588903043 : Rat) / 1099511627776), ((753588903045 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G024082P05LogPositive_exact : logPos q11EdgeS004G024082P05LogArgument q11EdgeS004G024082P05LogK = q11EdgeS004G024082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G024082P05LogArgument q11EdgeS004G024082P05LogK q11EdgeS004G024082P05LogDown q11EdgeS004G024082P05LogUp q11EdgeS004G024082P05LogY q11EdgeS004G024082P05LogH0 q11EdgeS004G024082P05LogP6 q11EdgeS004G024082P05LogPositive
    q11EdgeS004G024082P05LogDown_exact q11EdgeS004G024082P05LogUp_exact q11EdgeS004G024082P05LogY_exact q11EdgeS004G024082P05LogH0_exact q11EdgeS004G024082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082P05LogDown = N3.frac (1091010183105) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G024082P05LogUp = N3.frac (545505091553) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G024082P05LogY = N3.frac (-8501444671) (2190521810881) := rfl
  have hBridge7 : q11EdgeS004G024082P05LogH0 = N3.frac (8814166238731568055792540429464434137801182046149364076531316127805817332512351092482418037754874969662590574380185881361140588) (8814121984782800944245896393267366017197246655094849708967453444004286137002591173151577217000119238067006990121118964060915465) := rfl
  have hBridge8 : q11EdgeS004G024082P05LogP6 = N3.frac (142532135595710632235484512265636932312916528951416469041011224911516092896870243753200375890819543741729818688253533441) (12205932988751696776986827924304305183379274685268238734455731863997161614801182607426432228664693661065393169960654527754251763187938623176491080961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1091010183105 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1091010183104 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G024082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2190521810881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2190521810880 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-8501444671 : Int) * 1 < (0 : Int) * 2190521810881 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8501444670 rfl
  have hBridge16 : q11EdgeS004G024082P05LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G024082P05LogY) = N3.frac (8501444671) (2190521810881) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-8501444671) (2190521810881))
  have hInt18 : (2190521810881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8814121984782800944245896393267366017197246655094849708967453444004286137002591173151577217000119238067006990121118964060915465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19307526451432455049852877684333137144391953331085590209303921942851329000752600078001299153284403491763466102019798790676747301986458174665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-8501444671 : Int) * (8814166238731568055792540429464434137801182046149364076531316127805817332512351092482418037754874969662590574380185881361140588 : Int) * (19307526451432455049852877684333137144391953331085590209303921942851329000752600078001299153284403491763466102019798790676747301986458174665 : Int) = (-74933146599572603047391323515622464984840338763737387298465993659351120684286562236865680988265458615109317306619260389087106878334406548 : Int) * 2190521810881 * 8814121984782800944245896393267366017197246655094849708967453444004286137002591173151577217000119238067006990121118964060915465 := rfl
  have hBridge22 : (q11EdgeS004G024082P05LogY * q11EdgeS004G024082P05LogH0) = N3.frac (-74933146599572603047391323515622464984840338763737387298465993659351120684286562236865680988265458615109317306619260389087106878334406548) (19307526451432455049852877684333137144391953331085590209303921942851329000752600078001299153284403491763466102019798790676747301986458174665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (19307526451432455049852877684333137144391953331085590209303921942851329000752600078001299153284403491763466102019798790676747301986458174665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19307526451432455049852877684333137144391953331085590209303921942851329000752600078001299153284403491763466102019798790676747301986458174665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-74933146599572603047391323515622464984840338763737387298465993659351120684286562236865680988265458615109317306619260389087106878334406548 : Int) * (19307526451432455049852877684333137144391953331085590209303921942851329000752600078001299153284403491763466102019798790676747301986458174665 : Int) = (-149866293199145206094782647031244929969680677527474774596931987318702241368573124473731361976530917230218634613238520778174213756668813096 : Int) * 1 * 19307526451432455049852877684333137144391953331085590209303921942851329000752600078001299153284403491763466102019798790676747301986458174665 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G024082P05LogY * q11EdgeS004G024082P05LogH0)) = N3.frac (-149866293199145206094782647031244929969680677527474774596931987318702241368573124473731361976530917230218634613238520778174213756668813096) (19307526451432455049852877684333137144391953331085590209303921942851329000752600078001299153284403491763466102019798790676747301986458174665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2190521810881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (12205932988751696776986827924304305183379274685268238734455731863997161614801182607426432228664693661065393169960654527754251763187938623176491080961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26737362434012503427586597511431004982400443566618103645833397452653236067498308698000109644519605434986086690422461967656275446445630486378049119134034901736641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8501444671 : Int) * (142532135595710632235484512265636932312916528951416469041011224911516092896870243753200375890819543741729818688253533441 : Int) * (26737362434012503427586597511431004982400443566618103645833397452653236067498308698000109644519605434986086690422461967656275446445630486378049119134034901736641 : Int) = (1211729064606403564876400623903733234632431929521836758630341358475190934488838486334116374812204687965780367409049212168909742911 : Int) * 2190521810881 * 12205932988751696776986827924304305183379274685268238734455731863997161614801182607426432228664693661065393169960654527754251763187938623176491080961 := rfl
  have hBridge32 : ((-q11EdgeS004G024082P05LogY) * q11EdgeS004G024082P05LogP6) = N3.frac (1211729064606403564876400623903733234632431929521836758630341358475190934488838486334116374812204687965780367409049212168909742911) (26737362434012503427586597511431004982400443566618103645833397452653236067498308698000109644519605434986086690422461967656275446445630486378049119134034901736641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2190521810881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2190521810881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4798385803945375529996161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-8501444671 : Int) * (-8501444671 : Int) * (4798385803945375529996161 : Int) = (72274561494074298241 : Int) * 2190521810881 * 2190521810881 := rfl
  have hBridge37 : (q11EdgeS004G024082P05LogY * q11EdgeS004G024082P05LogY) = N3.frac (72274561494074298241) (4798385803945375529996161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G024082P05LogY ^ 2) = (q11EdgeS004G024082P05LogY * q11EdgeS004G024082P05LogY) := pow_two q11EdgeS004G024082P05LogY
  have hBridge39 : (q11EdgeS004G024082P05LogY ^ 2) = N3.frac (72274561494074298241) (4798385803945375529996161) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4798385803945375529996161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4798385803945375529996161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4798385803945375529996161 - (72274561494074298241 : Int) * 1) * (4798385803945375529996161 : Int) = (4798313529383881455697920 : Int) * 1 * 4798385803945375529996161 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G024082P05LogY ^ 2)) = N3.frac (4798313529383881455697920) (4798385803945375529996161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (26737362434012503427586597511431004982400443566618103645833397452653236067498308698000109644519605434986086690422461967656275446445630486378049119134034901736641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4798385803945375529996161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (26736959708757723479219457140566015166736072707774347754428922221949811252942811071875178284549005747912043581974021798331940174698343144366728996875738305003520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4798313529383881455697920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1211729064606403564876400623903733234632431929521836758630341358475190934488838486334116374812204687965780367409049212168909742911 : Int) * 4798385803945375529996161 * (26736959708757723479219457140566015166736072707774347754428922221949811252942811071875178284549005747912043581974021798331940174698343144366728996875738305003520 : Int) = (1211729064606403564876400623903733234632431929521836758630341358475190934488838486334116374812204687965780367409049212168909742911 : Int) * 26737362434012503427586597511431004982400443566618103645833397452653236067498308698000109644519605434986086690422461967656275446445630486378049119134034901736641 * (4798313529383881455697920 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G024082P05LogY) * q11EdgeS004G024082P05LogP6) / ((1 : Rat) - (q11EdgeS004G024082P05LogY ^ 2))) = N3.frac (1211729064606403564876400623903733234632431929521836758630341358475190934488838486334116374812204687965780367409049212168909742911) (26736959708757723479219457140566015166736072707774347754428922221949811252942811071875178284549005747912043581974021798331940174698343144366728996875738305003520) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (26736959708757723479219457140566015166736072707774347754428922221949811252942811071875178284549005747912043581974021798331940174698343144366728996875738305003520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (13368479854378861739609728570283007583368036353887173877214461110974905626471405535937589142274502873956021790987010899165970087349171572183364498437869152501760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1211729064606403564876400623903733234632431929521836758630341358475190934488838486334116374812204687965780367409049212168909742911 : Int) * (13368479854378861739609728570283007583368036353887173877214461110974905626471405535937589142274502873956021790987010899165970087349171572183364498437869152501760 : Int) = (1211729064606403564876400623903733234632431929521836758630341358475190934488838486334116374812204687965780367409049212168909742911 : Int) * 1 * 26736959708757723479219457140566015166736072707774347754428922221949811252942811071875178284549005747912043581974021798331940174698343144366728996875738305003520 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G024082P05LogY) * q11EdgeS004G024082P05LogP6) / ((1 : Rat) - (q11EdgeS004G024082P05LogY ^ 2)))) = N3.frac (1211729064606403564876400623903733234632431929521836758630341358475190934488838486334116374812204687965780367409049212168909742911) (13368479854378861739609728570283007583368036353887173877214461110974905626471405535937589142274502873956021790987010899165970087349171572183364498437869152501760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G024082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G024082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G024082P05LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G024082P05LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((545505091553 : Int) * 1099511627776 - (1091010183105 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G024082P05LogUp - q11EdgeS004G024082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1091010183105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1091010183105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1091010183105 : Int) = (1 : Int) * 1099511627776 * (1091010183105 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G024082P05LogUp - q11EdgeS004G024082P05LogDown) / q11EdgeS004G024082P05LogDown) = N3.frac (1) (1091010183105) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (19307526451432455049852877684333137144391953331085590209303921942851329000752600078001299153284403491763466102019798790676747301986458174665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (13368479854378861739609728570283007583368036353887173877214461110974905626471405535937589142274502873956021790987010899165970087349171572183364498437869152501760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (617623769272303412369969459947074950351603279549587433127308103327040639942978935760316618373082032776768206743599903541467818035531726634871439827829554845581312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-149866293199145206094782647031244929969680677527474774596931987318702241368573124473731361976530917230218634613238520778174213756668813096 : Int) * 13368479854378861739609728570283007583368036353887173877214461110974905626471405535937589142274502873956021790987010899165970087349171572183364498437869152501760 - (1211729064606403564876400623903733234632431929521836758630341358475190934488838486334116374812204687965780367409049212168909742911 : Int) * 19307526451432455049852877684333137144391953331085590209303921942851329000752600078001299153284403491763466102019798790676747301986458174665) * (617623769272303412369969459947074950351603279549587433127308103327040639942978935760316618373082032776768206743599903541467818035531726634871439827829554845581312 : Int) = (-4794036415040466829556186542628926455284501137924950149182730035788204248451133100288081169937628089039559262082579069387113809085396104259655160092002514895557 : Int) * 19307526451432455049852877684333137144391953331085590209303921942851329000752600078001299153284403491763466102019798790676747301986458174665 * 13368479854378861739609728570283007583368036353887173877214461110974905626471405535937589142274502873956021790987010899165970087349171572183364498437869152501760 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G024082P05LogY * q11EdgeS004G024082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G024082P05LogY) * q11EdgeS004G024082P05LogP6) / ((1 : Rat) - (q11EdgeS004G024082P05LogY ^ 2))))) = N3.frac (-4794036415040466829556186542628926455284501137924950149182730035788204248451133100288081169937628089039559262082579069387113809085396104259655160092002514895557) (617623769272303412369969459947074950351603279549587433127308103327040639942978935760316618373082032776768206743599903541467818035531726634871439827829554845581312) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G024082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (617623769272303412369969459947074950351603279549587433127308103327040639942978935760316618373082032776768206743599903541467818035531726634871439827829554845581312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (294505962978507715401634912465608096290399207854074207843450595534820861789216487770231541811505333317169288036155654688581379907384742085872383035578515456000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4794036415040466829556186542628926455284501137924950149182730035788204248451133100288081169937628089039559262082579069387113809085396104259655160092002514895557 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 617623769272303412369969459947074950351603279549587433127308103327040639942978935760316618373082032776768206743599903541467818035531726634871439827829554845581312) * (294505962978507715401634912465608096290399207854074207843450595534820861789216487770231541811505333317169288036155654688581379907384742085872383035578515456000000000000000000000 : Int) = (201850003196174062799233919369514712886082931556387739465653966147262556525788905762282165614854920322250089046006911436551376007068210350745219607253593208019629559062270833527 : Int) * 617623769272303412369969459947074950351603279549587433127308103327040639942978935760316618373082032776768206743599903541467818035531726634871439827829554845581312 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G024082P05LogY * q11EdgeS004G024082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G024082P05LogY) * q11EdgeS004G024082P05LogP6) / ((1 : Rat) - (q11EdgeS004G024082P05LogY ^ 2))))) + ((q11EdgeS004G024082P05LogK : Rat) * L2.lo)) = N3.frac (201850003196174062799233919369514712886082931556387739465653966147262556525788905762282165614854920322250089046006911436551376007068210350745219607253593208019629559062270833527) (294505962978507715401634912465608096290399207854074207843450595534820861789216487770231541811505333317169288036155654688581379907384742085872383035578515456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (19307526451432455049852877684333137144391953331085590209303921942851329000752600078001299153284403491763466102019798790676747301986458174665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (13368479854378861739609728570283007583368036353887173877214461110974905626471405535937589142274502873956021790987010899165970087349171572183364498437869152501760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3088118846361517061849847299735374751758016397747937165636540516635203199714894678801583091865410163883841033717999517707339090177658633174357199139147774227906560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-149866293199145206094782647031244929969680677527474774596931987318702241368573124473731361976530917230218634613238520778174213756668813096 : Int) * 13368479854378861739609728570283007583368036353887173877214461110974905626471405535937589142274502873956021790987010899165970087349171572183364498437869152501760 + (1211729064606403564876400623903733234632431929521836758630341358475190934488838486334116374812204687965780367409049212168909742911 : Int) * 19307526451432455049852877684333137144391953331085590209303921942851329000752600078001299153284403491763466102019798790676747301986458174665) * (3088118846361517061849847299735374751758016397747937165636540516635203199714894678801583091865410163883841033717999517707339090177658633174357199139147774227906560 : Int) = (-23970182075202334147780932712584813448574347242651853657670125424540837690816576918953188142072602233463952929726533581772330479586789991555295064437976273252903 : Int) * 19307526451432455049852877684333137144391953331085590209303921942851329000752600078001299153284403491763466102019798790676747301986458174665 * 13368479854378861739609728570283007583368036353887173877214461110974905626471405535937589142274502873956021790987010899165970087349171572183364498437869152501760 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G024082P05LogY * q11EdgeS004G024082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G024082P05LogY) * q11EdgeS004G024082P05LogP6) / ((1 : Rat) - (q11EdgeS004G024082P05LogY ^ 2))))) = N3.frac (-23970182075202334147780932712584813448574347242651853657670125424540837690816576918953188142072602233463952929726533581772330479586789991555295064437976273252903) (3088118846361517061849847299735374751758016397747937165636540516635203199714894678801583091865410163883841033717999517707339090177658633174357199139147774227906560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3088118846361517061849847299735374751758016397747937165636540516635203199714894678801583091865410163883841033717999517707339090177658633174357199139147774227906560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1091010183105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3088118846361517061849847299735374751758016397747937165636540516635203199714894678801583091865410163883841033717999517707339090177658633174357199139147774227906560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-23970182075202334147780932712584813448574347242651853657670125424540837690816576918953188142072602233463952929726533581772330479586789991555295064437976273252903 : Int) * 1091010183105 + (1 : Int) * 3088118846361517061849847299735374751758016397747937165636540516635203199714894678801583091865410163883841033717999517707339090177658633174357199139147774227906560) * (3088118846361517061849847299735374751758016397747937165636540516635203199714894678801583091865410163883841033717999517707339090177658633174357199139147774227906560 : Int) = (-23970182072371820836188575958080854945638486827360247663427706390912911856778535692768867229962261833374557593739596672092385592957858429069942148979995490120231 : Int) * 3088118846361517061849847299735374751758016397747937165636540516635203199714894678801583091865410163883841033717999517707339090177658633174357199139147774227906560 * 1091010183105 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G024082P05LogY * q11EdgeS004G024082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G024082P05LogY) * q11EdgeS004G024082P05LogP6) / ((1 : Rat) - (q11EdgeS004G024082P05LogY ^ 2))))) + ((q11EdgeS004G024082P05LogUp - q11EdgeS004G024082P05LogDown) / q11EdgeS004G024082P05LogDown)) = N3.frac (-23970182072371820836188575958080854945638486827360247663427706390912911856778535692768867229962261833374557593739596672092385592957858429069942148979995490120231) (3088118846361517061849847299735374751758016397747937165636540516635203199714894678801583091865410163883841033717999517707339090177658633174357199139147774227906560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G024082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3088118846361517061849847299735374751758016397747937165636540516635203199714894678801583091865410163883841033717999517707339090177658633174357199139147774227906560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (294505962978507715401634912465608096290399207854074207843450595534820861789216487770231541811505333317169288036155654688581379907384742085872383035578515456000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-23970182072371820836188575958080854945638486827360247663427706390912911856778535692768867229962261833374557593739596672092385592957858429069942148979995490120231 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 3088118846361517061849847299735374751758016397747937165636540516635203199714894678801583091865410163883841033717999517707339090177658633174357199139147774227906560) * (294505962978507715401634912465608096290399207854074207843450595534820861789216487770231541811505333317169288036155654688581379907384742085872383035578515456000000000000000000000 : Int) = (201850003196444001584279588505698002832890207916136568147050828195008837820717806511994798921304884205709640076026548433652875992399471185432993573247252772756178097188181380233 : Int) * 3088118846361517061849847299735374751758016397747937165636540516635203199714894678801583091865410163883841033717999517707339090177658633174357199139147774227906560 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G024082P05LogY * q11EdgeS004G024082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G024082P05LogY) * q11EdgeS004G024082P05LogP6) / ((1 : Rat) - (q11EdgeS004G024082P05LogY ^ 2))))) + ((q11EdgeS004G024082P05LogUp - q11EdgeS004G024082P05LogDown) / q11EdgeS004G024082P05LogDown)) + ((q11EdgeS004G024082P05LogK : Rat) * L2.hi)) = N3.frac (201850003196444001584279588505698002832890207916136568147050828195008837820717806511994798921304884205709640076026548433652875992399471185432993573247252772756178097188181380233) (294505962978507715401634912465608096290399207854074207843450595534820861789216487770231541811505333317169288036155654688581379907384742085872383035578515456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (294505962978507715401634912465608096290399207854074207843450595534820861789216487770231541811505333317169288036155654688581379907384742085872383035578515456000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (753588903043 : Int) * 294505962978507715401634912465608096290399207854074207843450595534820861789216487770231541811505333317169288036155654688581379907384742085872383035578515456000000000000000000000 ≤ (201850003196174062799233919369514712886082931556387739465653966147262556525788905762282165614854920322250089046006911436551376007068210350745219607253593208019629559062270833527 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 220148209186843918038525849136870312785948243425067801876325706877803792030717395952656118570293708840162606979332115142890520763003465552053781589139741237082536318240085245952 rfl
  have hInt115 : (201850003196174062799233919369514712886082931556387739465653966147262556525788905762282165614854920322250089046006911436551376007068210350745219607253593208019629559062270833527 : Int) * 1099511627776 < ((753588903043 : Int)+1) * 294505962978507715401634912465608096290399207854074207843450595534820861789216487770231541811505333317169288036155654688581379907384742085872383035578515456000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74357753791663797363109063328737783504450964429006405967124888657017069758499091817575423241211624477006681056823539545690859144381276533818601446438774218917463681759914754047 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G024082P05LogY * q11EdgeS004G024082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G024082P05LogY) * q11EdgeS004G024082P05LogP6) / ((1 : Rat) - (q11EdgeS004G024082P05LogY ^ 2))))) + ((q11EdgeS004G024082P05LogK : Rat) * L2.lo))) = N3.frac (753588903043) 1099511627776 := root129_rdn_cert (753588903043 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (294505962978507715401634912465608096290399207854074207843450595534820861789216487770231541811505333317169288036155654688581379907384742085872383035578515456000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((753588903045 : Int)-1) * 294505962978507715401634912465608096290399207854074207843450595534820861789216487770231541811505333317169288036155654688581379907384742085872383035578515456000000000000000000000 < (201850003196444001584279588505698002832890207916136568147050828195008837820717806511994798921304884205709640076026548433652875992399471185432993573247252772756178097188181380233 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 222443079153775641060903885976307100964067425563013073608905490181039727744385119188617406157809690794021834870879303217123863781609521541825295872235357535935637969120220151807 rfl
  have hInt119 : (201850003196444001584279588505698002832890207916136568147050828195008837820717806511994798921304884205709640076026548433652875992399471185432993573247252772756178097188181380233 : Int) * 1099511627776 ≤ (753588903045 : Int) * 294505962978507715401634912465608096290399207854074207843450595534820861789216487770231541811505333317169288036155654688581379907384742085872383035578515456000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72062883824732074340731026489300995326331782291061134234545105353781134044831368581614135653695642523147453165276351471457516125775220544047087163343157920064362030879779848192 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G024082P05LogY * q11EdgeS004G024082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G024082P05LogY) * q11EdgeS004G024082P05LogP6) / ((1 : Rat) - (q11EdgeS004G024082P05LogY ^ 2))))) + ((q11EdgeS004G024082P05LogUp - q11EdgeS004G024082P05LogDown) / q11EdgeS004G024082P05LogDown)) + ((q11EdgeS004G024082P05LogK : Rat) * L2.hi))) = N3.frac (753588903045) 1099511627776 := root129_rup_cert (753588903045 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G024082P05LogPositive.lo = N3.frac (753588903043) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G024082P05LogPositive.hi = N3.frac (753588903045) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (753588903043 : Int) * 1099511627776 = (753588903043 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G024082P05LogY * q11EdgeS004G024082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G024082P05LogY) * q11EdgeS004G024082P05LogP6) / ((1 : Rat) - (q11EdgeS004G024082P05LogY ^ 2))))) + ((q11EdgeS004G024082P05LogK : Rat) * L2.lo))) = q11EdgeS004G024082P05LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (753588903045 : Int) * 1099511627776 = (753588903045 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G024082P05LogY * q11EdgeS004G024082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G024082P05LogY) * q11EdgeS004G024082P05LogP6) / ((1 : Rat) - (q11EdgeS004G024082P05LogY ^ 2))))) + ((q11EdgeS004G024082P05LogUp - q11EdgeS004G024082P05LogDown) / q11EdgeS004G024082P05LogDown)) + ((q11EdgeS004G024082P05LogK : Rat) * L2.hi))) = q11EdgeS004G024082P05LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G024082P05LogValue : QI := ⟨((753588903043 : Rat) / 1099511627776), ((753588903045 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G024082P05LogValue_exact : logI q11EdgeS004G024082P05LogArgument = q11EdgeS004G024082P05LogValue := by
  refine q11LogI082_exact q11EdgeS004G024082P05LogArgument q11EdgeS004G024082P05LogK q11EdgeS004G024082P05LogPositive q11EdgeS004G024082P05LogValue q11EdgeS004G024082P05LogK_exact q11EdgeS004G024082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082P05LogArgument = N3.frac (17200107685081379647710001395558506932973369) (8667067774248228135298329726056047506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8667067774248228135298329726056047506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8667067774248228135298329726056047506249999 rfl
  have hInt7 : (0 : Int) * 8667067774248228135298329726056047506250000 < (17200107685081379647710001395558506932973369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17200107685081379647710001395558506932973368 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G024082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G024082P05LogPositive.lo = N3.frac (753588903043) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G024082P05LogPositive.hi = N3.frac (753588903045) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G024082P05LogValue.lo = N3.frac (753588903043) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G024082P05LogValue.hi = N3.frac (753588903045) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (753588903043 : Int) * 1099511627776 = (753588903043 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G024082P05LogPositive.lo = q11EdgeS004G024082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (753588903045 : Int) * 1099511627776 = (753588903045 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G024082P05LogPositive.hi = q11EdgeS004G024082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G024082P05AtanMagnitude : Rat := ((3373323079276216878037 : Rat) / 2412633226975000000000)
def q11EdgeS004G024082P05AtanReduced : Rat := ((2412633226975000000000 : Rat) / 3373323079276216878037)
def q11EdgeS004G024082P05AtanRatio : Rat := ((-469436329928650634111 : Rat) / 20731191998029867512148)
def q11EdgeS004G024082P05AtanDown : Rat := ((-24897299843 : Rat) / 1099511627776)
def q11EdgeS004G024082P05AtanUp : Rat := ((-12448649921 : Rat) / 549755813888)
def q11EdgeS004G024082P05AtanIndex : Nat := 3
theorem q11EdgeS004G024082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G024082P05AtanArgument = q11EdgeS004G024082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS004G024082P05AtanArgument = N3.frac (3373323079276216878037) (2412633226975000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2412633226975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2412633226974999999999 rfl
  have hInt5 : (0 : Int) * 2412633226975000000000 ≤ (3373323079276216878037 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3373323079276216878037 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G024082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G024082P05AtanMagnitude = N3.frac (3373323079276216878037) (2412633226975000000000) := rfl
  have hInt8 : (2412633226975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2412633226975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3373323079276216878037 : Int) * 2412633226975000000000 = (3373323079276216878037 : Int) * 2412633226975000000000 := rfl
  have hBridge11 : q11EdgeS004G024082P05AtanArgument = q11EdgeS004G024082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G024082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS004G024082P05AtanMagnitude = q11EdgeS004G024082P05AtanReduced := by
  have hBridge1 : q11EdgeS004G024082P05AtanMagnitude = N3.frac (3373323079276216878037) (2412633226975000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2412633226975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2412633226974999999999 rfl
  have hInt5 : (1 : Int) * 2412633226975000000000 < (3373323079276216878037 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 960689852301216878036 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G024082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2412633226975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3373323079276216878037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3373323079276216878037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2412633226975000000000 * (3373323079276216878037 : Int) = (2412633226975000000000 : Int) * 1 * (3373323079276216878037 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G024082P05AtanMagnitude) = N3.frac (2412633226975000000000) (3373323079276216878037) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G024082P05AtanReduced = N3.frac (2412633226975000000000) (3373323079276216878037) := rfl
  have hInt14 : (3373323079276216878037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3373323079276216878037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2412633226975000000000 : Int) * 3373323079276216878037 = (2412633226975000000000 : Int) * 3373323079276216878037 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G024082P05AtanMagnitude) = q11EdgeS004G024082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G024082P05AtanIndex_exact : atIdx q11EdgeS004G024082P05AtanReduced = q11EdgeS004G024082P05AtanIndex := by
  have hBridge1 : q11EdgeS004G024082P05AtanReduced = N3.frac (2412633226975000000000) (3373323079276216878037) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3373323079276216878037 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3373323079276216878036 rfl
  have hInt12 : (1 : Int) * 3373323079276216878037 ≤ (2412633226975000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15927742736523783121963 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G024082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (3373323079276216878037 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3373323079276216878036 rfl
  have hInt24 : (3 : Int) * 3373323079276216878037 ≤ (2412633226975000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9181096577971349365889 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G024082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (3373323079276216878037 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3373323079276216878036 rfl
  have hInt36 : (5 : Int) * 3373323079276216878037 ≤ (2412633226975000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2434450419418915609815 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G024082P05AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G024082P05AtanIndex]
theorem q11EdgeS004G024082P05AtanRatio_exact : (q11EdgeS004G024082P05AtanReduced - (q11EdgeS004G024082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS004G024082P05AtanReduced * ((q11EdgeS004G024082P05AtanIndex : Rat) / 4)) = q11EdgeS004G024082P05AtanRatio := by
  have hBridge1 : q11EdgeS004G024082P05AtanReduced = N3.frac (2412633226975000000000) (3373323079276216878037) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G024082P05AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G024082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G024082P05AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G024082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3373323079276216878037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13493292317104867512148 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2412633226975000000000 : Int) * 4 - (3 : Int) * 3373323079276216878037) * (13493292317104867512148 : Int) = (-469436329928650634111 : Int) * 3373323079276216878037 * 4 := rfl
  have hBridge16 : (q11EdgeS004G024082P05AtanReduced - ((q11EdgeS004G024082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-469436329928650634111) (13493292317104867512148) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3373323079276216878037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3373323079276216878037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2412633226975000000000 : Int) * (3 : Int) * (3373323079276216878037 : Int) = (1809474920231250000000 : Int) * 3373323079276216878037 * 4 := rfl
  have hBridge22 : (q11EdgeS004G024082P05AtanReduced * ((q11EdgeS004G024082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (1809474920231250000000) (3373323079276216878037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3373323079276216878037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3373323079276216878037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3373323079276216878037 + (1809474920231250000000 : Int) * 1) * (3373323079276216878037 : Int) = (5182797999507466878037 : Int) * 1 * 3373323079276216878037 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G024082P05AtanReduced * ((q11EdgeS004G024082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5182797999507466878037) (3373323079276216878037) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (13493292317104867512148 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3373323079276216878037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20731191998029867512148 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5182797999507466878037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-469436329928650634111 : Int) * 3373323079276216878037 * (20731191998029867512148 : Int) = (-469436329928650634111 : Int) * 13493292317104867512148 * (5182797999507466878037 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G024082P05AtanReduced - ((q11EdgeS004G024082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G024082P05AtanReduced * ((q11EdgeS004G024082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-469436329928650634111) (20731191998029867512148) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G024082P05AtanRatio = N3.frac (-469436329928650634111) (20731191998029867512148) := rfl
  have hInt35 : (20731191998029867512148 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (20731191998029867512148 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-469436329928650634111 : Int) * 20731191998029867512148 = (-469436329928650634111 : Int) * 20731191998029867512148 := rfl
  have hBridge38 : ((q11EdgeS004G024082P05AtanReduced - ((q11EdgeS004G024082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G024082P05AtanReduced * ((q11EdgeS004G024082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G024082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G024082P05AtanDown_exact : rdn q11EdgeS004G024082P05AtanRatio = q11EdgeS004G024082P05AtanDown := by
  have hBridge1 : q11EdgeS004G024082P05AtanRatio = N3.frac (-469436329928650634111) (20731191998029867512148) := rfl
  have hInt2 : 0 < (20731191998029867512148 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-24897299843 : Int) * 20731191998029867512148 ≤ (-469436329928650634111 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20709832068913000325628 rfl
  have hInt4 : (-469436329928650634111 : Int) * 1099511627776 < ((-24897299843 : Int)+1) * 20731191998029867512148 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21359929116867186519 rfl
  have hBridge5 : (rdn q11EdgeS004G024082P05AtanRatio) = N3.frac (-24897299843) 1099511627776 := root129_rdn_cert (-24897299843 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G024082P05AtanDown = N3.frac (-24897299843) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-24897299843 : Int) * 1099511627776 = (-24897299843 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G024082P05AtanRatio) = q11EdgeS004G024082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G024082P05AtanUp_exact : rup q11EdgeS004G024082P05AtanRatio = q11EdgeS004G024082P05AtanUp := by
  have hBridge1 : q11EdgeS004G024082P05AtanRatio = N3.frac (-469436329928650634111) (20731191998029867512148) := rfl
  have hInt2 : 0 < (20731191998029867512148 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-24897299842 : Int)-1) * 20731191998029867512148 < (-469436329928650634111 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20709832068913000325627 rfl
  have hInt4 : (-469436329928650634111 : Int) * 1099511627776 ≤ (-24897299842 : Int) * 20731191998029867512148 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21359929116867186520 rfl
  have hBridge5 : (rup q11EdgeS004G024082P05AtanRatio) = N3.frac (-24897299842) 1099511627776 := root129_rup_cert (-24897299842 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G024082P05AtanUp = N3.frac (-12448649921) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-24897299842 : Int) * 549755813888 = (-12448649921 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G024082P05AtanRatio) = q11EdgeS004G024082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G024082P05AtanH0 : Rat := ((8945967024614714473489829286295456230801819021618526050960356474406657463299476344951489140726118219924794391334266505905933 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G024082P05AtanH1 : Rat := ((2466306313240538882733207870182881061361188126679894071728435460246548253133713202512095468166518043 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G024082P05AtanH2 : Rat := ((1223976749845975250697036110989472808619762595971476748753026375936460873213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G024082P05AtanH3 : Rat := ((144630983770302111204038668750091166666024005485039 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G024082P05AtanH4 : Rat := ((13292605135905670691346095 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G024082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G024082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G024082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G024082P05AtanP1 : Rat := ((619875539472247824649 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G024082P05AtanP2 : Rat := ((384245684436010270914770729507712651973201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G024082P05AtanP3 : Rat := ((238184500929654966298501495895138217091603477992457989695231449 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G024082P05AtanP4 : Rat := ((147644746007697985747447725668911828824108144331543588342408871440718721278822186401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G024082P05AtanP5 : Rat := ((91521366581764797187402978000752050186805901730974703333840395569723369190499190765491070059750240398249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G024082P05AtanP6 : Rat := ((56731856483108807504909215461539049461500917810614938398477079415609740392620197661734950570372469406196479011538889678639601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G024082P05AtanH6_exact : hsum (-q11EdgeS004G024082P05AtanDown ^ 2) 6 0 = q11EdgeS004G024082P05AtanH6 := by
  have hBridge1 : q11EdgeS004G024082P05AtanDown = N3.frac (-24897299843) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24897299843 : Int) * (-24897299843 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (619875539472247824649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G024082P05AtanDown * q11EdgeS004G024082P05AtanDown) = N3.frac (619875539472247824649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P05AtanDown ^ 2) = (q11EdgeS004G024082P05AtanDown * q11EdgeS004G024082P05AtanDown) := pow_two q11EdgeS004G024082P05AtanDown
  have hBridge8 : (q11EdgeS004G024082P05AtanDown ^ 2) = N3.frac (619875539472247824649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082P05AtanDown ^ 2)) = N3.frac (-619875539472247824649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (619875539472247824649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G024082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G024082P05AtanH5_exact : hsum (-q11EdgeS004G024082P05AtanDown ^ 2) 5 1 = q11EdgeS004G024082P05AtanH5 := by
  have hBridge1 : q11EdgeS004G024082P05AtanDown = N3.frac (-24897299843) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24897299843 : Int) * (-24897299843 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (619875539472247824649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G024082P05AtanDown * q11EdgeS004G024082P05AtanDown) = N3.frac (619875539472247824649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P05AtanDown ^ 2) = (q11EdgeS004G024082P05AtanDown * q11EdgeS004G024082P05AtanDown) := pow_two q11EdgeS004G024082P05AtanDown
  have hBridge8 : (q11EdgeS004G024082P05AtanDown ^ 2) = N3.frac (619875539472247824649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082P05AtanDown ^ 2)) = N3.frac (-619875539472247824649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (619875539472247824649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-619875539472247824649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G024082P05AtanDown ^ 2)) * q11EdgeS004G024082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G024082P05AtanDown ^ 2)) * q11EdgeS004G024082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G024082P05AtanDown ^ 2)) * q11EdgeS004G024082P05AtanH6)) = q11EdgeS004G024082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082P05AtanDown ^ 2) 5 0 q11EdgeS004G024082P05AtanH6 q11EdgeS004G024082P05AtanH5 q11EdgeS004G024082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_52e0b1b4ea133dfd : q11EdgeS004G024082P05AtanH4 = N3.frac (13292605135905670691346095) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G024082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P05AtanH4_exact : hsum (-q11EdgeS004G024082P05AtanDown ^ 2) 4 2 = q11EdgeS004G024082P05AtanH4 := by
  have hBridge1 : q11EdgeS004G024082P05AtanDown = N3.frac (-24897299843) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24897299843 : Int) * (-24897299843 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (619875539472247824649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G024082P05AtanDown * q11EdgeS004G024082P05AtanDown) = N3.frac (619875539472247824649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P05AtanDown ^ 2) = (q11EdgeS004G024082P05AtanDown * q11EdgeS004G024082P05AtanDown) := pow_two q11EdgeS004G024082P05AtanDown
  have hBridge8 : (q11EdgeS004G024082P05AtanDown ^ 2) = N3.frac (619875539472247824649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082P05AtanDown ^ 2)) = N3.frac (-619875539472247824649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (619875539472247824649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082P05AtanH4 = N3.frac (13292605135905670691346095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_52e0b1b4ea133dfd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-619875539472247824649 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-619875539472247824649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G024082P05AtanDown ^ 2)) * q11EdgeS004G024082P05AtanH5) = N3.frac (-619875539472247824649) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-619875539472247824649 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13292605135905670691346095 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G024082P05AtanDown ^ 2)) * q11EdgeS004G024082P05AtanH5)) = N3.frac (13292605135905670691346095) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13292605135905670691346095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13292605135905670691346095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G024082P05AtanDown ^ 2)) * q11EdgeS004G024082P05AtanH5)) = q11EdgeS004G024082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082P05AtanDown ^ 2) 4 1 q11EdgeS004G024082P05AtanH5 q11EdgeS004G024082P05AtanH4 q11EdgeS004G024082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9155ff300e1af026 : q11EdgeS004G024082P05AtanH3 = N3.frac (144630983770302111204038668750091166666024005485039) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G024082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P05AtanH3_exact : hsum (-q11EdgeS004G024082P05AtanDown ^ 2) 3 3 = q11EdgeS004G024082P05AtanH3 := by
  have hBridge1 : q11EdgeS004G024082P05AtanDown = N3.frac (-24897299843) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24897299843 : Int) * (-24897299843 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (619875539472247824649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G024082P05AtanDown * q11EdgeS004G024082P05AtanDown) = N3.frac (619875539472247824649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P05AtanDown ^ 2) = (q11EdgeS004G024082P05AtanDown * q11EdgeS004G024082P05AtanDown) := pow_two q11EdgeS004G024082P05AtanDown
  have hBridge8 : (q11EdgeS004G024082P05AtanDown ^ 2) = N3.frac (619875539472247824649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082P05AtanDown ^ 2)) = N3.frac (-619875539472247824649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (619875539472247824649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082P05AtanH3 = N3.frac (144630983770302111204038668750091166666024005485039) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9155ff300e1af026
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082P05AtanH4 = N3.frac (13292605135905670691346095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_52e0b1b4ea133dfd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-619875539472247824649 : Int) * (13292605135905670691346095 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-8239760779611099732304241260121754273330895655 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082P05AtanDown ^ 2)) * q11EdgeS004G024082P05AtanH4) = N3.frac (-8239760779611099732304241260121754273330895655) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-8239760779611099732304241260121754273330895655 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144630983770302111204038668750091166666024005485039 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G024082P05AtanDown ^ 2)) * q11EdgeS004G024082P05AtanH4)) = N3.frac (144630983770302111204038668750091166666024005485039) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144630983770302111204038668750091166666024005485039 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144630983770302111204038668750091166666024005485039 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G024082P05AtanDown ^ 2)) * q11EdgeS004G024082P05AtanH4)) = q11EdgeS004G024082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082P05AtanDown ^ 2) 3 2 q11EdgeS004G024082P05AtanH4 q11EdgeS004G024082P05AtanH3 q11EdgeS004G024082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_747cc4965c51173e : q11EdgeS004G024082P05AtanH2 = N3.frac (1223976749845975250697036110989472808619762595971476748753026375936460873213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G024082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P05AtanH2_exact : hsum (-q11EdgeS004G024082P05AtanDown ^ 2) 2 4 = q11EdgeS004G024082P05AtanH2 := by
  have hBridge1 : q11EdgeS004G024082P05AtanDown = N3.frac (-24897299843) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24897299843 : Int) * (-24897299843 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (619875539472247824649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G024082P05AtanDown * q11EdgeS004G024082P05AtanDown) = N3.frac (619875539472247824649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P05AtanDown ^ 2) = (q11EdgeS004G024082P05AtanDown * q11EdgeS004G024082P05AtanDown) := pow_two q11EdgeS004G024082P05AtanDown
  have hBridge8 : (q11EdgeS004G024082P05AtanDown ^ 2) = N3.frac (619875539472247824649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082P05AtanDown ^ 2)) = N3.frac (-619875539472247824649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (619875539472247824649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082P05AtanH2 = N3.frac (1223976749845975250697036110989472808619762595971476748753026375936460873213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_747cc4965c51173e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082P05AtanH3 = N3.frac (144630983770302111204038668750091166666024005485039) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9155ff300e1af026
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-619875539472247824649 : Int) * (144630983770302111204038668750091166666024005485039 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-89653209089017940837811405073944569736748912665437845049344311864926311 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082P05AtanDown ^ 2)) * q11EdgeS004G024082P05AtanH3) = N3.frac (-89653209089017940837811405073944569736748912665437845049344311864926311) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-89653209089017940837811405073944569736748912665437845049344311864926311 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223976749845975250697036110989472808619762595971476748753026375936460873213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G024082P05AtanDown ^ 2)) * q11EdgeS004G024082P05AtanH3)) = N3.frac (1223976749845975250697036110989472808619762595971476748753026375936460873213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223976749845975250697036110989472808619762595971476748753026375936460873213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223976749845975250697036110989472808619762595971476748753026375936460873213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G024082P05AtanDown ^ 2)) * q11EdgeS004G024082P05AtanH3)) = q11EdgeS004G024082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082P05AtanDown ^ 2) 2 3 q11EdgeS004G024082P05AtanH3 q11EdgeS004G024082P05AtanH2 q11EdgeS004G024082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_53f48f2ca5a4f44d : q11EdgeS004G024082P05AtanH1 = N3.frac (2466306313240538882733207870182881061361188126679894071728435460246548253133713202512095468166518043) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G024082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P05AtanH1_exact : hsum (-q11EdgeS004G024082P05AtanDown ^ 2) 1 5 = q11EdgeS004G024082P05AtanH1 := by
  have hBridge1 : q11EdgeS004G024082P05AtanDown = N3.frac (-24897299843) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24897299843 : Int) * (-24897299843 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (619875539472247824649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G024082P05AtanDown * q11EdgeS004G024082P05AtanDown) = N3.frac (619875539472247824649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P05AtanDown ^ 2) = (q11EdgeS004G024082P05AtanDown * q11EdgeS004G024082P05AtanDown) := pow_two q11EdgeS004G024082P05AtanDown
  have hBridge8 : (q11EdgeS004G024082P05AtanDown ^ 2) = N3.frac (619875539472247824649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082P05AtanDown ^ 2)) = N3.frac (-619875539472247824649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (619875539472247824649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082P05AtanH1 = N3.frac (2466306313240538882733207870182881061361188126679894071728435460246548253133713202512095468166518043) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_53f48f2ca5a4f44d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082P05AtanH2 = N3.frac (1223976749845975250697036110989472808619762595971476748753026375936460873213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_747cc4965c51173e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-619875539472247824649 : Int) * (1223976749845975250697036110989472808619762595971476748753026375936460873213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-758713248112262433042200442951631004935596642039877560397596788115530142926632764425742245227237 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082P05AtanDown ^ 2)) * q11EdgeS004G024082P05AtanH2) = N3.frac (-758713248112262433042200442951631004935596642039877560397596788115530142926632764425742245227237) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-758713248112262433042200442951631004935596642039877560397596788115530142926632764425742245227237 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466306313240538882733207870182881061361188126679894071728435460246548253133713202512095468166518043 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G024082P05AtanDown ^ 2)) * q11EdgeS004G024082P05AtanH2)) = N3.frac (2466306313240538882733207870182881061361188126679894071728435460246548253133713202512095468166518043) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466306313240538882733207870182881061361188126679894071728435460246548253133713202512095468166518043 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466306313240538882733207870182881061361188126679894071728435460246548253133713202512095468166518043 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G024082P05AtanDown ^ 2)) * q11EdgeS004G024082P05AtanH2)) = q11EdgeS004G024082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082P05AtanDown ^ 2) 1 4 q11EdgeS004G024082P05AtanH2 q11EdgeS004G024082P05AtanH1 q11EdgeS004G024082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f493da976c6f6bf3 : q11EdgeS004G024082P05AtanH0 = N3.frac (8945967024614714473489829286295456230801819021618526050960356474406657463299476344951489140726118219924794391334266505905933) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G024082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P05AtanH0_exact : hsum (-q11EdgeS004G024082P05AtanDown ^ 2) 0 6 = q11EdgeS004G024082P05AtanH0 := by
  have hBridge1 : q11EdgeS004G024082P05AtanDown = N3.frac (-24897299843) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24897299843 : Int) * (-24897299843 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (619875539472247824649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G024082P05AtanDown * q11EdgeS004G024082P05AtanDown) = N3.frac (619875539472247824649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P05AtanDown ^ 2) = (q11EdgeS004G024082P05AtanDown * q11EdgeS004G024082P05AtanDown) := pow_two q11EdgeS004G024082P05AtanDown
  have hBridge8 : (q11EdgeS004G024082P05AtanDown ^ 2) = N3.frac (619875539472247824649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082P05AtanDown ^ 2)) = N3.frac (-619875539472247824649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (619875539472247824649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082P05AtanH0 = N3.frac (8945967024614714473489829286295456230801819021618526050960356474406657463299476344951489140726118219924794391334266505905933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f493da976c6f6bf3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082P05AtanH1 = N3.frac (2466306313240538882733207870182881061361188126679894071728435460246548253133713202512095468166518043) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_53f48f2ca5a4f44d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-619875539472247824649 : Int) * (2466306313240538882733207870182881061361188126679894071728435460246548253133713202512095468166518043 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1528802956423789667930644694979913750611550534733420997878196006686546988878394440232008389559366000610099551303558641907 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082P05AtanDown ^ 2)) * q11EdgeS004G024082P05AtanH1) = N3.frac (-1528802956423789667930644694979913750611550534733420997878196006686546988878394440232008389559366000610099551303558641907) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1528802956423789667930644694979913750611550534733420997878196006686546988878394440232008389559366000610099551303558641907 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8945967024614714473489829286295456230801819021618526050960356474406657463299476344951489140726118219924794391334266505905933 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G024082P05AtanDown ^ 2)) * q11EdgeS004G024082P05AtanH1)) = N3.frac (8945967024614714473489829286295456230801819021618526050960356474406657463299476344951489140726118219924794391334266505905933) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8945967024614714473489829286295456230801819021618526050960356474406657463299476344951489140726118219924794391334266505905933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8945967024614714473489829286295456230801819021618526050960356474406657463299476344951489140726118219924794391334266505905933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G024082P05AtanDown ^ 2)) * q11EdgeS004G024082P05AtanH1)) = q11EdgeS004G024082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082P05AtanDown ^ 2) 0 5 q11EdgeS004G024082P05AtanH1 q11EdgeS004G024082P05AtanH0 q11EdgeS004G024082P05AtanH1_exact hBridge33
theorem q11EdgeS004G024082P05AtanP0_exact : (q11EdgeS004G024082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G024082P05AtanP0 := by
  have hBridge1 : q11EdgeS004G024082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G024082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4a6496f8ad15f1e9 : q11EdgeS004G024082P05AtanP1 = N3.frac (619875539472247824649) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G024082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P05AtanP1_exact : (q11EdgeS004G024082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G024082P05AtanP1 := by
  have hBridge1 : q11EdgeS004G024082P05AtanP1 = N3.frac (619875539472247824649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4a6496f8ad15f1e9
  have hBridge2 : q11EdgeS004G024082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G024082P05AtanDown = N3.frac (-24897299843) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24897299843 : Int) * (-24897299843 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (619875539472247824649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G024082P05AtanDown * q11EdgeS004G024082P05AtanDown) = N3.frac (619875539472247824649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P05AtanDown ^ 2) = (q11EdgeS004G024082P05AtanDown * q11EdgeS004G024082P05AtanDown) := pow_two q11EdgeS004G024082P05AtanDown
  have hBridge10 : (q11EdgeS004G024082P05AtanDown ^ 2) = N3.frac (619875539472247824649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (619875539472247824649 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (619875539472247824649 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P05AtanP0 * (q11EdgeS004G024082P05AtanDown ^ 2)) = N3.frac (619875539472247824649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (619875539472247824649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (619875539472247824649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082P05AtanP0 * (q11EdgeS004G024082P05AtanDown ^ 2)) = q11EdgeS004G024082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P05AtanDown ^ 2) 0 q11EdgeS004G024082P05AtanP0 q11EdgeS004G024082P05AtanP1 q11EdgeS004G024082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ccd2ae697192df90 : q11EdgeS004G024082P05AtanP2 = N3.frac (384245684436010270914770729507712651973201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G024082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P05AtanP2_exact : (q11EdgeS004G024082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G024082P05AtanP2 := by
  have hBridge1 : q11EdgeS004G024082P05AtanP2 = N3.frac (384245684436010270914770729507712651973201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ccd2ae697192df90
  have hBridge2 : q11EdgeS004G024082P05AtanP1 = N3.frac (619875539472247824649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4a6496f8ad15f1e9
  have hBridge3 : q11EdgeS004G024082P05AtanDown = N3.frac (-24897299843) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24897299843 : Int) * (-24897299843 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (619875539472247824649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G024082P05AtanDown * q11EdgeS004G024082P05AtanDown) = N3.frac (619875539472247824649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P05AtanDown ^ 2) = (q11EdgeS004G024082P05AtanDown * q11EdgeS004G024082P05AtanDown) := pow_two q11EdgeS004G024082P05AtanDown
  have hBridge10 : (q11EdgeS004G024082P05AtanDown ^ 2) = N3.frac (619875539472247824649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (619875539472247824649 : Int) * (619875539472247824649 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (384245684436010270914770729507712651973201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P05AtanP1 * (q11EdgeS004G024082P05AtanDown ^ 2)) = N3.frac (384245684436010270914770729507712651973201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (384245684436010270914770729507712651973201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (384245684436010270914770729507712651973201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082P05AtanP1 * (q11EdgeS004G024082P05AtanDown ^ 2)) = q11EdgeS004G024082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P05AtanDown ^ 2) 1 q11EdgeS004G024082P05AtanP1 q11EdgeS004G024082P05AtanP2 q11EdgeS004G024082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1d200bd9f7217f5e : q11EdgeS004G024082P05AtanP3 = N3.frac (238184500929654966298501495895138217091603477992457989695231449) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G024082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P05AtanP3_exact : (q11EdgeS004G024082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G024082P05AtanP3 := by
  have hBridge1 : q11EdgeS004G024082P05AtanP3 = N3.frac (238184500929654966298501495895138217091603477992457989695231449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1d200bd9f7217f5e
  have hBridge2 : q11EdgeS004G024082P05AtanP2 = N3.frac (384245684436010270914770729507712651973201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ccd2ae697192df90
  have hBridge3 : q11EdgeS004G024082P05AtanDown = N3.frac (-24897299843) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24897299843 : Int) * (-24897299843 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (619875539472247824649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G024082P05AtanDown * q11EdgeS004G024082P05AtanDown) = N3.frac (619875539472247824649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P05AtanDown ^ 2) = (q11EdgeS004G024082P05AtanDown * q11EdgeS004G024082P05AtanDown) := pow_two q11EdgeS004G024082P05AtanDown
  have hBridge10 : (q11EdgeS004G024082P05AtanDown ^ 2) = N3.frac (619875539472247824649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (384245684436010270914770729507712651973201 : Int) * (619875539472247824649 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (238184500929654966298501495895138217091603477992457989695231449 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P05AtanP2 * (q11EdgeS004G024082P05AtanDown ^ 2)) = N3.frac (238184500929654966298501495895138217091603477992457989695231449) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (238184500929654966298501495895138217091603477992457989695231449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (238184500929654966298501495895138217091603477992457989695231449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082P05AtanP2 * (q11EdgeS004G024082P05AtanDown ^ 2)) = q11EdgeS004G024082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P05AtanDown ^ 2) 2 q11EdgeS004G024082P05AtanP2 q11EdgeS004G024082P05AtanP3 q11EdgeS004G024082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a0501a55c0a1dbd5 : q11EdgeS004G024082P05AtanP4 = N3.frac (147644746007697985747447725668911828824108144331543588342408871440718721278822186401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G024082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P05AtanP4_exact : (q11EdgeS004G024082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G024082P05AtanP4 := by
  have hBridge1 : q11EdgeS004G024082P05AtanP4 = N3.frac (147644746007697985747447725668911828824108144331543588342408871440718721278822186401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a0501a55c0a1dbd5
  have hBridge2 : q11EdgeS004G024082P05AtanP3 = N3.frac (238184500929654966298501495895138217091603477992457989695231449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1d200bd9f7217f5e
  have hBridge3 : q11EdgeS004G024082P05AtanDown = N3.frac (-24897299843) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24897299843 : Int) * (-24897299843 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (619875539472247824649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G024082P05AtanDown * q11EdgeS004G024082P05AtanDown) = N3.frac (619875539472247824649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P05AtanDown ^ 2) = (q11EdgeS004G024082P05AtanDown * q11EdgeS004G024082P05AtanDown) := pow_two q11EdgeS004G024082P05AtanDown
  have hBridge10 : (q11EdgeS004G024082P05AtanDown ^ 2) = N3.frac (619875539472247824649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (238184500929654966298501495895138217091603477992457989695231449 : Int) * (619875539472247824649 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (147644746007697985747447725668911828824108144331543588342408871440718721278822186401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P05AtanP3 * (q11EdgeS004G024082P05AtanDown ^ 2)) = N3.frac (147644746007697985747447725668911828824108144331543588342408871440718721278822186401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (147644746007697985747447725668911828824108144331543588342408871440718721278822186401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (147644746007697985747447725668911828824108144331543588342408871440718721278822186401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082P05AtanP3 * (q11EdgeS004G024082P05AtanDown ^ 2)) = q11EdgeS004G024082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P05AtanDown ^ 2) 3 q11EdgeS004G024082P05AtanP3 q11EdgeS004G024082P05AtanP4 q11EdgeS004G024082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8ed4d475e4c656ef : q11EdgeS004G024082P05AtanP5 = N3.frac (91521366581764797187402978000752050186805901730974703333840395569723369190499190765491070059750240398249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G024082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P05AtanP5_exact : (q11EdgeS004G024082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G024082P05AtanP5 := by
  have hBridge1 : q11EdgeS004G024082P05AtanP5 = N3.frac (91521366581764797187402978000752050186805901730974703333840395569723369190499190765491070059750240398249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8ed4d475e4c656ef
  have hBridge2 : q11EdgeS004G024082P05AtanP4 = N3.frac (147644746007697985747447725668911828824108144331543588342408871440718721278822186401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a0501a55c0a1dbd5
  have hBridge3 : q11EdgeS004G024082P05AtanDown = N3.frac (-24897299843) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24897299843 : Int) * (-24897299843 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (619875539472247824649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G024082P05AtanDown * q11EdgeS004G024082P05AtanDown) = N3.frac (619875539472247824649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P05AtanDown ^ 2) = (q11EdgeS004G024082P05AtanDown * q11EdgeS004G024082P05AtanDown) := pow_two q11EdgeS004G024082P05AtanDown
  have hBridge10 : (q11EdgeS004G024082P05AtanDown ^ 2) = N3.frac (619875539472247824649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (147644746007697985747447725668911828824108144331543588342408871440718721278822186401 : Int) * (619875539472247824649 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (91521366581764797187402978000752050186805901730974703333840395569723369190499190765491070059750240398249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P05AtanP4 * (q11EdgeS004G024082P05AtanDown ^ 2)) = N3.frac (91521366581764797187402978000752050186805901730974703333840395569723369190499190765491070059750240398249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (91521366581764797187402978000752050186805901730974703333840395569723369190499190765491070059750240398249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (91521366581764797187402978000752050186805901730974703333840395569723369190499190765491070059750240398249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082P05AtanP4 * (q11EdgeS004G024082P05AtanDown ^ 2)) = q11EdgeS004G024082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P05AtanDown ^ 2) 4 q11EdgeS004G024082P05AtanP4 q11EdgeS004G024082P05AtanP5 q11EdgeS004G024082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1c238dc7b8a81816 : q11EdgeS004G024082P05AtanP6 = N3.frac (56731856483108807504909215461539049461500917810614938398477079415609740392620197661734950570372469406196479011538889678639601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G024082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P05AtanP6_exact : (q11EdgeS004G024082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G024082P05AtanP6 := by
  have hBridge1 : q11EdgeS004G024082P05AtanP6 = N3.frac (56731856483108807504909215461539049461500917810614938398477079415609740392620197661734950570372469406196479011538889678639601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1c238dc7b8a81816
  have hBridge2 : q11EdgeS004G024082P05AtanP5 = N3.frac (91521366581764797187402978000752050186805901730974703333840395569723369190499190765491070059750240398249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8ed4d475e4c656ef
  have hBridge3 : q11EdgeS004G024082P05AtanDown = N3.frac (-24897299843) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24897299843 : Int) * (-24897299843 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (619875539472247824649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G024082P05AtanDown * q11EdgeS004G024082P05AtanDown) = N3.frac (619875539472247824649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P05AtanDown ^ 2) = (q11EdgeS004G024082P05AtanDown * q11EdgeS004G024082P05AtanDown) := pow_two q11EdgeS004G024082P05AtanDown
  have hBridge10 : (q11EdgeS004G024082P05AtanDown ^ 2) = N3.frac (619875539472247824649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (91521366581764797187402978000752050186805901730974703333840395569723369190499190765491070059750240398249 : Int) * (619875539472247824649 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (56731856483108807504909215461539049461500917810614938398477079415609740392620197661734950570372469406196479011538889678639601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P05AtanP5 * (q11EdgeS004G024082P05AtanDown ^ 2)) = N3.frac (56731856483108807504909215461539049461500917810614938398477079415609740392620197661734950570372469406196479011538889678639601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56731856483108807504909215461539049461500917810614938398477079415609740392620197661734950570372469406196479011538889678639601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (56731856483108807504909215461539049461500917810614938398477079415609740392620197661734950570372469406196479011538889678639601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082P05AtanP5 * (q11EdgeS004G024082P05AtanDown ^ 2)) = q11EdgeS004G024082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P05AtanDown ^ 2) 5 q11EdgeS004G024082P05AtanP5 q11EdgeS004G024082P05AtanP6 q11EdgeS004G024082P05AtanP5_exact hBridge19
def q11EdgeS004G024082P05AtanSeries : QI := ⟨((-269264559658843109397268916214394598854684068814212161951520717536351867624321994581728261156938896830293545643140798568477825164323703910941197019010619023959 : Rat) / (3465 * 2 ^ 520)), ((-269264559648026250669671047948990878001486118219974037280535466458135233842144198709705513489060549761115249971920660067989917673849476663461093168506937662889 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS004G024082P05AtanShifted : QI := ⟨((704199093806702547130738413963945622123986933626771525514642863921402821694978168322629791086049322606975800392869082095757727288041211959935739860786191806673113823948354393 : Rat) / (330448150634765625 * 2 ^ 520)), ((704199093807734123167143131429496998675081379210939639072449312641926170541790769775939966145664914245491332910175038794841634734898661284927864198432026772042842341863541927 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS004G024082P05AtanPositive : QI := ⟨((1077444981458457948369239070713995190319490375706900865380457020179044379780109357347798952908172574330406884474275199236714458762003807592541656722999892008225228406763074393 : Rat) / (330448150634765625 * 2 ^ 520)), ((1077444981459489524411314937407726632660382672440822794469478801244337338374701761096335679770059264635257682426535784888062277389112254740557249957611473417059848598726855847 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS004G024082P05AtanValue : QI := ⟨((1044464920369 : Rat) / 1099511627776), ((1044464920371 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_aaf8d6256f6bbf4e : q11EdgeS004G024082P05AtanSeries.lo = N3.frac (-269264559658843109397268916214394598854684068814212161951520717536351867624321994581728261156938896830293545643140798568477825164323703910941197019010619023959) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G024082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f71623b7a7aefa8b : q11EdgeS004G024082P05AtanSeries.hi = N3.frac (-269264559648026250669671047948990878001486118219974037280535466458135233842144198709705513489060549761115249971920660067989917673849476663461093168506937662889) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G024082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P05AtanSeries_exact : atser q11EdgeS004G024082P05AtanRatio = q11EdgeS004G024082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G024082P05AtanRatio q11EdgeS004G024082P05AtanDown q11EdgeS004G024082P05AtanUp q11EdgeS004G024082P05AtanH0 q11EdgeS004G024082P05AtanP6 q11EdgeS004G024082P05AtanSeries
    q11EdgeS004G024082P05AtanDown_exact q11EdgeS004G024082P05AtanUp_exact q11EdgeS004G024082P05AtanH0_exact q11EdgeS004G024082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082P05AtanDown = N3.frac (-24897299843) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G024082P05AtanUp = N3.frac (-12448649921) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G024082P05AtanH0 = N3.frac (8945967024614714473489829286295456230801819021618526050960356474406657463299476344951489140726118219924794391334266505905933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f493da976c6f6bf3
  have hBridge7 : q11EdgeS004G024082P05AtanP6 = N3.frac (56731856483108807504909215461539049461500917810614938398477079415609740392620197661734950570372469406196479011538889678639601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1c238dc7b8a81816
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-24897299843 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24897299842 rfl
  have hBridge11 : q11EdgeS004G024082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-24897299843 : Int) * (8945967024614714473489829286295456230801819021618526050960356474406657463299476344951489140726118219924794391334266505905933 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-222730423397423107796308154351780664466755500491057342254466693249468906379160830665142924426016588062933022871173914038011944253668519 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G024082P05AtanDown * q11EdgeS004G024082P05AtanH0) = N3.frac (-222730423397423107796308154351780664466755500491057342254466693249468906379160830665142924426016588062933022871173914038011944253668519) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G024082P05AtanDown) = N3.frac (24897299843) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-24897299843) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (24897299843 : Int) * (56731856483108807504909215461539049461500917810614938398477079415609740392620197661734950570372469406196479011538889678639601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1412470041510003445243893431839829348696196035550579209521858060773358921226453605602142551943347242998417900121139993184388058430882643 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G024082P05AtanDown) * q11EdgeS004G024082P05AtanP6) = N3.frac (1412470041510003445243893431839829348696196035550579209521858060773358921226453605602142551943347242998417900121139993184388058430882643) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1412470041510003445243893431839829348696196035550579209521858060773358921226453605602142551943347242998417900121139993184388058430882643 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (108651541654615649634145648603063796053553541196198400732450620059489147786650277354010965534103634076801376932395384091106773725452511 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G024082P05AtanDown) * q11EdgeS004G024082P05AtanP6) / (13 : Rat)) = N3.frac (108651541654615649634145648603063796053553541196198400732450620059489147786650277354010965534103634076801376932395384091106773725452511) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt33 : ((-222730423397423107796308154351780664466755500491057342254466693249468906379160830665142924426016588062933022871173914038011944253668519 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (108651541654615649634145648603063796053553541196198400732450620059489147786650277354010965534103634076801376932395384091106773725452511 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-269264559658843109397268916214394598854684068814212161951520717536351867624321994581728261156938896830293545643140798568477825164323703910941197019010619023959 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G024082P05AtanDown * q11EdgeS004G024082P05AtanH0) - (((-q11EdgeS004G024082P05AtanDown) * q11EdgeS004G024082P05AtanP6) / (13 : Rat))) = N3.frac (-269264559658843109397268916214394598854684068814212161951520717536351867624321994581728261156938896830293545643140798568477825164323703910941197019010619023959) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt38 : ((-222730423397423107796308154351780664466755500491057342254466693249468906379160830665142924426016588062933022871173914038011944253668519 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (108651541654615649634145648603063796053553541196198400732450620059489147786650277354010965534103634076801376932395384091106773725452511 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-269264559658843109396515961030728112402719439469392929844869591495862212707246111784716001362777410408230249651989460384325591622182203899189827077093233122729 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G024082P05AtanDown * q11EdgeS004G024082P05AtanH0) + (((-q11EdgeS004G024082P05AtanDown) * q11EdgeS004G024082P05AtanP6) / (13 : Rat))) = N3.frac (-269264559658843109396515961030728112402719439469392929844869591495862212707246111784716001362777410408230249651989460384325591622182203899189827077093233122729) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-12448649921 : Int) * 1099511627776 - (-24897299843 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G024082P05AtanUp - q11EdgeS004G024082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt48 : ((-269264559658843109396515961030728112402719439469392929844869591495862212707246111784716001362777410408230249651989460384325591622182203899189827077093233122729 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-269264559648026250669671047948990878001486118219974037280535466458135233842144198709705513489060549761115249971920660067989917673849476663461093168506937662889 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G024082P05AtanDown * q11EdgeS004G024082P05AtanH0) + (((-q11EdgeS004G024082P05AtanDown) * q11EdgeS004G024082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G024082P05AtanUp - q11EdgeS004G024082P05AtanDown)) = N3.frac (-269264559648026250669671047948990878001486118219974037280535466458135233842144198709705513489060549761115249971920660067989917673849476663461093168506937662889) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G024082P05AtanSeries.lo = N3.frac (-269264559658843109397268916214394598854684068814212161951520717536351867624321994581728261156938896830293545643140798568477825164323703910941197019010619023959) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aaf8d6256f6bbf4e
  have hBridge53 : q11EdgeS004G024082P05AtanSeries.hi = N3.frac (-269264559648026250669671047948990878001486118219974037280535466458135233842144198709705513489060549761115249971920660067989917673849476663461093168506937662889) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f71623b7a7aefa8b
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt56 : (-269264559658843109397268916214394598854684068814212161951520717536351867624321994581728261156938896830293545643140798568477825164323703910941197019010619023959 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-269264559658843109397268916214394598854684068814212161951520717536351867624321994581728261156938896830293545643140798568477825164323703910941197019010619023959 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G024082P05AtanDown * q11EdgeS004G024082P05AtanH0) - (((-q11EdgeS004G024082P05AtanDown) * q11EdgeS004G024082P05AtanP6) / (13 : Rat))) = q11EdgeS004G024082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt60 : (-269264559648026250669671047948990878001486118219974037280535466458135233842144198709705513489060549761115249971920660067989917673849476663461093168506937662889 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-269264559648026250669671047948990878001486118219974037280535466458135233842144198709705513489060549761115249971920660067989917673849476663461093168506937662889 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G024082P05AtanDown * q11EdgeS004G024082P05AtanH0) + (((-q11EdgeS004G024082P05AtanDown) * q11EdgeS004G024082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G024082P05AtanUp - q11EdgeS004G024082P05AtanDown)) = q11EdgeS004G024082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_06c559f43178253b : q11EdgeS004G024082P05AtanShifted.lo = N3.frac (704199093806702547130738413963945622123986933626771525514642863921402821694978168322629791086049322606975800392869082095757727288041211959935739860786191806673113823948354393) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G024082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0db130da1215178c : q11EdgeS004G024082P05AtanShifted.hi = N3.frac (704199093807734123167143131429496998675081379210939639072449312641926170541790769775939966145664914245491332910175038794841634734898661284927864198432026772042842341863541927) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G024082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P05AtanShifted_exact : atanS q11EdgeS004G024082P05AtanReduced = q11EdgeS004G024082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G024082P05AtanReduced q11EdgeS004G024082P05AtanRatio q11EdgeS004G024082P05AtanIndex q11EdgeS004G024082P05AtanSeries q11EdgeS004G024082P05AtanShifted
    q11EdgeS004G024082P05AtanIndex_exact q11EdgeS004G024082P05AtanRatio_exact q11EdgeS004G024082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G024082P05AtanSeries.lo = N3.frac (-269264559658843109397268916214394598854684068814212161951520717536351867624321994581728261156938896830293545643140798568477825164323703910941197019010619023959) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aaf8d6256f6bbf4e
  have hBridge9 : q11EdgeS004G024082P05AtanSeries.hi = N3.frac (-269264559648026250669671047948990878001486118219974037280535466458135233842144198709705513489060549761115249971920660067989917673849476663461093168506937662889) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f71623b7a7aefa8b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((643501108793284386802 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-269264559658843109397268916214394598854684068814212161951520717536351867624321994581728261156938896830293545643140798568477825164323703910941197019010619023959 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (704199093806702547130738413963945622123986933626771525514642863921402821694978168322629791086049322606975800392869082095757727288041211959935739860786191806673113823948354393 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G024082P05AtanSeries.lo) = N3.frac (704199093806702547130738413963945622123986933626771525514642863921402821694978168322629791086049322606975800392869082095757727288041211959935739860786191806673113823948354393) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((643501108793284386803 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-269264559648026250669671047948990878001486118219974037280535466458135233842144198709705513489060549761115249971920660067989917673849476663461093168506937662889 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (704199093807734123167143131429496998675081379210939639072449312641926170541790769775939966145664914245491332910175038794841634734898661284927864198432026772042842341863541927 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G024082P05AtanSeries.hi) = N3.frac (704199093807734123167143131429496998675081379210939639072449312641926170541790769775939966145664914245491332910175038794841634734898661284927864198432026772042842341863541927) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G024082P05AtanShifted.lo = N3.frac (704199093806702547130738413963945622123986933626771525514642863921402821694978168322629791086049322606975800392869082095757727288041211959935739860786191806673113823948354393) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_06c559f43178253b
  have hBridge21 : q11EdgeS004G024082P05AtanShifted.hi = N3.frac (704199093807734123167143131429496998675081379210939639072449312641926170541790769775939966145664914245491332910175038794841634734898661284927864198432026772042842341863541927) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0db130da1215178c
  have hInt22 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (704199093806702547130738413963945622123986933626771525514642863921402821694978168322629791086049322606975800392869082095757727288041211959935739860786191806673113823948354393 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (704199093806702547130738413963945622123986933626771525514642863921402821694978168322629791086049322606975800392869082095757727288041211959935739860786191806673113823948354393 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G024082P05AtanSeries.lo) = q11EdgeS004G024082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (704199093807734123167143131429496998675081379210939639072449312641926170541790769775939966145664914245491332910175038794841634734898661284927864198432026772042842341863541927 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (704199093807734123167143131429496998675081379210939639072449312641926170541790769775939966145664914245491332910175038794841634734898661284927864198432026772042842341863541927 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G024082P05AtanSeries.hi) = q11EdgeS004G024082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G024082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_8b2c54df5773e057 : q11EdgeS004G024082P05AtanPositive.lo = N3.frac (1077444981458457948369239070713995190319490375706900865380457020179044379780109357347798952908172574330406884474275199236714458762003807592541656722999892008225228406763074393) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G024082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cdbce06e6614e8af : q11EdgeS004G024082P05AtanPositive.hi = N3.frac (1077444981459489524411314937407726632660382672440822794469478801244337338374701761096335679770059264635257682426535784888062277389112254740557249957611473417059848598726855847) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G024082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P05AtanPositive_exact : atanP q11EdgeS004G024082P05AtanMagnitude = q11EdgeS004G024082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G024082P05AtanMagnitude q11EdgeS004G024082P05AtanReduced q11EdgeS004G024082P05AtanShifted q11EdgeS004G024082P05AtanPositive
    q11EdgeS004G024082P05AtanReduced_exact q11EdgeS004G024082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082P05AtanMagnitude = N3.frac (3373323079276216878037) (2412633226975000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2412633226975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2412633226974999999999 rfl
  have hInt7 : (1 : Int) * 2412633226975000000000 < (3373323079276216878037 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 960689852301216878036 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G024082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G024082P05AtanShifted.lo = N3.frac (704199093806702547130738413963945622123986933626771525514642863921402821694978168322629791086049322606975800392869082095757727288041211959935739860786191806673113823948354393) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_06c559f43178253b
  have hBridge24 : q11EdgeS004G024082P05AtanShifted.hi = N3.frac (704199093807734123167143131429496998675081379210939639072449312641926170541790769775939966145664914245491332910175038794841634734898661284927864198432026772042842341863541927) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0db130da1215178c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (704199093807734123167143131429496998675081379210939639072449312641926170541790769775939966145664914245491332910175038794841634734898661284927864198432026772042842341863541927 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1077444981458457948369239070713995190319490375706900865380457020179044379780109357347798952908172574330406884474275199236714458762003807592541656722999892008225228406763074393 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G024082P05AtanShifted.hi) = N3.frac (1077444981458457948369239070713995190319490375706900865380457020179044379780109357347798952908172574330406884474275199236714458762003807592541656722999892008225228406763074393) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (704199093806702547130738413963945622123986933626771525514642863921402821694978168322629791086049322606975800392869082095757727288041211959935739860786191806673113823948354393 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1077444981459489524411314937407726632660382672440822794469478801244337338374701761096335679770059264635257682426535784888062277389112254740557249957611473417059848598726855847 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G024082P05AtanShifted.lo) = N3.frac (1077444981459489524411314937407726632660382672440822794469478801244337338374701761096335679770059264635257682426535784888062277389112254740557249957611473417059848598726855847) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G024082P05AtanPositive.lo = N3.frac (1077444981458457948369239070713995190319490375706900865380457020179044379780109357347798952908172574330406884474275199236714458762003807592541656722999892008225228406763074393) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8b2c54df5773e057
  have hBridge46 : q11EdgeS004G024082P05AtanPositive.hi = N3.frac (1077444981459489524411314937407726632660382672440822794469478801244337338374701761096335679770059264635257682426535784888062277389112254740557249957611473417059848598726855847) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cdbce06e6614e8af
  have hInt47 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (1077444981458457948369239070713995190319490375706900865380457020179044379780109357347798952908172574330406884474275199236714458762003807592541656722999892008225228406763074393 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1077444981458457948369239070713995190319490375706900865380457020179044379780109357347798952908172574330406884474275199236714458762003807592541656722999892008225228406763074393 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G024082P05AtanShifted.hi) = q11EdgeS004G024082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (1077444981459489524411314937407726632660382672440822794469478801244337338374701761096335679770059264635257682426535784888062277389112254740557249957611473417059848598726855847 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1077444981459489524411314937407726632660382672440822794469478801244337338374701761096335679770059264635257682426535784888062277389112254740557249957611473417059848598726855847 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G024082P05AtanShifted.lo) = q11EdgeS004G024082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G024082P05AtanValue_exact : atanI q11EdgeS004G024082P05AtanArgument = q11EdgeS004G024082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G024082P05AtanArgument q11EdgeS004G024082P05AtanMagnitude q11EdgeS004G024082P05AtanPositive q11EdgeS004G024082P05AtanValue
    q11EdgeS004G024082P05AtanMagnitude_exact q11EdgeS004G024082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082P05AtanArgument = N3.frac (3373323079276216878037) (2412633226975000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2412633226975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2412633226974999999999 rfl
  have hInt7 : (0 : Int) * 2412633226975000000000 ≤ (3373323079276216878037 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3373323079276216878037 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G024082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G024082P05AtanPositive.lo = N3.frac (1077444981458457948369239070713995190319490375706900865380457020179044379780109357347798952908172574330406884474275199236714458762003807592541656722999892008225228406763074393) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8b2c54df5773e057
  have hBridge10 : q11EdgeS004G024082P05AtanPositive.hi = N3.frac (1077444981459489524411314937407726632660382672440822794469478801244337338374701761096335679770059264635257682426535784888062277389112254740557249957611473417059848598726855847) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cdbce06e6614e8af
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (1044464920369 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) ≤ (1077444981458457948369239070713995190319490375706900865380457020179044379780109357347798952908172574330406884474275199236714458762003807592541656722999892008225228406763074393 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 109592147428676580255615699470274237928277397521868029794793581465080067966670167580260704692448170037656979146668038030307306744776184118274701992423170349462973017613139968 rfl
  have hInt13 : (1077444981458457948369239070713995190319490375706900865380457020179044379780109357347798952908172574330406884474275199236714458762003807592541656722999892008225228406763074393 : Int) * 1099511627776 < ((1044464920369 : Int)+1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1024637698207336577703954530480488868314789071432053919761166877580230292487549565686792382298477620415125256903531526574386472648373104574703632817295613650537026982386860031 rfl
  have hBridge14 : (rdn q11EdgeS004G024082P05AtanPositive.lo) = N3.frac (1044464920369) 1099511627776 := root129_rdn_cert (1044464920369 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1044464920371 : Int)-1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) < (1077444981459489524411314937407726632660382672440822794469478801244337338374701761096335679770059264635257682426535784888062277389112254740557249957611473417059848598726855847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 109592154990223076806686893146288201898919537740329390857789365071032824310671164345346809257220904887398811536977740464435811145916621043369305111996980798277913541473206271 rfl
  have hInt17 : (1077444981459489524411314937407726632660382672440822794469478801244337338374701761096335679770059264635257682426535784888062277389112254740557249957611473417059848598726855847 : Int) * 1099511627776 ≤ (1044464920371 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1024637690645790081152883336804474904344146931213592558698171093974277536143548568921706277733704885565383424513221824140257968247232667649609029697721803201722086458526793728 rfl
  have hBridge18 : (rup q11EdgeS004G024082P05AtanPositive.hi) = N3.frac (1044464920371) 1099511627776 := root129_rup_cert (1044464920371 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G024082P05AtanValue.lo = N3.frac (1044464920369) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G024082P05AtanValue.hi = N3.frac (1044464920371) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1044464920369 : Int) * 1099511627776 = (1044464920369 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G024082P05AtanPositive.lo) = q11EdgeS004G024082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1044464920371 : Int) * 1099511627776 = (1044464920371 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G024082P05AtanPositive.hi) = q11EdgeS004G024082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G024082P05 : EV := ⟨⟨((13918573947 : Rat) / 549755813888), ((27837147897 : Rat) / 1099511627776)⟩, ⟨((753588903043 : Rat) / 2199023255552), ((753588903045 : Rat) / 2199023255552)⟩, ⟨((1044464920369 : Rat) / 1099511627776), ((1044464920371 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G024082P05AtU_exact : edge q11EdgeS004G024082P05U q11EdgeS004G024082Y = q11EdgeS004G024082P05 := by
  refine q11Edge082_exact q11EdgeS004G024082P05U q11EdgeS004G024082Y q11EdgeS004G024082P05LogArgument q11EdgeS004G024082P05AtanArgument q11EdgeS004G024082P05LogValue q11EdgeS004G024082P05AtanValue q11EdgeS004G024082P05
    q11EdgeS004G024082P05LogArgument_exact q11EdgeS004G024082P05AtanArgument_exact q11EdgeS004G024082P05LogValue_exact q11EdgeS004G024082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082P05U = N3.frac (3373323079276216878037) (2943988412723159502500) := rfl
  have hBridge5 : q11EdgeS004G024082Y = N3.frac (965053290790000000) (1177595365089263801) := rfl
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
  have hInt17 : 0 < (2943988412723159502500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2943988412723159502499 rfl
  have hInt18 : (0 : Int) * 2943988412723159502500 ≤ (3373323079276216878037 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3373323079276216878037 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G024082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1177595365089263801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1177595365089263800 rfl
  have hInt22 : (0 : Int) * 1177595365089263801 ≤ (965053290790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 965053290790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G024082P05LogValue.lo = N3.frac (753588903043) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G024082P05LogValue.hi = N3.frac (753588903045) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (753588903043 : Int) * (2199023255552 : Int) = (753588903043 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P05LogValue.lo) = N3.frac (753588903043) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (753588903045 : Int) * (2199023255552 : Int) = (753588903045 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P05LogValue.hi) = N3.frac (753588903045) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G024082P05AtanValue.lo = N3.frac (1044464920369) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G024082P05AtanValue.hi = N3.frac (1044464920371) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((753588903043 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1445434352509 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1445434352509) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2943988412723159502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6473898983653847226894914682880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3373323079276216878037 : Int) * (-1445434352509 : Int) * (6473898983653847226894914682880000 : Int) = (-4875917060897284619468468517944833 : Int) * 2943988412723159502500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G024082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P05LogValue.lo) - (1 : Rat))) = N3.frac (-4875917060897284619468468517944833) (6473898983653847226894914682880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10115467161959136292023304192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (965053290790000000 : Int) * (1044464920369 : Int) * (10115467161959136292023304192 : Int) = (7874721160287646492980546875 : Int) * 1177595365089263801 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G024082Y * q11EdgeS004G024082P05AtanValue.lo) = N3.frac (7874721160287646492980546875) (10115467161959136292023304192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6473898983653847226894914682880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10115467161959136292023304192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (6473898983653847226894914682880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4875917060897284619468468517944833 : Int) * 10115467161959136292023304192 + (7874721160287646492980546875 : Int) * 6473898983653847226894914682880000) * (6473898983653847226894914682880000 : Int) = (163904481686809136039081482055167 : Int) * 6473898983653847226894914682880000 * 10115467161959136292023304192 := rfl
  have hBridge57 : ((q11EdgeS004G024082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082P05AtanValue.lo)) = N3.frac (163904481686809136039081482055167) (6473898983653847226894914682880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((753588903045 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1445434352507 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1445434352507) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2943988412723159502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (6473898983653847226894914682880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3373323079276216878037 : Int) * (-1445434352507 : Int) * (6473898983653847226894914682880000 : Int) = (-4875917060890537973309916084188759 : Int) * 2943988412723159502500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G024082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P05LogValue.hi) - (1 : Rat))) = N3.frac (-4875917060890537973309916084188759) (6473898983653847226894914682880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10115467161959136292023304192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (965053290790000000 : Int) * (1044464920371 : Int) * (10115467161959136292023304192 : Int) = (7874721160302725450649140625 : Int) * 1177595365089263801 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G024082Y * q11EdgeS004G024082P05AtanValue.hi) = N3.frac (7874721160302725450649140625) (10115467161959136292023304192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6473898983653847226894914682880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10115467161959136292023304192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (6473898983653847226894914682880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4875917060890537973309916084188759 : Int) * 10115467161959136292023304192 + (7874721160302725450649140625 : Int) * 6473898983653847226894914682880000) * (6473898983653847226894914682880000 : Int) = (163904481703206315105533915811241 : Int) * 6473898983653847226894914682880000 * 10115467161959136292023304192 := rfl
  have hBridge77 : ((q11EdgeS004G024082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082P05AtanValue.hi)) = N3.frac (163904481703206315105533915811241) (6473898983653847226894914682880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (6473898983653847226894914682880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (27837147894 : Int) * 6473898983653847226894914682880000 ≤ (163904481686809136039081482055167 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 456661636603191062532532146798592 rfl
  have hInt80 : (163904481686809136039081482055167 : Int) * 1099511627776 < ((27837147894 : Int)+1) * 6473898983653847226894914682880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6017237347050656164362382536081407 rfl
  have hBridge81 : (rdn ((q11EdgeS004G024082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082P05AtanValue.lo))) = N3.frac (27837147894) 1099511627776 := root129_rdn_cert (27837147894 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6473898983653847226894914682880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((27837147897 : Int)-1) * 6473898983653847226894914682880000 < (163904481703206315105533915811241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5537752715585164121560436248150015 rfl
  have hInt84 : (163904481703206315105533915811241 : Int) * 1099511627776 ≤ (27837147897 : Int) * 6473898983653847226894914682880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 936146268068683105334478434729984 rfl
  have hBridge85 : (rup ((q11EdgeS004G024082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082P05AtanValue.hi))) = N3.frac (27837147897) 1099511627776 := root129_rup_cert (27837147897 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G024082P05.g.lo = N3.frac (13918573947) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (27837147894 : Int) * 549755813888 = (13918573947 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G024082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082P05AtanValue.lo))) = q11EdgeS004G024082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G024082P05.g.hi = N3.frac (27837147897) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (27837147897 : Int) * 1099511627776 = (27837147897 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G024082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082P05AtanValue.hi))) = q11EdgeS004G024082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G024082P05.l.lo = N3.frac (753588903043) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (753588903043 : Int) * 2199023255552 = (753588903043 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P05LogValue.lo) = q11EdgeS004G024082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G024082P05.l.hi = N3.frac (753588903045) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (753588903045 : Int) * 2199023255552 = (753588903045 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P05LogValue.hi) = q11EdgeS004G024082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G024082P05.a.lo = N3.frac (1044464920369) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1044464920369 : Int) * 1099511627776 = (1044464920369 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G024082P05AtanValue.lo = q11EdgeS004G024082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G024082P05.a.hi = N3.frac (1044464920371) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1044464920371 : Int) * 1099511627776 = (1044464920371 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G024082P05AtanValue.hi = q11EdgeS004G024082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G024082P05_exact : edge (q11EdgeS004G024082X - pinnedEdge 5) q11EdgeS004G024082Y = q11EdgeS004G024082P05 := by
  rw [q11EdgeS004G024082P05U_exact]
  exact q11EdgeS004G024082P05AtU_exact

end Li2Lean.P0.Q11Data
end
