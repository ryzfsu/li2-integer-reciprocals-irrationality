/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G024.Coordinates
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
def q11EdgeS001G024082P00U : Rat := ((2694273703833741059679 : Rat) / 1253064208311491605000)
def q11EdgeS001G024082P00LogArgument : Rat := ((7279197059677851841329715797268661839583041 : Rat) / 1570169910151305226732974699985476025000000)
def q11EdgeS001G024082P00AtanArgument : Rat := ((2694273703833741059679 : Rat) / 141726033275000000000)
theorem q11EdgeS001G024082P00U_exact : q11EdgeS001G024082X - pinnedEdge 0 = q11EdgeS001G024082P00U := by
  have hBridge1 : q11EdgeS001G024082X = N3.frac (3007539755911613960929) (1253064208311491605000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007539755911613960929 : Int) * 32 - (8 : Int) * 1253064208311491605000) * (1253064208311491605000 : Int) = (2694273703833741059679 : Int) * 1253064208311491605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G024082X - pinnedEdge 0) = N3.frac (2694273703833741059679) (1253064208311491605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G024082P00U = N3.frac (2694273703833741059679) (1253064208311491605000) := rfl
  have hInt9 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2694273703833741059679 : Int) * 1253064208311491605000 = (2694273703833741059679 : Int) * 1253064208311491605000 := rfl
  have hBridge12 : (q11EdgeS001G024082X - pinnedEdge 0) = q11EdgeS001G024082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G024082P00LogArgument_exact : q11EdgeS001G024082P00U ^ 2 + q11EdgeS001G024082Y ^ 2 = q11EdgeS001G024082P00LogArgument := by
  have hBridge1 : q11EdgeS001G024082P00U = N3.frac (2694273703833741059679) (1253064208311491605000) := rfl
  have hInt2 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2694273703833741059679 : Int) * (2694273703833741059679 : Int) * (1570169910151305226732974699985476025000000 : Int) = (7259110791169985434104090797268661839583041 : Int) * 1253064208311491605000 * 1253064208311491605000 := rfl
  have hBridge6 : (q11EdgeS001G024082P00U * q11EdgeS001G024082P00U) = N3.frac (7259110791169985434104090797268661839583041) (1570169910151305226732974699985476025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P00U ^ 2) = (q11EdgeS001G024082P00U * q11EdgeS001G024082P00U) := pow_two q11EdgeS001G024082P00U
  have hBridge8 : (q11EdgeS001G024082P00U ^ 2) = N3.frac (7259110791169985434104090797268661839583041) (1570169910151305226732974699985476025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082Y = N3.frac (28345206655000000) (250612841662298321) := rfl
  have hInt10 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62806796406052209069318987999419041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28345206655000000 : Int) * (28345206655000000 : Int) * (62806796406052209069318987999419041 : Int) = (803450740314656289025000000000000 : Int) * 250612841662298321 * 250612841662298321 := rfl
  have hBridge14 : (q11EdgeS001G024082Y * q11EdgeS001G024082Y) = N3.frac (803450740314656289025000000000000) (62806796406052209069318987999419041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G024082Y ^ 2) = (q11EdgeS001G024082Y * q11EdgeS001G024082Y) := pow_two q11EdgeS001G024082Y
  have hBridge16 : (q11EdgeS001G024082Y ^ 2) = N3.frac (803450740314656289025000000000000) (62806796406052209069318987999419041) := hBridge15.trans hBridge14
  have hInt17 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62806796406052209069318987999419041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((7259110791169985434104090797268661839583041 : Int) * 62806796406052209069318987999419041 + (803450740314656289025000000000000 : Int) * 1570169910151305226732974699985476025000000) * (1570169910151305226732974699985476025000000 : Int) = (7279197059677851841329715797268661839583041 : Int) * 1570169910151305226732974699985476025000000 * 62806796406052209069318987999419041 := rfl
  have hBridge21 : ((q11EdgeS001G024082P00U ^ 2) + (q11EdgeS001G024082Y ^ 2)) = N3.frac (7279197059677851841329715797268661839583041) (1570169910151305226732974699985476025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G024082P00LogArgument = N3.frac (7279197059677851841329715797268661839583041) (1570169910151305226732974699985476025000000) := rfl
  have hInt23 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7279197059677851841329715797268661839583041 : Int) * 1570169910151305226732974699985476025000000 = (7279197059677851841329715797268661839583041 : Int) * 1570169910151305226732974699985476025000000 := rfl
  have hBridge26 : ((q11EdgeS001G024082P00U ^ 2) + (q11EdgeS001G024082Y ^ 2)) = q11EdgeS001G024082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G024082P00AtanArgument_exact : q11EdgeS001G024082P00U / q11EdgeS001G024082Y = q11EdgeS001G024082P00AtanArgument := by
  have hBridge1 : q11EdgeS001G024082P00U = N3.frac (2694273703833741059679) (1253064208311491605000) := rfl
  have hBridge2 : q11EdgeS001G024082Y = N3.frac (28345206655000000) (250612841662298321) := rfl
  have hInt3 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (28345206655000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2694273703833741059679 : Int) * 250612841662298321 * (141726033275000000000 : Int) = (2694273703833741059679 : Int) * 1253064208311491605000 * (28345206655000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G024082P00U / q11EdgeS001G024082Y) = N3.frac (2694273703833741059679) (141726033275000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G024082P00AtanArgument = N3.frac (2694273703833741059679) (141726033275000000000) := rfl
  have hInt10 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2694273703833741059679 : Int) * 141726033275000000000 = (2694273703833741059679 : Int) * 141726033275000000000 := rfl
  have hBridge13 : (q11EdgeS001G024082P00U / q11EdgeS001G024082Y) = q11EdgeS001G024082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G024082P00LogK : Int := 2
def q11EdgeS001G024082P00LogDown : Rat := ((318578651753 : Rat) / 274877906944)
def q11EdgeS001G024082P00LogUp : Rat := ((1274314607013 : Rat) / 1099511627776)
def q11EdgeS001G024082P00LogY : Rat := ((43700744809 : Rat) / 593456558697)
theorem q11EdgeS001G024082P00LogK_exact : logRed q11EdgeS001G024082P00LogArgument = q11EdgeS001G024082P00LogK := by
  have hBridge1 : q11EdgeS001G024082P00LogArgument = N3.frac (7279197059677851841329715797268661839583041) (1570169910151305226732974699985476025000000) := rfl
  have hInt2 : (1570169910151305226732974699985476025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (599374192801272630108390450540881116754561 : Int) * 7279197059677851841329715797268661839583041 + (-2778656522252030893692035446033391121020455 : Int) * 1570169910151305226732974699985476025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G024082P00LogArgument.num = (7279197059677851841329715797268661839583041 : Int) ∧ q11EdgeS001G024082P00LogArgument.den = (1570169910151305226732974699985476025000000 : Nat) := N3.canonical hInt2 (599374192801272630108390450540881116754561) (-2778656522252030893692035446033391121020455) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 7279197059677851841329715797268661839583041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (7279197059677851841329715797268661839583041 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 7279197059677851841329715797268661839583041 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1570169910151305226732974699985476025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1570169910151305226732974699985476025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1570169910151305226732974699985476025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6280679640605220906931898799941904100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7279197059677851841329715797268661839583041 : Int) * 1 * (6280679640605220906931898799941904100000000 : Int) = (7279197059677851841329715797268661839583041 : Int) * 1570169910151305226732974699985476025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G024082P00LogArgument / pow2z (2 : Int)) = N3.frac (7279197059677851841329715797268661839583041) (6280679640605220906931898799941904100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6280679640605220906931898799941904100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6280679640605220906931898799941904099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (7279197059677851841329715797268661839583041 : Int) * 3 ≤ (4 : Int) * 6280679640605220906931898799941904100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3285127383387328103738447807961630881250877 rfl
  have hBridge42 : (q11EdgeS001G024082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6280679640605220906931898799941904100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6280679640605220906931898799941904099999999 rfl
  have hInt45 : (2 : Int) * 6280679640605220906931898799941904100000000 ≤ (7279197059677851841329715797268661839583041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9276231897823113710125349791922177318749123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G024082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G024082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G024082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7279197059677851841329715797268661839583041 : Int) - (Nat.log2 1570169910151305226732974699985476025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G024082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G024082P00LogDown_exact : rdn (q11EdgeS001G024082P00LogArgument / pow2z q11EdgeS001G024082P00LogK) = q11EdgeS001G024082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G024082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G024082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G024082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P00LogArgument = N3.frac (7279197059677851841329715797268661839583041) (1570169910151305226732974699985476025000000) := rfl
  have hInt10 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6280679640605220906931898799941904100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7279197059677851841329715797268661839583041 : Int) * 1 * (6280679640605220906931898799941904100000000 : Int) = (7279197059677851841329715797268661839583041 : Int) * 1570169910151305226732974699985476025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P00LogArgument / pow2z q11EdgeS001G024082P00LogK) = N3.frac (7279197059677851841329715797268661839583041) (6280679640605220906931898799941904100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6280679640605220906931898799941904100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1274314607012 : Int) * 6280679640605220906931898799941904100000000 ≤ (7279197059677851841329715797268661839583041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2556414383025842679406062410752449834146816 rfl
  have hInt18 : (7279197059677851841329715797268661839583041 : Int) * 1099511627776 < ((1274314607012 : Int)+1) * 6280679640605220906931898799941904100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3724265257579378227525836389189454265853183 rfl
  have hBridge19 : (rdn (q11EdgeS001G024082P00LogArgument / pow2z q11EdgeS001G024082P00LogK)) = N3.frac (1274314607012) 1099511627776 := root129_rdn_cert (1274314607012 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G024082P00LogDown = N3.frac (318578651753) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1274314607012 : Int) * 274877906944 = (318578651753 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G024082P00LogArgument / pow2z q11EdgeS001G024082P00LogK)) = q11EdgeS001G024082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G024082P00LogUp_exact : rup (q11EdgeS001G024082P00LogArgument / pow2z q11EdgeS001G024082P00LogK) = q11EdgeS001G024082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G024082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G024082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G024082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P00LogArgument = N3.frac (7279197059677851841329715797268661839583041) (1570169910151305226732974699985476025000000) := rfl
  have hInt10 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6280679640605220906931898799941904100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7279197059677851841329715797268661839583041 : Int) * 1 * (6280679640605220906931898799941904100000000 : Int) = (7279197059677851841329715797268661839583041 : Int) * 1570169910151305226732974699985476025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P00LogArgument / pow2z q11EdgeS001G024082P00LogK) = N3.frac (7279197059677851841329715797268661839583041) (6280679640605220906931898799941904100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6280679640605220906931898799941904100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1274314607013 : Int)-1) * 6280679640605220906931898799941904100000000 < (7279197059677851841329715797268661839583041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2556414383025842679406062410752449834146815 rfl
  have hInt18 : (7279197059677851841329715797268661839583041 : Int) * 1099511627776 ≤ (1274314607013 : Int) * 6280679640605220906931898799941904100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3724265257579378227525836389189454265853184 rfl
  have hBridge19 : (rup (q11EdgeS001G024082P00LogArgument / pow2z q11EdgeS001G024082P00LogK)) = N3.frac (1274314607013) 1099511627776 := root129_rup_cert (1274314607013 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G024082P00LogUp = N3.frac (1274314607013) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1274314607013 : Int) * 1099511627776 = (1274314607013 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G024082P00LogArgument / pow2z q11EdgeS001G024082P00LogK)) = q11EdgeS001G024082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G024082P00LogY_exact : logCoordinate q11EdgeS001G024082P00LogDown = q11EdgeS001G024082P00LogY := by
  have hBridge1 : q11EdgeS001G024082P00LogDown = N3.frac (318578651753) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((318578651753 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (43700744809 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G024082P00LogDown - (1 : Rat)) = N3.frac (43700744809) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((318578651753 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (593456558697 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G024082P00LogDown + (1 : Rat)) = N3.frac (593456558697) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (593456558697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (593456558697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43700744809 : Int) * 274877906944 * (593456558697 : Int) = (43700744809 : Int) * 274877906944 * (593456558697 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G024082P00LogDown - (1 : Rat)) / (q11EdgeS001G024082P00LogDown + (1 : Rat))) = N3.frac (43700744809) (593456558697) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G024082P00LogDown = ((q11EdgeS001G024082P00LogDown - (1 : Rat)) / (q11EdgeS001G024082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G024082P00LogDown = N3.frac (43700744809) (593456558697) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G024082P00LogY = N3.frac (43700744809) (593456558697) := rfl
  have hInt23 : (593456558697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (593456558697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43700744809 : Int) * 593456558697 = (43700744809 : Int) * 593456558697 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G024082P00LogDown = q11EdgeS001G024082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G024082P00LogH0 : Rat := ((2089954863585752198563766666467376196239657532845201158306665223661352811319837389544733606872343732531508963807420473548 : Rat) / 2086171790025017217371342025254018207353741611891229308677051150691136956843539238764406814167704858229544495447947398865)
def q11EdgeS001G024082P00LogH1 : Rat := ((1980920782435620740575864802945387518680168917728238493558931951111365531259925869299931635796043 : Rat) / 5923415543542565769055269647309355923741697074502461247859937835579283531907568745948266969473985)
def q11EdgeS001G024082P00LogH2 : Rat := ((3376838526938644677900633088634661785949098085131078647636157682758170208 : Rat) / 16818773923244792292575564469576491247003762097980542798033270713844959665)
def q11EdgeS001G024082P00LogH3 : Rat := ((1370201059935820317544098350898853911841761343255 : Rat) / 9550947564014552417212440514018372025201164877037)
def q11EdgeS001G024082P00LogH4 : Rat := ((432365039281899548192692 : Rat) / 3874097557665343869715899)
def q11EdgeS001G024082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G024082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G024082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G024082P00LogP1 : Rat := ((1909755096861340446481 : Rat) / 352190687060485806337809)
def q11EdgeS001G024082P00LogP2 : Rat := ((3647164529987867830857917399096088425283361 : Rat) / 124038280052137044379382344337900935392222920481)
def q11EdgeS001G024082P00LogP3 : Rat := ((6965191050236225732804790395815196225662756983811882372680302641 : Rat) / 43685127073363096863832634985912964277931849605144267007878625230766129)
def q11EdgeS001G024082P00LogP4 : Rat := ((13301809108801624866066218804834307634146497958221316997148706799669514049473143456321 : Rat) / 15385494918292378620922778304699625775952459933772626617818020352153983199759918820644849271361)
def q11EdgeS001G024082P00LogP5 : Rat := ((25403197743010507737830503104979097171410398825089006583833064347414606890604031685465582869302093661656401 : Rat) / 5418628026039005759406083182477969369749978212704491710849483508288667420372829191595861854981051579816998689475188049)
def q11EdgeS001G024082P00LogP6 : Rat := ((48513886366290817219879037520955084635323747035401060089541188606254480135540264426637341792997571440821182034168700587351574881 : Rat) / 1908390327415881412601804713660591913871636453329766869133625961385897568128525413160479059825600114825174619626464699791750639438256293644641)
theorem q11EdgeS001G024082P00LogH6_exact : hsum (q11EdgeS001G024082P00LogY ^ 2) 6 0 = q11EdgeS001G024082P00LogH6 := by
  have hBridge1 : q11EdgeS001G024082P00LogY = N3.frac (43700744809) (593456558697) := rfl
  have hInt2 : (593456558697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (593456558697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (352190687060485806337809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43700744809 : Int) * (43700744809 : Int) * (352190687060485806337809 : Int) = (1909755096861340446481 : Int) * 593456558697 * 593456558697 := rfl
  have hBridge6 : (q11EdgeS001G024082P00LogY * q11EdgeS001G024082P00LogY) = N3.frac (1909755096861340446481) (352190687060485806337809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P00LogY ^ 2) = (q11EdgeS001G024082P00LogY * q11EdgeS001G024082P00LogY) := pow_two q11EdgeS001G024082P00LogY
  have hBridge8 : (q11EdgeS001G024082P00LogY ^ 2) = N3.frac (1909755096861340446481) (352190687060485806337809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G024082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G024082P00LogH5_exact : hsum (q11EdgeS001G024082P00LogY ^ 2) 5 1 = q11EdgeS001G024082P00LogH5 := by
  have hBridge1 : q11EdgeS001G024082P00LogY = N3.frac (43700744809) (593456558697) := rfl
  have hInt2 : (593456558697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (593456558697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (352190687060485806337809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43700744809 : Int) * (43700744809 : Int) * (352190687060485806337809 : Int) = (1909755096861340446481 : Int) * 593456558697 * 593456558697 := rfl
  have hBridge6 : (q11EdgeS001G024082P00LogY * q11EdgeS001G024082P00LogY) = N3.frac (1909755096861340446481) (352190687060485806337809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P00LogY ^ 2) = (q11EdgeS001G024082P00LogY * q11EdgeS001G024082P00LogY) := pow_two q11EdgeS001G024082P00LogY
  have hBridge8 : (q11EdgeS001G024082P00LogY ^ 2) = N3.frac (1909755096861340446481) (352190687060485806337809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (352190687060485806337809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1909755096861340446481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 352190687060485806337809 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G024082P00LogY ^ 2) * q11EdgeS001G024082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G024082P00LogY ^ 2) * q11EdgeS001G024082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G024082P00LogY ^ 2) * q11EdgeS001G024082P00LogH6)) = q11EdgeS001G024082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082P00LogY ^ 2) 5 0 q11EdgeS001G024082P00LogH6 q11EdgeS001G024082P00LogH5 q11EdgeS001G024082P00LogH6_exact hBridge32
theorem q11EdgeS001G024082P00LogH4_exact : hsum (q11EdgeS001G024082P00LogY ^ 2) 4 2 = q11EdgeS001G024082P00LogH4 := by
  have hBridge1 : q11EdgeS001G024082P00LogY = N3.frac (43700744809) (593456558697) := rfl
  have hInt2 : (593456558697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (593456558697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (352190687060485806337809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43700744809 : Int) * (43700744809 : Int) * (352190687060485806337809 : Int) = (1909755096861340446481 : Int) * 593456558697 * 593456558697 := rfl
  have hBridge6 : (q11EdgeS001G024082P00LogY * q11EdgeS001G024082P00LogY) = N3.frac (1909755096861340446481) (352190687060485806337809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P00LogY ^ 2) = (q11EdgeS001G024082P00LogY * q11EdgeS001G024082P00LogY) := pow_two q11EdgeS001G024082P00LogY
  have hBridge8 : (q11EdgeS001G024082P00LogY ^ 2) = N3.frac (1909755096861340446481) (352190687060485806337809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P00LogH4 = N3.frac (432365039281899548192692) (3874097557665343869715899) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (352190687060485806337809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3874097557665343869715899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1909755096861340446481 : Int) * (1 : Int) * (3874097557665343869715899 : Int) = (1909755096861340446481 : Int) * 352190687060485806337809 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G024082P00LogY ^ 2) * q11EdgeS001G024082P00LogH5) = N3.frac (1909755096861340446481) (3874097557665343869715899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3874097557665343869715899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3874097557665343869715899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3874097557665343869715899 + (1909755096861340446481 : Int) * 9) * (3874097557665343869715899 : Int) = (432365039281899548192692 : Int) * 9 * 3874097557665343869715899 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G024082P00LogY ^ 2) * q11EdgeS001G024082P00LogH5)) = N3.frac (432365039281899548192692) (3874097557665343869715899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3874097557665343869715899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3874097557665343869715899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (432365039281899548192692 : Int) * 3874097557665343869715899 = (432365039281899548192692 : Int) * 3874097557665343869715899 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G024082P00LogY ^ 2) * q11EdgeS001G024082P00LogH5)) = q11EdgeS001G024082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082P00LogY ^ 2) 4 1 q11EdgeS001G024082P00LogH5 q11EdgeS001G024082P00LogH4 q11EdgeS001G024082P00LogH5_exact hBridge32
theorem q11EdgeS001G024082P00LogH3_exact : hsum (q11EdgeS001G024082P00LogY ^ 2) 3 3 = q11EdgeS001G024082P00LogH3 := by
  have hBridge1 : q11EdgeS001G024082P00LogY = N3.frac (43700744809) (593456558697) := rfl
  have hInt2 : (593456558697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (593456558697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (352190687060485806337809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43700744809 : Int) * (43700744809 : Int) * (352190687060485806337809 : Int) = (1909755096861340446481 : Int) * 593456558697 * 593456558697 := rfl
  have hBridge6 : (q11EdgeS001G024082P00LogY * q11EdgeS001G024082P00LogY) = N3.frac (1909755096861340446481) (352190687060485806337809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P00LogY ^ 2) = (q11EdgeS001G024082P00LogY * q11EdgeS001G024082P00LogY) := pow_two q11EdgeS001G024082P00LogY
  have hBridge8 : (q11EdgeS001G024082P00LogY ^ 2) = N3.frac (1909755096861340446481) (352190687060485806337809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P00LogH3 = N3.frac (1370201059935820317544098350898853911841761343255) (9550947564014552417212440514018372025201164877037) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082P00LogH4 = N3.frac (432365039281899548192692) (3874097557665343869715899) := rfl
  have hInt19 : (352190687060485806337809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3874097557665343869715899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1364421080573507488173205787716910289314452125291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1909755096861340446481 : Int) * (432365039281899548192692 : Int) * (1364421080573507488173205787716910289314452125291 : Int) = (825711337473261338698937597420517503901316852 : Int) * 352190687060485806337809 * 3874097557665343869715899 := rfl
  have hBridge23 : ((q11EdgeS001G024082P00LogY ^ 2) * q11EdgeS001G024082P00LogH4) = N3.frac (825711337473261338698937597420517503901316852) (1364421080573507488173205787716910289314452125291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1364421080573507488173205787716910289314452125291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9550947564014552417212440514018372025201164877037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1364421080573507488173205787716910289314452125291 + (825711337473261338698937597420517503901316852 : Int) * 7) * (9550947564014552417212440514018372025201164877037 : Int) = (1370201059935820317544098350898853911841761343255 : Int) * 7 * 1364421080573507488173205787716910289314452125291 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G024082P00LogY ^ 2) * q11EdgeS001G024082P00LogH4)) = N3.frac (1370201059935820317544098350898853911841761343255) (9550947564014552417212440514018372025201164877037) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9550947564014552417212440514018372025201164877037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9550947564014552417212440514018372025201164877037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1370201059935820317544098350898853911841761343255 : Int) * 9550947564014552417212440514018372025201164877037 = (1370201059935820317544098350898853911841761343255 : Int) * 9550947564014552417212440514018372025201164877037 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G024082P00LogY ^ 2) * q11EdgeS001G024082P00LogH4)) = q11EdgeS001G024082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082P00LogY ^ 2) 3 2 q11EdgeS001G024082P00LogH4 q11EdgeS001G024082P00LogH3 q11EdgeS001G024082P00LogH4_exact hBridge32
theorem q11EdgeS001G024082P00LogH2_exact : hsum (q11EdgeS001G024082P00LogY ^ 2) 2 4 = q11EdgeS001G024082P00LogH2 := by
  have hBridge1 : q11EdgeS001G024082P00LogY = N3.frac (43700744809) (593456558697) := rfl
  have hInt2 : (593456558697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (593456558697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (352190687060485806337809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43700744809 : Int) * (43700744809 : Int) * (352190687060485806337809 : Int) = (1909755096861340446481 : Int) * 593456558697 * 593456558697 := rfl
  have hBridge6 : (q11EdgeS001G024082P00LogY * q11EdgeS001G024082P00LogY) = N3.frac (1909755096861340446481) (352190687060485806337809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P00LogY ^ 2) = (q11EdgeS001G024082P00LogY * q11EdgeS001G024082P00LogY) := pow_two q11EdgeS001G024082P00LogY
  have hBridge8 : (q11EdgeS001G024082P00LogY ^ 2) = N3.frac (1909755096861340446481) (352190687060485806337809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P00LogH2 = N3.frac (3376838526938644677900633088634661785949098085131078647636157682758170208) (16818773923244792292575564469576491247003762097980542798033270713844959665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082P00LogH3 = N3.frac (1370201059935820317544098350898853911841761343255) (9550947564014552417212440514018372025201164877037) := rfl
  have hInt19 : (352190687060485806337809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9550947564014552417212440514018372025201164877037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3363754784648958458515112893915298249400752419596108559606654142768991933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1909755096861340446481 : Int) * (1370201059935820317544098350898853911841761343255 : Int) * (3363754784648958458515112893915298249400752419596108559606654142768991933 : Int) = (2616748457937243877104038943872707309669133106994017605900707997835655 : Int) * 352190687060485806337809 * 9550947564014552417212440514018372025201164877037 := rfl
  have hBridge23 : ((q11EdgeS001G024082P00LogY ^ 2) * q11EdgeS001G024082P00LogH3) = N3.frac (2616748457937243877104038943872707309669133106994017605900707997835655) (3363754784648958458515112893915298249400752419596108559606654142768991933) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3363754784648958458515112893915298249400752419596108559606654142768991933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16818773923244792292575564469576491247003762097980542798033270713844959665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3363754784648958458515112893915298249400752419596108559606654142768991933 + (2616748457937243877104038943872707309669133106994017605900707997835655 : Int) * 5) * (16818773923244792292575564469576491247003762097980542798033270713844959665 : Int) = (3376838526938644677900633088634661785949098085131078647636157682758170208 : Int) * 5 * 3363754784648958458515112893915298249400752419596108559606654142768991933 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G024082P00LogY ^ 2) * q11EdgeS001G024082P00LogH3)) = N3.frac (3376838526938644677900633088634661785949098085131078647636157682758170208) (16818773923244792292575564469576491247003762097980542798033270713844959665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16818773923244792292575564469576491247003762097980542798033270713844959665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16818773923244792292575564469576491247003762097980542798033270713844959665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3376838526938644677900633088634661785949098085131078647636157682758170208 : Int) * 16818773923244792292575564469576491247003762097980542798033270713844959665 = (3376838526938644677900633088634661785949098085131078647636157682758170208 : Int) * 16818773923244792292575564469576491247003762097980542798033270713844959665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G024082P00LogY ^ 2) * q11EdgeS001G024082P00LogH3)) = q11EdgeS001G024082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082P00LogY ^ 2) 2 3 q11EdgeS001G024082P00LogH3 q11EdgeS001G024082P00LogH2 q11EdgeS001G024082P00LogH3_exact hBridge32
theorem q11EdgeS001G024082P00LogH1_exact : hsum (q11EdgeS001G024082P00LogY ^ 2) 1 5 = q11EdgeS001G024082P00LogH1 := by
  have hBridge1 : q11EdgeS001G024082P00LogY = N3.frac (43700744809) (593456558697) := rfl
  have hInt2 : (593456558697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (593456558697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (352190687060485806337809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43700744809 : Int) * (43700744809 : Int) * (352190687060485806337809 : Int) = (1909755096861340446481 : Int) * 593456558697 * 593456558697 := rfl
  have hBridge6 : (q11EdgeS001G024082P00LogY * q11EdgeS001G024082P00LogY) = N3.frac (1909755096861340446481) (352190687060485806337809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P00LogY ^ 2) = (q11EdgeS001G024082P00LogY * q11EdgeS001G024082P00LogY) := pow_two q11EdgeS001G024082P00LogY
  have hBridge8 : (q11EdgeS001G024082P00LogY ^ 2) = N3.frac (1909755096861340446481) (352190687060485806337809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P00LogH1 = N3.frac (1980920782435620740575864802945387518680168917728238493558931951111365531259925869299931635796043) (5923415543542565769055269647309355923741697074502461247859937835579283531907568745948266969473985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082P00LogH2 = N3.frac (3376838526938644677900633088634661785949098085131078647636157682758170208) (16818773923244792292575564469576491247003762097980542798033270713844959665) := rfl
  have hInt19 : (352190687060485806337809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16818773923244792292575564469576491247003762097980542798033270713844959665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5923415543542565769055269647309355923741697074502461247859937835579283531907568745948266969473985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1909755096861340446481 : Int) * (3376838526938644677900633088634661785949098085131078647636157682758170208 : Int) * (5923415543542565769055269647309355923741697074502461247859937835579283531907568745948266969473985 : Int) = (6448934588098817557441587175602210766269892894084744272286005918271020624069620650509312638048 : Int) * 352190687060485806337809 * 16818773923244792292575564469576491247003762097980542798033270713844959665 := rfl
  have hBridge23 : ((q11EdgeS001G024082P00LogY ^ 2) * q11EdgeS001G024082P00LogH2) = N3.frac (6448934588098817557441587175602210766269892894084744272286005918271020624069620650509312638048) (5923415543542565769055269647309355923741697074502461247859937835579283531907568745948266969473985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5923415543542565769055269647309355923741697074502461247859937835579283531907568745948266969473985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5923415543542565769055269647309355923741697074502461247859937835579283531907568745948266969473985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5923415543542565769055269647309355923741697074502461247859937835579283531907568745948266969473985 + (6448934588098817557441587175602210766269892894084744272286005918271020624069620650509312638048 : Int) * 3) * (5923415543542565769055269647309355923741697074502461247859937835579283531907568745948266969473985 : Int) = (1980920782435620740575864802945387518680168917728238493558931951111365531259925869299931635796043 : Int) * 3 * 5923415543542565769055269647309355923741697074502461247859937835579283531907568745948266969473985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G024082P00LogY ^ 2) * q11EdgeS001G024082P00LogH2)) = N3.frac (1980920782435620740575864802945387518680168917728238493558931951111365531259925869299931635796043) (5923415543542565769055269647309355923741697074502461247859937835579283531907568745948266969473985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5923415543542565769055269647309355923741697074502461247859937835579283531907568745948266969473985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5923415543542565769055269647309355923741697074502461247859937835579283531907568745948266969473985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1980920782435620740575864802945387518680168917728238493558931951111365531259925869299931635796043 : Int) * 5923415543542565769055269647309355923741697074502461247859937835579283531907568745948266969473985 = (1980920782435620740575864802945387518680168917728238493558931951111365531259925869299931635796043 : Int) * 5923415543542565769055269647309355923741697074502461247859937835579283531907568745948266969473985 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G024082P00LogY ^ 2) * q11EdgeS001G024082P00LogH2)) = q11EdgeS001G024082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082P00LogY ^ 2) 1 4 q11EdgeS001G024082P00LogH2 q11EdgeS001G024082P00LogH1 q11EdgeS001G024082P00LogH2_exact hBridge32
theorem q11EdgeS001G024082P00LogH0_exact : hsum (q11EdgeS001G024082P00LogY ^ 2) 0 6 = q11EdgeS001G024082P00LogH0 := by
  have hBridge1 : q11EdgeS001G024082P00LogY = N3.frac (43700744809) (593456558697) := rfl
  have hInt2 : (593456558697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (593456558697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (352190687060485806337809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43700744809 : Int) * (43700744809 : Int) * (352190687060485806337809 : Int) = (1909755096861340446481 : Int) * 593456558697 * 593456558697 := rfl
  have hBridge6 : (q11EdgeS001G024082P00LogY * q11EdgeS001G024082P00LogY) = N3.frac (1909755096861340446481) (352190687060485806337809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P00LogY ^ 2) = (q11EdgeS001G024082P00LogY * q11EdgeS001G024082P00LogY) := pow_two q11EdgeS001G024082P00LogY
  have hBridge8 : (q11EdgeS001G024082P00LogY ^ 2) = N3.frac (1909755096861340446481) (352190687060485806337809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P00LogH0 = N3.frac (2089954863585752198563766666467376196239657532845201158306665223661352811319837389544733606872343732531508963807420473548) (2086171790025017217371342025254018207353741611891229308677051150691136956843539238764406814167704858229544495447947398865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082P00LogH1 = N3.frac (1980920782435620740575864802945387518680168917728238493558931951111365531259925869299931635796043) (5923415543542565769055269647309355923741697074502461247859937835579283531907568745948266969473985) := rfl
  have hInt19 : (352190687060485806337809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5923415543542565769055269647309355923741697074502461247859937835579283531907568745948266969473985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2086171790025017217371342025254018207353741611891229308677051150691136956843539238764406814167704858229544495447947398865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1909755096861340446481 : Int) * (1980920782435620740575864802945387518680168917728238493558931951111365531259925869299931635796043 : Int) * (2086171790025017217371342025254018207353741611891229308677051150691136956843539238764406814167704858229544495447947398865 : Int) = (3783073560734981192424641213357988885915920953971849629614072970215854476298150780326792704638874301964468359473074683 : Int) * 352190687060485806337809 * 5923415543542565769055269647309355923741697074502461247859937835579283531907568745948266969473985 := rfl
  have hBridge23 : ((q11EdgeS001G024082P00LogY ^ 2) * q11EdgeS001G024082P00LogH1) = N3.frac (3783073560734981192424641213357988885915920953971849629614072970215854476298150780326792704638874301964468359473074683) (2086171790025017217371342025254018207353741611891229308677051150691136956843539238764406814167704858229544495447947398865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2086171790025017217371342025254018207353741611891229308677051150691136956843539238764406814167704858229544495447947398865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2086171790025017217371342025254018207353741611891229308677051150691136956843539238764406814167704858229544495447947398865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2086171790025017217371342025254018207353741611891229308677051150691136956843539238764406814167704858229544495447947398865 + (3783073560734981192424641213357988885915920953971849629614072970215854476298150780326792704638874301964468359473074683 : Int) * 1) * (2086171790025017217371342025254018207353741611891229308677051150691136956843539238764406814167704858229544495447947398865 : Int) = (2089954863585752198563766666467376196239657532845201158306665223661352811319837389544733606872343732531508963807420473548 : Int) * 1 * 2086171790025017217371342025254018207353741611891229308677051150691136956843539238764406814167704858229544495447947398865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G024082P00LogY ^ 2) * q11EdgeS001G024082P00LogH1)) = N3.frac (2089954863585752198563766666467376196239657532845201158306665223661352811319837389544733606872343732531508963807420473548) (2086171790025017217371342025254018207353741611891229308677051150691136956843539238764406814167704858229544495447947398865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2086171790025017217371342025254018207353741611891229308677051150691136956843539238764406814167704858229544495447947398865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2086171790025017217371342025254018207353741611891229308677051150691136956843539238764406814167704858229544495447947398865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2089954863585752198563766666467376196239657532845201158306665223661352811319837389544733606872343732531508963807420473548 : Int) * 2086171790025017217371342025254018207353741611891229308677051150691136956843539238764406814167704858229544495447947398865 = (2089954863585752198563766666467376196239657532845201158306665223661352811319837389544733606872343732531508963807420473548 : Int) * 2086171790025017217371342025254018207353741611891229308677051150691136956843539238764406814167704858229544495447947398865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G024082P00LogY ^ 2) * q11EdgeS001G024082P00LogH1)) = q11EdgeS001G024082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082P00LogY ^ 2) 0 5 q11EdgeS001G024082P00LogH1 q11EdgeS001G024082P00LogH0 q11EdgeS001G024082P00LogH1_exact hBridge32
theorem q11EdgeS001G024082P00LogP0_exact : (q11EdgeS001G024082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G024082P00LogP0 := by
  have hBridge1 : q11EdgeS001G024082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G024082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G024082P00LogP1_exact : (q11EdgeS001G024082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G024082P00LogP1 := by
  have hBridge1 : q11EdgeS001G024082P00LogP1 = N3.frac (1909755096861340446481) (352190687060485806337809) := rfl
  have hBridge2 : q11EdgeS001G024082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G024082P00LogY = N3.frac (43700744809) (593456558697) := rfl
  have hInt4 : (593456558697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (593456558697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (352190687060485806337809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43700744809 : Int) * (43700744809 : Int) * (352190687060485806337809 : Int) = (1909755096861340446481 : Int) * 593456558697 * 593456558697 := rfl
  have hBridge8 : (q11EdgeS001G024082P00LogY * q11EdgeS001G024082P00LogY) = N3.frac (1909755096861340446481) (352190687060485806337809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P00LogY ^ 2) = (q11EdgeS001G024082P00LogY * q11EdgeS001G024082P00LogY) := pow_two q11EdgeS001G024082P00LogY
  have hBridge10 : (q11EdgeS001G024082P00LogY ^ 2) = N3.frac (1909755096861340446481) (352190687060485806337809) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (352190687060485806337809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (352190687060485806337809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1909755096861340446481 : Int) * (352190687060485806337809 : Int) = (1909755096861340446481 : Int) * 1 * 352190687060485806337809 := rfl
  have hBridge15 : (q11EdgeS001G024082P00LogP0 * (q11EdgeS001G024082P00LogY ^ 2)) = N3.frac (1909755096861340446481) (352190687060485806337809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (352190687060485806337809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (352190687060485806337809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1909755096861340446481 : Int) * 352190687060485806337809 = (1909755096861340446481 : Int) * 352190687060485806337809 := rfl
  have hBridge19 : (q11EdgeS001G024082P00LogP0 * (q11EdgeS001G024082P00LogY ^ 2)) = q11EdgeS001G024082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P00LogY ^ 2) 0 q11EdgeS001G024082P00LogP0 q11EdgeS001G024082P00LogP1 q11EdgeS001G024082P00LogP0_exact hBridge19
theorem q11EdgeS001G024082P00LogP2_exact : (q11EdgeS001G024082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G024082P00LogP2 := by
  have hBridge1 : q11EdgeS001G024082P00LogP2 = N3.frac (3647164529987867830857917399096088425283361) (124038280052137044379382344337900935392222920481) := rfl
  have hBridge2 : q11EdgeS001G024082P00LogP1 = N3.frac (1909755096861340446481) (352190687060485806337809) := rfl
  have hBridge3 : q11EdgeS001G024082P00LogY = N3.frac (43700744809) (593456558697) := rfl
  have hInt4 : (593456558697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (593456558697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (352190687060485806337809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43700744809 : Int) * (43700744809 : Int) * (352190687060485806337809 : Int) = (1909755096861340446481 : Int) * 593456558697 * 593456558697 := rfl
  have hBridge8 : (q11EdgeS001G024082P00LogY * q11EdgeS001G024082P00LogY) = N3.frac (1909755096861340446481) (352190687060485806337809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P00LogY ^ 2) = (q11EdgeS001G024082P00LogY * q11EdgeS001G024082P00LogY) := pow_two q11EdgeS001G024082P00LogY
  have hBridge10 : (q11EdgeS001G024082P00LogY ^ 2) = N3.frac (1909755096861340446481) (352190687060485806337809) := hBridge9.trans hBridge8
  have hInt11 : (352190687060485806337809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (352190687060485806337809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (124038280052137044379382344337900935392222920481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1909755096861340446481 : Int) * (1909755096861340446481 : Int) * (124038280052137044379382344337900935392222920481 : Int) = (3647164529987867830857917399096088425283361 : Int) * 352190687060485806337809 * 352190687060485806337809 := rfl
  have hBridge15 : (q11EdgeS001G024082P00LogP1 * (q11EdgeS001G024082P00LogY ^ 2)) = N3.frac (3647164529987867830857917399096088425283361) (124038280052137044379382344337900935392222920481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (124038280052137044379382344337900935392222920481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (124038280052137044379382344337900935392222920481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3647164529987867830857917399096088425283361 : Int) * 124038280052137044379382344337900935392222920481 = (3647164529987867830857917399096088425283361 : Int) * 124038280052137044379382344337900935392222920481 := rfl
  have hBridge19 : (q11EdgeS001G024082P00LogP1 * (q11EdgeS001G024082P00LogY ^ 2)) = q11EdgeS001G024082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P00LogY ^ 2) 1 q11EdgeS001G024082P00LogP1 q11EdgeS001G024082P00LogP2 q11EdgeS001G024082P00LogP1_exact hBridge19
theorem q11EdgeS001G024082P00LogP3_exact : (q11EdgeS001G024082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G024082P00LogP3 := by
  have hBridge1 : q11EdgeS001G024082P00LogP3 = N3.frac (6965191050236225732804790395815196225662756983811882372680302641) (43685127073363096863832634985912964277931849605144267007878625230766129) := rfl
  have hBridge2 : q11EdgeS001G024082P00LogP2 = N3.frac (3647164529987867830857917399096088425283361) (124038280052137044379382344337900935392222920481) := rfl
  have hBridge3 : q11EdgeS001G024082P00LogY = N3.frac (43700744809) (593456558697) := rfl
  have hInt4 : (593456558697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (593456558697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (352190687060485806337809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43700744809 : Int) * (43700744809 : Int) * (352190687060485806337809 : Int) = (1909755096861340446481 : Int) * 593456558697 * 593456558697 := rfl
  have hBridge8 : (q11EdgeS001G024082P00LogY * q11EdgeS001G024082P00LogY) = N3.frac (1909755096861340446481) (352190687060485806337809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P00LogY ^ 2) = (q11EdgeS001G024082P00LogY * q11EdgeS001G024082P00LogY) := pow_two q11EdgeS001G024082P00LogY
  have hBridge10 : (q11EdgeS001G024082P00LogY ^ 2) = N3.frac (1909755096861340446481) (352190687060485806337809) := hBridge9.trans hBridge8
  have hInt11 : (124038280052137044379382344337900935392222920481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (352190687060485806337809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43685127073363096863832634985912964277931849605144267007878625230766129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3647164529987867830857917399096088425283361 : Int) * (1909755096861340446481 : Int) * (43685127073363096863832634985912964277931849605144267007878625230766129 : Int) = (6965191050236225732804790395815196225662756983811882372680302641 : Int) * 124038280052137044379382344337900935392222920481 * 352190687060485806337809 := rfl
  have hBridge15 : (q11EdgeS001G024082P00LogP2 * (q11EdgeS001G024082P00LogY ^ 2)) = N3.frac (6965191050236225732804790395815196225662756983811882372680302641) (43685127073363096863832634985912964277931849605144267007878625230766129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (43685127073363096863832634985912964277931849605144267007878625230766129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (43685127073363096863832634985912964277931849605144267007878625230766129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6965191050236225732804790395815196225662756983811882372680302641 : Int) * 43685127073363096863832634985912964277931849605144267007878625230766129 = (6965191050236225732804790395815196225662756983811882372680302641 : Int) * 43685127073363096863832634985912964277931849605144267007878625230766129 := rfl
  have hBridge19 : (q11EdgeS001G024082P00LogP2 * (q11EdgeS001G024082P00LogY ^ 2)) = q11EdgeS001G024082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P00LogY ^ 2) 2 q11EdgeS001G024082P00LogP2 q11EdgeS001G024082P00LogP3 q11EdgeS001G024082P00LogP2_exact hBridge19
theorem q11EdgeS001G024082P00LogP4_exact : (q11EdgeS001G024082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G024082P00LogP4 := by
  have hBridge1 : q11EdgeS001G024082P00LogP4 = N3.frac (13301809108801624866066218804834307634146497958221316997148706799669514049473143456321) (15385494918292378620922778304699625775952459933772626617818020352153983199759918820644849271361) := rfl
  have hBridge2 : q11EdgeS001G024082P00LogP3 = N3.frac (6965191050236225732804790395815196225662756983811882372680302641) (43685127073363096863832634985912964277931849605144267007878625230766129) := rfl
  have hBridge3 : q11EdgeS001G024082P00LogY = N3.frac (43700744809) (593456558697) := rfl
  have hInt4 : (593456558697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (593456558697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (352190687060485806337809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43700744809 : Int) * (43700744809 : Int) * (352190687060485806337809 : Int) = (1909755096861340446481 : Int) * 593456558697 * 593456558697 := rfl
  have hBridge8 : (q11EdgeS001G024082P00LogY * q11EdgeS001G024082P00LogY) = N3.frac (1909755096861340446481) (352190687060485806337809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P00LogY ^ 2) = (q11EdgeS001G024082P00LogY * q11EdgeS001G024082P00LogY) := pow_two q11EdgeS001G024082P00LogY
  have hBridge10 : (q11EdgeS001G024082P00LogY ^ 2) = N3.frac (1909755096861340446481) (352190687060485806337809) := hBridge9.trans hBridge8
  have hInt11 : (43685127073363096863832634985912964277931849605144267007878625230766129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (352190687060485806337809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15385494918292378620922778304699625775952459933772626617818020352153983199759918820644849271361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6965191050236225732804790395815196225662756983811882372680302641 : Int) * (1909755096861340446481 : Int) * (15385494918292378620922778304699625775952459933772626617818020352153983199759918820644849271361 : Int) = (13301809108801624866066218804834307634146497958221316997148706799669514049473143456321 : Int) * 43685127073363096863832634985912964277931849605144267007878625230766129 * 352190687060485806337809 := rfl
  have hBridge15 : (q11EdgeS001G024082P00LogP3 * (q11EdgeS001G024082P00LogY ^ 2)) = N3.frac (13301809108801624866066218804834307634146497958221316997148706799669514049473143456321) (15385494918292378620922778304699625775952459933772626617818020352153983199759918820644849271361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15385494918292378620922778304699625775952459933772626617818020352153983199759918820644849271361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15385494918292378620922778304699625775952459933772626617818020352153983199759918820644849271361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13301809108801624866066218804834307634146497958221316997148706799669514049473143456321 : Int) * 15385494918292378620922778304699625775952459933772626617818020352153983199759918820644849271361 = (13301809108801624866066218804834307634146497958221316997148706799669514049473143456321 : Int) * 15385494918292378620922778304699625775952459933772626617818020352153983199759918820644849271361 := rfl
  have hBridge19 : (q11EdgeS001G024082P00LogP3 * (q11EdgeS001G024082P00LogY ^ 2)) = q11EdgeS001G024082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P00LogY ^ 2) 3 q11EdgeS001G024082P00LogP3 q11EdgeS001G024082P00LogP4 q11EdgeS001G024082P00LogP3_exact hBridge19
theorem q11EdgeS001G024082P00LogP5_exact : (q11EdgeS001G024082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G024082P00LogP5 := by
  have hBridge1 : q11EdgeS001G024082P00LogP5 = N3.frac (25403197743010507737830503104979097171410398825089006583833064347414606890604031685465582869302093661656401) (5418628026039005759406083182477969369749978212704491710849483508288667420372829191595861854981051579816998689475188049) := rfl
  have hBridge2 : q11EdgeS001G024082P00LogP4 = N3.frac (13301809108801624866066218804834307634146497958221316997148706799669514049473143456321) (15385494918292378620922778304699625775952459933772626617818020352153983199759918820644849271361) := rfl
  have hBridge3 : q11EdgeS001G024082P00LogY = N3.frac (43700744809) (593456558697) := rfl
  have hInt4 : (593456558697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (593456558697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (352190687060485806337809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43700744809 : Int) * (43700744809 : Int) * (352190687060485806337809 : Int) = (1909755096861340446481 : Int) * 593456558697 * 593456558697 := rfl
  have hBridge8 : (q11EdgeS001G024082P00LogY * q11EdgeS001G024082P00LogY) = N3.frac (1909755096861340446481) (352190687060485806337809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P00LogY ^ 2) = (q11EdgeS001G024082P00LogY * q11EdgeS001G024082P00LogY) := pow_two q11EdgeS001G024082P00LogY
  have hBridge10 : (q11EdgeS001G024082P00LogY ^ 2) = N3.frac (1909755096861340446481) (352190687060485806337809) := hBridge9.trans hBridge8
  have hInt11 : (15385494918292378620922778304699625775952459933772626617818020352153983199759918820644849271361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (352190687060485806337809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5418628026039005759406083182477969369749978212704491710849483508288667420372829191595861854981051579816998689475188049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13301809108801624866066218804834307634146497958221316997148706799669514049473143456321 : Int) * (1909755096861340446481 : Int) * (5418628026039005759406083182477969369749978212704491710849483508288667420372829191595861854981051579816998689475188049 : Int) = (25403197743010507737830503104979097171410398825089006583833064347414606890604031685465582869302093661656401 : Int) * 15385494918292378620922778304699625775952459933772626617818020352153983199759918820644849271361 * 352190687060485806337809 := rfl
  have hBridge15 : (q11EdgeS001G024082P00LogP4 * (q11EdgeS001G024082P00LogY ^ 2)) = N3.frac (25403197743010507737830503104979097171410398825089006583833064347414606890604031685465582869302093661656401) (5418628026039005759406083182477969369749978212704491710849483508288667420372829191595861854981051579816998689475188049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5418628026039005759406083182477969369749978212704491710849483508288667420372829191595861854981051579816998689475188049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5418628026039005759406083182477969369749978212704491710849483508288667420372829191595861854981051579816998689475188049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25403197743010507737830503104979097171410398825089006583833064347414606890604031685465582869302093661656401 : Int) * 5418628026039005759406083182477969369749978212704491710849483508288667420372829191595861854981051579816998689475188049 = (25403197743010507737830503104979097171410398825089006583833064347414606890604031685465582869302093661656401 : Int) * 5418628026039005759406083182477969369749978212704491710849483508288667420372829191595861854981051579816998689475188049 := rfl
  have hBridge19 : (q11EdgeS001G024082P00LogP4 * (q11EdgeS001G024082P00LogY ^ 2)) = q11EdgeS001G024082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P00LogY ^ 2) 4 q11EdgeS001G024082P00LogP4 q11EdgeS001G024082P00LogP5 q11EdgeS001G024082P00LogP4_exact hBridge19
theorem q11EdgeS001G024082P00LogP6_exact : (q11EdgeS001G024082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G024082P00LogP6 := by
  have hBridge1 : q11EdgeS001G024082P00LogP6 = N3.frac (48513886366290817219879037520955084635323747035401060089541188606254480135540264426637341792997571440821182034168700587351574881) (1908390327415881412601804713660591913871636453329766869133625961385897568128525413160479059825600114825174619626464699791750639438256293644641) := rfl
  have hBridge2 : q11EdgeS001G024082P00LogP5 = N3.frac (25403197743010507737830503104979097171410398825089006583833064347414606890604031685465582869302093661656401) (5418628026039005759406083182477969369749978212704491710849483508288667420372829191595861854981051579816998689475188049) := rfl
  have hBridge3 : q11EdgeS001G024082P00LogY = N3.frac (43700744809) (593456558697) := rfl
  have hInt4 : (593456558697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (593456558697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (352190687060485806337809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43700744809 : Int) * (43700744809 : Int) * (352190687060485806337809 : Int) = (1909755096861340446481 : Int) * 593456558697 * 593456558697 := rfl
  have hBridge8 : (q11EdgeS001G024082P00LogY * q11EdgeS001G024082P00LogY) = N3.frac (1909755096861340446481) (352190687060485806337809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P00LogY ^ 2) = (q11EdgeS001G024082P00LogY * q11EdgeS001G024082P00LogY) := pow_two q11EdgeS001G024082P00LogY
  have hBridge10 : (q11EdgeS001G024082P00LogY ^ 2) = N3.frac (1909755096861340446481) (352190687060485806337809) := hBridge9.trans hBridge8
  have hInt11 : (5418628026039005759406083182477969369749978212704491710849483508288667420372829191595861854981051579816998689475188049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (352190687060485806337809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1908390327415881412601804713660591913871636453329766869133625961385897568128525413160479059825600114825174619626464699791750639438256293644641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25403197743010507737830503104979097171410398825089006583833064347414606890604031685465582869302093661656401 : Int) * (1909755096861340446481 : Int) * (1908390327415881412601804713660591913871636453329766869133625961385897568128525413160479059825600114825174619626464699791750639438256293644641 : Int) = (48513886366290817219879037520955084635323747035401060089541188606254480135540264426637341792997571440821182034168700587351574881 : Int) * 5418628026039005759406083182477969369749978212704491710849483508288667420372829191595861854981051579816998689475188049 * 352190687060485806337809 := rfl
  have hBridge15 : (q11EdgeS001G024082P00LogP5 * (q11EdgeS001G024082P00LogY ^ 2)) = N3.frac (48513886366290817219879037520955084635323747035401060089541188606254480135540264426637341792997571440821182034168700587351574881) (1908390327415881412601804713660591913871636453329766869133625961385897568128525413160479059825600114825174619626464699791750639438256293644641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1908390327415881412601804713660591913871636453329766869133625961385897568128525413160479059825600114825174619626464699791750639438256293644641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1908390327415881412601804713660591913871636453329766869133625961385897568128525413160479059825600114825174619626464699791750639438256293644641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (48513886366290817219879037520955084635323747035401060089541188606254480135540264426637341792997571440821182034168700587351574881 : Int) * 1908390327415881412601804713660591913871636453329766869133625961385897568128525413160479059825600114825174619626464699791750639438256293644641 = (48513886366290817219879037520955084635323747035401060089541188606254480135540264426637341792997571440821182034168700587351574881 : Int) * 1908390327415881412601804713660591913871636453329766869133625961385897568128525413160479059825600114825174619626464699791750639438256293644641 := rfl
  have hBridge19 : (q11EdgeS001G024082P00LogP5 * (q11EdgeS001G024082P00LogY ^ 2)) = q11EdgeS001G024082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P00LogY ^ 2) 5 q11EdgeS001G024082P00LogP5 q11EdgeS001G024082P00LogP6 q11EdgeS001G024082P00LogP5_exact hBridge19
def q11EdgeS001G024082P00LogPositive : QI := ⟨((421617828725 : Rat) / 274877906944), ((843235657451 : Rat) / 549755813888)⟩
theorem q11EdgeS001G024082P00LogPositive_exact : logPos q11EdgeS001G024082P00LogArgument q11EdgeS001G024082P00LogK = q11EdgeS001G024082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G024082P00LogArgument q11EdgeS001G024082P00LogK q11EdgeS001G024082P00LogDown q11EdgeS001G024082P00LogUp q11EdgeS001G024082P00LogY q11EdgeS001G024082P00LogH0 q11EdgeS001G024082P00LogP6 q11EdgeS001G024082P00LogPositive
    q11EdgeS001G024082P00LogDown_exact q11EdgeS001G024082P00LogUp_exact q11EdgeS001G024082P00LogY_exact q11EdgeS001G024082P00LogH0_exact q11EdgeS001G024082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082P00LogDown = N3.frac (318578651753) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G024082P00LogUp = N3.frac (1274314607013) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G024082P00LogY = N3.frac (43700744809) (593456558697) := rfl
  have hBridge7 : q11EdgeS001G024082P00LogH0 = N3.frac (2089954863585752198563766666467376196239657532845201158306665223661352811319837389544733606872343732531508963807420473548) (2086171790025017217371342025254018207353741611891229308677051150691136956843539238764406814167704858229544495447947398865) := rfl
  have hBridge8 : q11EdgeS001G024082P00LogP6 = N3.frac (48513886366290817219879037520955084635323747035401060089541188606254480135540264426637341792997571440821182034168700587351574881) (1908390327415881412601804713660591913871636453329766869133625961385897568128525413160479059825600114825174619626464699791750639438256293644641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (318578651753 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 318578651752 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G024082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (593456558697 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 593456558696 rfl
  have hInt15 : (0 : Int) * 593456558697 ≤ (43700744809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43700744809 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G024082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (593456558697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2086171790025017217371342025254018207353741611891229308677051150691136956843539238764406814167704858229544495447947398865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1238052331359007189359371446655824112607532475939898719404389137627006111546683800095011890266503309399673736362378044822695343678905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43700744809 : Int) * (2089954863585752198563766666467376196239657532845201158306665223661352811319837389544733606872343732531508963807420473548 : Int) * (1238052331359007189359371446655824112607532475939898719404389137627006111546683800095011890266503309399673736362378044822695343678905 : Int) = (91332584155889363517745863405111424675670379248422671519430787503019687843202940239871128043814422095090024779044099135083082812332 : Int) * 593456558697 * 2086171790025017217371342025254018207353741611891229308677051150691136956843539238764406814167704858229544495447947398865 := rfl
  have hBridge21 : (q11EdgeS001G024082P00LogY * q11EdgeS001G024082P00LogH0) = N3.frac (91332584155889363517745863405111424675670379248422671519430787503019687843202940239871128043814422095090024779044099135083082812332) (1238052331359007189359371446655824112607532475939898719404389137627006111546683800095011890266503309399673736362378044822695343678905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1238052331359007189359371446655824112607532475939898719404389137627006111546683800095011890266503309399673736362378044822695343678905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1238052331359007189359371446655824112607532475939898719404389137627006111546683800095011890266503309399673736362378044822695343678905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (91332584155889363517745863405111424675670379248422671519430787503019687843202940239871128043814422095090024779044099135083082812332 : Int) * (1238052331359007189359371446655824112607532475939898719404389137627006111546683800095011890266503309399673736362378044822695343678905 : Int) = (182665168311778727035491726810222849351340758496845343038861575006039375686405880479742256087628844190180049558088198270166165624664 : Int) * 1 * 1238052331359007189359371446655824112607532475939898719404389137627006111546683800095011890266503309399673736362378044822695343678905 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G024082P00LogY * q11EdgeS001G024082P00LogH0)) = N3.frac (182665168311778727035491726810222849351340758496845343038861575006039375686405880479742256087628844190180049558088198270166165624664) (1238052331359007189359371446655824112607532475939898719404389137627006111546683800095011890266503309399673736362378044822695343678905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (593456558697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1908390327415881412601804713660591913871636453329766869133625961385897568128525413160479059825600114825174619626464699791750639438256293644641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1132546756358870075867714194540648342870326387388941693069325612889652975608095798295328017448030629126996181545627696326561547030176829236650559675992777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43700744809 : Int) * (48513886366290817219879037520955084635323747035401060089541188606254480135540264426637341792997571440821182034168700587351574881 : Int) * (1132546756358870075867714194540648342870326387388941693069325612889652975608095798295328017448030629126996181545627696326561547030176829236650559675992777 : Int) = (2120092967786099303205996660551794143599279896291732015941114173176465417716204827052859175685897372692072921476941902822979587038835542729 : Int) * 593456558697 * 1908390327415881412601804713660591913871636453329766869133625961385897568128525413160479059825600114825174619626464699791750639438256293644641 := rfl
  have hBridge31 : (q11EdgeS001G024082P00LogY * q11EdgeS001G024082P00LogP6) = N3.frac (2120092967786099303205996660551794143599279896291732015941114173176465417716204827052859175685897372692072921476941902822979587038835542729) (1132546756358870075867714194540648342870326387388941693069325612889652975608095798295328017448030629126996181545627696326561547030176829236650559675992777) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (593456558697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (593456558697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (352190687060485806337809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (43700744809 : Int) * (43700744809 : Int) * (352190687060485806337809 : Int) = (1909755096861340446481 : Int) * 593456558697 * 593456558697 := rfl
  have hBridge36 : (q11EdgeS001G024082P00LogY * q11EdgeS001G024082P00LogY) = N3.frac (1909755096861340446481) (352190687060485806337809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G024082P00LogY ^ 2) = (q11EdgeS001G024082P00LogY * q11EdgeS001G024082P00LogY) := pow_two q11EdgeS001G024082P00LogY
  have hBridge38 : (q11EdgeS001G024082P00LogY ^ 2) = N3.frac (1909755096861340446481) (352190687060485806337809) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (352190687060485806337809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (352190687060485806337809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 352190687060485806337809 - (1909755096861340446481 : Int) * 1) * (352190687060485806337809 : Int) = (350280931963624465891328 : Int) * 1 * 352190687060485806337809 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G024082P00LogY ^ 2)) = N3.frac (350280931963624465891328) (352190687060485806337809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1132546756358870075867714194540648342870326387388941693069325612889652975608095798295328017448030629126996181545627696326561547030176829236650559675992777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (352190687060485806337809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1126405518047197532664495215824826155412258949961918065502945909010577866654994146788587678342924616698398661136920187147515419656190459238582747276509184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (350280931963624465891328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (2120092967786099303205996660551794143599279896291732015941114173176465417716204827052859175685897372692072921476941902822979587038835542729 : Int) * 352190687060485806337809 * (1126405518047197532664495215824826155412258949961918065502945909010577866654994146788587678342924616698398661136920187147515419656190459238582747276509184 : Int) = (2120092967786099303205996660551794143599279896291732015941114173176465417716204827052859175685897372692072921476941902822979587038835542729 : Int) * 1132546756358870075867714194540648342870326387388941693069325612889652975608095798295328017448030629126996181545627696326561547030176829236650559675992777 * (350280931963624465891328 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G024082P00LogY * q11EdgeS001G024082P00LogP6) / ((1 : Rat) - (q11EdgeS001G024082P00LogY ^ 2))) = N3.frac (2120092967786099303205996660551794143599279896291732015941114173176465417716204827052859175685897372692072921476941902822979587038835542729) (1126405518047197532664495215824826155412258949961918065502945909010577866654994146788587678342924616698398661136920187147515419656190459238582747276509184) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1126405518047197532664495215824826155412258949961918065502945909010577866654994146788587678342924616698398661136920187147515419656190459238582747276509184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (563202759023598766332247607912413077706129474980959032751472954505288933327497073394293839171462308349199330568460093573757709828095229619291373638254592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (2120092967786099303205996660551794143599279896291732015941114173176465417716204827052859175685897372692072921476941902822979587038835542729 : Int) * (563202759023598766332247607912413077706129474980959032751472954505288933327497073394293839171462308349199330568460093573757709828095229619291373638254592 : Int) = (2120092967786099303205996660551794143599279896291732015941114173176465417716204827052859175685897372692072921476941902822979587038835542729 : Int) * 1 * 1126405518047197532664495215824826155412258949961918065502945909010577866654994146788587678342924616698398661136920187147515419656190459238582747276509184 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G024082P00LogY * q11EdgeS001G024082P00LogP6) / ((1 : Rat) - (q11EdgeS001G024082P00LogY ^ 2)))) = N3.frac (2120092967786099303205996660551794143599279896291732015941114173176465417716204827052859175685897372692072921476941902822979587038835542729) (563202759023598766332247607912413077706129474980959032751472954505288933327497073394293839171462308349199330568460093573757709828095229619291373638254592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G024082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G024082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G024082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G024082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1274314607013 : Int) * 274877906944 - (318578651753 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS001G024082P00LogUp - q11EdgeS001G024082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1274314607012 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (318578651753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1274314607012 : Int) = (1 : Int) * 1099511627776 * (318578651753 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G024082P00LogUp - q11EdgeS001G024082P00LogDown) / q11EdgeS001G024082P00LogDown) = N3.frac (1) (1274314607012) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1238052331359007189359371446655824112607532475939898719404389137627006111546683800095011890266503309399673736362378044822695343678905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (563202759023598766332247607912413077706129474980959032751472954505288933327497073394293839171462308349199330568460093573757709828095229619291373638254592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (72277687408028508345971776348759678305619949289223075869772362494845413110362124418934376027004329571480580756285712008632239427938887801142392950242672640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((182665168311778727035491726810222849351340758496845343038861575006039375686405880479742256087628844190180049558088198270166165624664 : Int) * 563202759023598766332247607912413077706129474980959032751472954505288933327497073394293839171462308349199330568460093573757709828095229619291373638254592 - (2120092967786099303205996660551794143599279896291732015941114173176465417716204827052859175685897372692072921476941902822979587038835542729 : Int) * 1238052331359007189359371446655824112607532475939898719404389137627006111546683800095011890266503309399673736362378044822695343678905) * (72277687408028508345971776348759678305619949289223075869772362494845413110362124418934376027004329571480580756285712008632239427938887801142392950242672640 : Int) = (10664020898923423925298170832062818640224946952382370530499218417105025637429024178612856937776095653401162401876825119577981077976127197803480995882102077 : Int) * 1238052331359007189359371446655824112607532475939898719404389137627006111546683800095011890266503309399673736362378044822695343678905 * 563202759023598766332247607912413077706129474980959032751472954505288933327497073394293839171462308349199330568460093573757709828095229619291373638254592 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G024082P00LogY * q11EdgeS001G024082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G024082P00LogY * q11EdgeS001G024082P00LogP6) / ((1 : Rat) - (q11EdgeS001G024082P00LogY ^ 2))))) = N3.frac (10664020898923423925298170832062818640224946952382370530499218417105025637429024178612856937776095653401162401876825119577981077976127197803480995882102077) (72277687408028508345971776348759678305619949289223075869772362494845413110362124418934376027004329571480580756285712008632239427938887801142392950242672640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G024082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (72277687408028508345971776348759678305619949289223075869772362494845413110362124418934376027004329571480580756285712008632239427938887801142392950242672640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (6892937413027621111485650668025939779817576340601260745026813745007077513729298059361875155163224179409082484844752503264640753549469738115538878464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((10664020898923423925298170832062818640224946952382370530499218417105025637429024178612856937776095653401162401876825119577981077976127197803480995882102077 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 72277687408028508345971776348759678305619949289223075869772362494845413110362124418934376027004329571480580756285712008632239427938887801142392950242672640) * (6892937413027621111485650668025939779817576340601260745026813745007077513729298059361875155163224179409082484844752503264640753549469738115538878464000000000000000000000 : Int) = (10572640551324793609981463315488245015814872751383382699979826727910714600873632110741584385632202765430778626713077149057354323173227075965663634153588081584661105469101 : Int) * 72277687408028508345971776348759678305619949289223075869772362494845413110362124418934376027004329571480580756285712008632239427938887801142392950242672640 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G024082P00LogY * q11EdgeS001G024082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G024082P00LogY * q11EdgeS001G024082P00LogP6) / ((1 : Rat) - (q11EdgeS001G024082P00LogY ^ 2))))) + ((q11EdgeS001G024082P00LogK : Rat) * L2.lo)) = N3.frac (10572640551324793609981463315488245015814872751383382699979826727910714600873632110741584385632202765430778626713077149057354323173227075965663634153588081584661105469101) (6892937413027621111485650668025939779817576340601260745026813745007077513729298059361875155163224179409082484844752503264640753549469738115538878464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1238052331359007189359371446655824112607532475939898719404389137627006111546683800095011890266503309399673736362378044822695343678905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (563202759023598766332247607912413077706129474980959032751472954505288933327497073394293839171462308349199330568460093573757709828095229619291373638254592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (216833062224085525037915329046279034916859847867669227609317087484536239331086373256803128081012988714441742268857136025896718283816663403427178850728017920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((182665168311778727035491726810222849351340758496845343038861575006039375686405880479742256087628844190180049558088198270166165624664 : Int) * 563202759023598766332247607912413077706129474980959032751472954505288933327497073394293839171462308349199330568460093573757709828095229619291373638254592 + (2120092967786099303205996660551794143599279896291732015941114173176465417716204827052859175685897372692072921476941902822979587038835542729 : Int) * 1238052331359007189359371446655824112607532475939898719404389137627006111546683800095011890266503309399673736362378044822695343678905) * (216833062224085525037915329046279034916859847867669227609317087484536239331086373256803128081012988714441742268857136025896718283816663403427178850728017920 : Int) = (31992062696771904247479707792651924538103465738637683037017799884967351570200418414210212291045117661768765346607448254883480479193555287692462891014207561 : Int) * 1238052331359007189359371446655824112607532475939898719404389137627006111546683800095011890266503309399673736362378044822695343678905 * 563202759023598766332247607912413077706129474980959032751472954505288933327497073394293839171462308349199330568460093573757709828095229619291373638254592 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G024082P00LogY * q11EdgeS001G024082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G024082P00LogY * q11EdgeS001G024082P00LogP6) / ((1 : Rat) - (q11EdgeS001G024082P00LogY ^ 2))))) = N3.frac (31992062696771904247479707792651924538103465738637683037017799884967351570200418414210212291045117661768765346607448254883480479193555287692462891014207561) (216833062224085525037915329046279034916859847867669227609317087484536239331086373256803128081012988714441742268857136025896718283816663403427178850728017920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (216833062224085525037915329046279034916859847867669227609317087484536239331086373256803128081012988714441742268857136025896718283816663403427178850728017920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1274314607012 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (216833062224085525037915329046279034916859847867669227609317087484536239331086373256803128081012988714441742268857136025896718283816663403427178850728017920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((31992062696771904247479707792651924538103465738637683037017799884967351570200418414210212291045117661768765346607448254883480479193555287692462891014207561 : Int) * 1274314607012 + (1 : Int) * 216833062224085525037915329046279034916859847867669227609317087484536239331086373256803128081012988714441742268857136025896718283816663403427178850728017920) * (216833062224085525037915329046279034916859847867669227609317087484536239331086373256803128081012988714441742268857136025896718283816663403427178850728017920 : Int) = (31992062696942060864245259508278400683847560878848165381575232584531963792439318711665736607802272150134390064628164033787369749827216043521978964617115721 : Int) * 216833062224085525037915329046279034916859847867669227609317087484536239331086373256803128081012988714441742268857136025896718283816663403427178850728017920 * 1274314607012 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G024082P00LogY * q11EdgeS001G024082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G024082P00LogY * q11EdgeS001G024082P00LogP6) / ((1 : Rat) - (q11EdgeS001G024082P00LogY ^ 2))))) + ((q11EdgeS001G024082P00LogUp - q11EdgeS001G024082P00LogDown) / q11EdgeS001G024082P00LogDown)) = N3.frac (31992062696942060864245259508278400683847560878848165381575232584531963792439318711665736607802272150134390064628164033787369749827216043521978964617115721) (216833062224085525037915329046279034916859847867669227609317087484536239331086373256803128081012988714441742268857136025896718283816663403427178850728017920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G024082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (216833062224085525037915329046279034916859847867669227609317087484536239331086373256803128081012988714441742268857136025896718283816663403427178850728017920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (20678812239082863334456952004077819339452729021803782235080441235021232541187894178085625465489672538227247454534257509793922260648409214346616635392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((31992062696942060864245259508278400683847560878848165381575232584531963792439318711665736607802272150134390064628164033787369749827216043521978964617115721 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 216833062224085525037915329046279034916859847867669227609317087484536239331086373256803128081012988714441742268857136025896718283816663403427178850728017920) * (20678812239082863334456952004077819339452729021803782235080441235021232541187894178085625465489672538227247454534257509793922260648409214346616635392000000000000000000000 : Int) = (31717921653990763914125642725141542051729338739817721252473135067016924813760849978960539430198320135629161166542860240171550846453403602065704416172545061481321569209337 : Int) * 216833062224085525037915329046279034916859847867669227609317087484536239331086373256803128081012988714441742268857136025896718283816663403427178850728017920 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G024082P00LogY * q11EdgeS001G024082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G024082P00LogY * q11EdgeS001G024082P00LogP6) / ((1 : Rat) - (q11EdgeS001G024082P00LogY ^ 2))))) + ((q11EdgeS001G024082P00LogUp - q11EdgeS001G024082P00LogDown) / q11EdgeS001G024082P00LogDown)) + ((q11EdgeS001G024082P00LogK : Rat) * L2.hi)) = N3.frac (31717921653990763914125642725141542051729338739817721252473135067016924813760849978960539430198320135629161166542860240171550846453403602065704416172545061481321569209337) (20678812239082863334456952004077819339452729021803782235080441235021232541187894178085625465489672538227247454534257509793922260648409214346616635392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (6892937413027621111485650668025939779817576340601260745026813745007077513729298059361875155163224179409082484844752503264640753549469738115538878464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1686471314900 : Int) * 6892937413027621111485650668025939779817576340601260745026813745007077513729298059361875155163224179409082484844752503264640753549469738115538878464000000000000000000000 ≤ (10572640551324793609981463315488245015814872751383382699979826727910714600873632110741584385632202765430778626713077149057354323173227075965663634153588081584661105469101 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5573329471757236611140061754965148678912403028852915668062338012665292932822294481963963491775266489716256120135801541484588480412128987046007260543821627646856581349376 rfl
  have hInt114 : (10572640551324793609981463315488245015814872751383382699979826727910714600873632110741584385632202765430778626713077149057354323173227075965663634153588081584661105469101 : Int) * 1099511627776 < ((1686471314900 : Int)+1) * 6892937413027621111485650668025939779817576340601260745026813745007077513729298059361875155163224179409082484844752503264640753549469738115538878464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1319607941270384500345588913060791100905173311748345076964475732341784580907003577397911663387957689692826364708950961780052273137340751069531617920178372353143418650623 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G024082P00LogY * q11EdgeS001G024082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G024082P00LogY * q11EdgeS001G024082P00LogP6) / ((1 : Rat) - (q11EdgeS001G024082P00LogY ^ 2))))) + ((q11EdgeS001G024082P00LogK : Rat) * L2.lo))) = N3.frac (1686471314900) 1099511627776 := root129_rdn_cert (1686471314900 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (20678812239082863334456952004077819339452729021803782235080441235021232541187894178085625465489672538227247454534257509793922260648409214346616635392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1686471314902 : Int)-1) * 20678812239082863334456952004077819339452729021803782235080441235021232541187894178085625465489672538227247454534257509793922260648409214346616635392000000000000000000000 < (31717921653990763914125642725141542051729338739817721252473135067016924813760849978960539430198320135629161166542860240171550846453403602065704416172545061481321569209337 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14054567732309325404822365960108854458811115026589784112167436129160269728930623617008259446359885924692816050002216216435294469701508059840026653845876381056766167744511 rfl
  have hInt118 : (31717921653990763914125642725141542051729338739817721252473135067016924813760849978960539430198320135629161166542860240171550846453403602065704416172545061481321569209337 : Int) * 1099511627776 ≤ (1686471314902 : Int) * 20678812239082863334456952004077819339452729021803782235080441235021232541187894178085625465489672538227247454534257509793922260648409214346616635392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6624244506773537929634586043968964880641613995213998122913005105860962812257270561077366019129786613534431404532041293358627790946901154506589981546123618943233832255488 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G024082P00LogY * q11EdgeS001G024082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G024082P00LogY * q11EdgeS001G024082P00LogP6) / ((1 : Rat) - (q11EdgeS001G024082P00LogY ^ 2))))) + ((q11EdgeS001G024082P00LogUp - q11EdgeS001G024082P00LogDown) / q11EdgeS001G024082P00LogDown)) + ((q11EdgeS001G024082P00LogK : Rat) * L2.hi))) = N3.frac (1686471314902) 1099511627776 := root129_rup_cert (1686471314902 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G024082P00LogPositive.lo = N3.frac (421617828725) (274877906944) := rfl
  have hBridge121 : q11EdgeS001G024082P00LogPositive.hi = N3.frac (843235657451) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1686471314900 : Int) * 274877906944 = (421617828725 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G024082P00LogY * q11EdgeS001G024082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G024082P00LogY * q11EdgeS001G024082P00LogP6) / ((1 : Rat) - (q11EdgeS001G024082P00LogY ^ 2))))) + ((q11EdgeS001G024082P00LogK : Rat) * L2.lo))) = q11EdgeS001G024082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1686471314902 : Int) * 549755813888 = (843235657451 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G024082P00LogY * q11EdgeS001G024082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G024082P00LogY * q11EdgeS001G024082P00LogP6) / ((1 : Rat) - (q11EdgeS001G024082P00LogY ^ 2))))) + ((q11EdgeS001G024082P00LogUp - q11EdgeS001G024082P00LogDown) / q11EdgeS001G024082P00LogDown)) + ((q11EdgeS001G024082P00LogK : Rat) * L2.hi))) = q11EdgeS001G024082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G024082P00LogValue : QI := ⟨((421617828725 : Rat) / 274877906944), ((843235657451 : Rat) / 549755813888)⟩
theorem q11EdgeS001G024082P00LogValue_exact : logI q11EdgeS001G024082P00LogArgument = q11EdgeS001G024082P00LogValue := by
  refine q11LogI082_exact q11EdgeS001G024082P00LogArgument q11EdgeS001G024082P00LogK q11EdgeS001G024082P00LogPositive q11EdgeS001G024082P00LogValue q11EdgeS001G024082P00LogK_exact q11EdgeS001G024082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082P00LogArgument = N3.frac (7279197059677851841329715797268661839583041) (1570169910151305226732974699985476025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1570169910151305226732974699985476025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570169910151305226732974699985476024999999 rfl
  have hInt7 : (0 : Int) * 1570169910151305226732974699985476025000000 < (7279197059677851841329715797268661839583041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7279197059677851841329715797268661839583040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G024082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G024082P00LogPositive.lo = N3.frac (421617828725) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G024082P00LogPositive.hi = N3.frac (843235657451) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G024082P00LogValue.lo = N3.frac (421617828725) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G024082P00LogValue.hi = N3.frac (843235657451) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (421617828725 : Int) * 274877906944 = (421617828725 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G024082P00LogPositive.lo = q11EdgeS001G024082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (843235657451 : Int) * 549755813888 = (843235657451 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G024082P00LogPositive.hi = q11EdgeS001G024082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G024082P00AtanMagnitude : Rat := ((2694273703833741059679 : Rat) / 141726033275000000000)
def q11EdgeS001G024082P00AtanReduced : Rat := ((141726033275000000000 : Rat) / 2694273703833741059679)
def q11EdgeS001G024082P00AtanRatio : Rat := ((141726033275000000000 : Rat) / 2694273703833741059679)
def q11EdgeS001G024082P00AtanDown : Rat := ((57837264759 : Rat) / 1099511627776)
def q11EdgeS001G024082P00AtanUp : Rat := ((7229658095 : Rat) / 137438953472)
def q11EdgeS001G024082P00AtanIndex : Nat := 0
theorem q11EdgeS001G024082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G024082P00AtanArgument = q11EdgeS001G024082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G024082P00AtanArgument = N3.frac (2694273703833741059679) (141726033275000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (141726033275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141726033274999999999 rfl
  have hInt5 : (0 : Int) * 141726033275000000000 ≤ (2694273703833741059679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2694273703833741059679 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G024082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G024082P00AtanMagnitude = N3.frac (2694273703833741059679) (141726033275000000000) := rfl
  have hInt8 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2694273703833741059679 : Int) * 141726033275000000000 = (2694273703833741059679 : Int) * 141726033275000000000 := rfl
  have hBridge11 : q11EdgeS001G024082P00AtanArgument = q11EdgeS001G024082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G024082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G024082P00AtanMagnitude = q11EdgeS001G024082P00AtanReduced := by
  have hBridge1 : q11EdgeS001G024082P00AtanMagnitude = N3.frac (2694273703833741059679) (141726033275000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (141726033275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141726033274999999999 rfl
  have hInt5 : (1 : Int) * 141726033275000000000 < (2694273703833741059679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2552547670558741059678 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G024082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2694273703833741059679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2694273703833741059679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 141726033275000000000 * (2694273703833741059679 : Int) = (141726033275000000000 : Int) * 1 * (2694273703833741059679 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G024082P00AtanMagnitude) = N3.frac (141726033275000000000) (2694273703833741059679) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G024082P00AtanReduced = N3.frac (141726033275000000000) (2694273703833741059679) := rfl
  have hInt14 : (2694273703833741059679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2694273703833741059679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (141726033275000000000 : Int) * 2694273703833741059679 = (141726033275000000000 : Int) * 2694273703833741059679 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G024082P00AtanMagnitude) = q11EdgeS001G024082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G024082P00AtanIndex_exact : atIdx q11EdgeS001G024082P00AtanReduced = q11EdgeS001G024082P00AtanIndex := by
  have hBridge1 : q11EdgeS001G024082P00AtanReduced = N3.frac (141726033275000000000) (2694273703833741059679) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2694273703833741059679 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2694273703833741059678 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (141726033275000000000 : Int) * 8 < (1 : Int) * 2694273703833741059679 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1560465437633741059678 rfl
  have hBridge13 : q11EdgeS001G024082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G024082P00AtanIndex]
theorem q11EdgeS001G024082P00AtanRatio_exact : (q11EdgeS001G024082P00AtanReduced - (q11EdgeS001G024082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G024082P00AtanReduced * ((q11EdgeS001G024082P00AtanIndex : Rat) / 4)) = q11EdgeS001G024082P00AtanRatio := by
  have hBridge1 : q11EdgeS001G024082P00AtanReduced = N3.frac (141726033275000000000) (2694273703833741059679) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G024082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G024082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G024082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G024082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2694273703833741059679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2694273703833741059679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((141726033275000000000 : Int) * 1 - (0 : Int) * 2694273703833741059679) * (2694273703833741059679 : Int) = (141726033275000000000 : Int) * 2694273703833741059679 * 1 := rfl
  have hBridge16 : (q11EdgeS001G024082P00AtanReduced - ((q11EdgeS001G024082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (141726033275000000000) (2694273703833741059679) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2694273703833741059679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (141726033275000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2694273703833741059679 * 1 := rfl
  have hBridge22 : (q11EdgeS001G024082P00AtanReduced * ((q11EdgeS001G024082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G024082P00AtanReduced * ((q11EdgeS001G024082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2694273703833741059679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2694273703833741059679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (141726033275000000000 : Int) * 1 * (2694273703833741059679 : Int) = (141726033275000000000 : Int) * 2694273703833741059679 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G024082P00AtanReduced - ((q11EdgeS001G024082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G024082P00AtanReduced * ((q11EdgeS001G024082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (141726033275000000000) (2694273703833741059679) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G024082P00AtanRatio = N3.frac (141726033275000000000) (2694273703833741059679) := rfl
  have hInt35 : (2694273703833741059679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2694273703833741059679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (141726033275000000000 : Int) * 2694273703833741059679 = (141726033275000000000 : Int) * 2694273703833741059679 := rfl
  have hBridge38 : ((q11EdgeS001G024082P00AtanReduced - ((q11EdgeS001G024082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G024082P00AtanReduced * ((q11EdgeS001G024082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G024082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G024082P00AtanDown_exact : rdn q11EdgeS001G024082P00AtanRatio = q11EdgeS001G024082P00AtanDown := by
  have hBridge1 : q11EdgeS001G024082P00AtanRatio = N3.frac (141726033275000000000) (2694273703833741059679) := rfl
  have hInt2 : 0 < (2694273703833741059679 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (57837264759 : Int) * 2694273703833741059679 ≤ (141726033275000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2587155260296457447639 rfl
  have hInt4 : (141726033275000000000 : Int) * 1099511627776 < ((57837264759 : Int)+1) * 2694273703833741059679 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107118443537283612039 rfl
  have hBridge5 : (rdn q11EdgeS001G024082P00AtanRatio) = N3.frac (57837264759) 1099511627776 := root129_rdn_cert (57837264759 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G024082P00AtanDown = N3.frac (57837264759) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57837264759 : Int) * 1099511627776 = (57837264759 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G024082P00AtanRatio) = q11EdgeS001G024082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G024082P00AtanUp_exact : rup q11EdgeS001G024082P00AtanRatio = q11EdgeS001G024082P00AtanUp := by
  have hBridge1 : q11EdgeS001G024082P00AtanRatio = N3.frac (141726033275000000000) (2694273703833741059679) := rfl
  have hInt2 : 0 < (2694273703833741059679 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((57837264760 : Int)-1) * 2694273703833741059679 < (141726033275000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2587155260296457447638 rfl
  have hInt4 : (141726033275000000000 : Int) * 1099511627776 ≤ (57837264760 : Int) * 2694273703833741059679 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 107118443537283612040 rfl
  have hBridge5 : (rup q11EdgeS001G024082P00AtanRatio) = N3.frac (57837264760) 1099511627776 := root129_rup_cert (57837264760 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G024082P00AtanUp = N3.frac (7229658095) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57837264760 : Int) * 137438953472 = (7229658095 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G024082P00AtanRatio) = q11EdgeS001G024082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G024082P00AtanH0 : Rat := ((993250755700723677273320474302791802712947948311028927794102868413714799321839589416767872640931251798135656984203759342637 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G024082P00AtanH1 : Rat := ((820992406699038468995395324133580562934084868266945198172139542489868946881282996314543422524673449 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G024082P00AtanH2 : Rat := ((135778909615250130481233065027332538330027397778347978257760788761815211277 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G024082P00AtanH3 : Rat := ((16041997355594255850598877465167306147547137806695 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G024082P00AtanH4 : Rat := ((13268077673007696951815207 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G024082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G024082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G024082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G024082P00AtanP1 : Rat := ((3345149194802663328081 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G024082P00AtanP2 : Rat := ((11190023135488906806611297851674067043142561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G024082P00AtanP3 : Rat := ((37432296881503890611311809598272515107429773306375361021197555441 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G024082P00AtanP4 : Rat := ((125216617772776985178917817690768074381339546191944187073600642030523777192454569638721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G024082P00AtanP5 : Rat := ((418868268118517794265550552405623552043331552276337621951564557594587488101293531097482931648486375664224401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G024082P00AtanP6 : Rat := ((1401176849825045894077598373235932449666813396115096873016193873898132924568322643059865217544473209232228187557114758674268704481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G024082P00AtanH6_exact : hsum (-q11EdgeS001G024082P00AtanDown ^ 2) 6 0 = q11EdgeS001G024082P00AtanH6 := by
  have hBridge1 : q11EdgeS001G024082P00AtanDown = N3.frac (57837264759) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57837264759 : Int) * (57837264759 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3345149194802663328081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082P00AtanDown * q11EdgeS001G024082P00AtanDown) = N3.frac (3345149194802663328081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P00AtanDown ^ 2) = (q11EdgeS001G024082P00AtanDown * q11EdgeS001G024082P00AtanDown) := pow_two q11EdgeS001G024082P00AtanDown
  have hBridge8 : (q11EdgeS001G024082P00AtanDown ^ 2) = N3.frac (3345149194802663328081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082P00AtanDown ^ 2)) = N3.frac (-3345149194802663328081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3345149194802663328081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G024082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G024082P00AtanH5_exact : hsum (-q11EdgeS001G024082P00AtanDown ^ 2) 5 1 = q11EdgeS001G024082P00AtanH5 := by
  have hBridge1 : q11EdgeS001G024082P00AtanDown = N3.frac (57837264759) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57837264759 : Int) * (57837264759 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3345149194802663328081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082P00AtanDown * q11EdgeS001G024082P00AtanDown) = N3.frac (3345149194802663328081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P00AtanDown ^ 2) = (q11EdgeS001G024082P00AtanDown * q11EdgeS001G024082P00AtanDown) := pow_two q11EdgeS001G024082P00AtanDown
  have hBridge8 : (q11EdgeS001G024082P00AtanDown ^ 2) = N3.frac (3345149194802663328081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082P00AtanDown ^ 2)) = N3.frac (-3345149194802663328081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3345149194802663328081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3345149194802663328081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G024082P00AtanDown ^ 2)) * q11EdgeS001G024082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G024082P00AtanDown ^ 2)) * q11EdgeS001G024082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G024082P00AtanDown ^ 2)) * q11EdgeS001G024082P00AtanH6)) = q11EdgeS001G024082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082P00AtanDown ^ 2) 5 0 q11EdgeS001G024082P00AtanH6 q11EdgeS001G024082P00AtanH5 q11EdgeS001G024082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_aa7c0e73a0cc0b27 : q11EdgeS001G024082P00AtanH4 = N3.frac (13268077673007696951815207) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G024082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P00AtanH4_exact : hsum (-q11EdgeS001G024082P00AtanDown ^ 2) 4 2 = q11EdgeS001G024082P00AtanH4 := by
  have hBridge1 : q11EdgeS001G024082P00AtanDown = N3.frac (57837264759) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57837264759 : Int) * (57837264759 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3345149194802663328081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082P00AtanDown * q11EdgeS001G024082P00AtanDown) = N3.frac (3345149194802663328081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P00AtanDown ^ 2) = (q11EdgeS001G024082P00AtanDown * q11EdgeS001G024082P00AtanDown) := pow_two q11EdgeS001G024082P00AtanDown
  have hBridge8 : (q11EdgeS001G024082P00AtanDown ^ 2) = N3.frac (3345149194802663328081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082P00AtanDown ^ 2)) = N3.frac (-3345149194802663328081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3345149194802663328081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082P00AtanH4 = N3.frac (13268077673007696951815207) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_aa7c0e73a0cc0b27
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3345149194802663328081 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3345149194802663328081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G024082P00AtanDown ^ 2)) * q11EdgeS001G024082P00AtanH5) = N3.frac (-3345149194802663328081) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3345149194802663328081 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13268077673007696951815207 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G024082P00AtanDown ^ 2)) * q11EdgeS001G024082P00AtanH5)) = N3.frac (13268077673007696951815207) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13268077673007696951815207 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13268077673007696951815207 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G024082P00AtanDown ^ 2)) * q11EdgeS001G024082P00AtanH5)) = q11EdgeS001G024082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082P00AtanDown ^ 2) 4 1 q11EdgeS001G024082P00AtanH5 q11EdgeS001G024082P00AtanH4 q11EdgeS001G024082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_24c38350a24bf6dd : q11EdgeS001G024082P00AtanH3 = N3.frac (16041997355594255850598877465167306147547137806695) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G024082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P00AtanH3_exact : hsum (-q11EdgeS001G024082P00AtanDown ^ 2) 3 3 = q11EdgeS001G024082P00AtanH3 := by
  have hBridge1 : q11EdgeS001G024082P00AtanDown = N3.frac (57837264759) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57837264759 : Int) * (57837264759 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3345149194802663328081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082P00AtanDown * q11EdgeS001G024082P00AtanDown) = N3.frac (3345149194802663328081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P00AtanDown ^ 2) = (q11EdgeS001G024082P00AtanDown * q11EdgeS001G024082P00AtanDown) := pow_two q11EdgeS001G024082P00AtanDown
  have hBridge8 : (q11EdgeS001G024082P00AtanDown ^ 2) = N3.frac (3345149194802663328081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082P00AtanDown ^ 2)) = N3.frac (-3345149194802663328081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3345149194802663328081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082P00AtanH3 = N3.frac (16041997355594255850598877465167306147547137806695) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_24c38350a24bf6dd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082P00AtanH4 = N3.frac (13268077673007696951815207) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_aa7c0e73a0cc0b27
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3345149194802663328081 : Int) * (13268077673007696951815207 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-4931522149382321377379384958829581238302880863 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082P00AtanDown ^ 2)) * q11EdgeS001G024082P00AtanH4) = N3.frac (-4931522149382321377379384958829581238302880863) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-4931522149382321377379384958829581238302880863 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16041997355594255850598877465167306147547137806695 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G024082P00AtanDown ^ 2)) * q11EdgeS001G024082P00AtanH4)) = N3.frac (16041997355594255850598877465167306147547137806695) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16041997355594255850598877465167306147547137806695 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16041997355594255850598877465167306147547137806695 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G024082P00AtanDown ^ 2)) * q11EdgeS001G024082P00AtanH4)) = q11EdgeS001G024082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082P00AtanDown ^ 2) 3 2 q11EdgeS001G024082P00AtanH4 q11EdgeS001G024082P00AtanH3 q11EdgeS001G024082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_22a0b099f2d9a4af : q11EdgeS001G024082P00AtanH2 = N3.frac (135778909615250130481233065027332538330027397778347978257760788761815211277) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G024082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P00AtanH2_exact : hsum (-q11EdgeS001G024082P00AtanDown ^ 2) 2 4 = q11EdgeS001G024082P00AtanH2 := by
  have hBridge1 : q11EdgeS001G024082P00AtanDown = N3.frac (57837264759) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57837264759 : Int) * (57837264759 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3345149194802663328081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082P00AtanDown * q11EdgeS001G024082P00AtanDown) = N3.frac (3345149194802663328081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P00AtanDown ^ 2) = (q11EdgeS001G024082P00AtanDown * q11EdgeS001G024082P00AtanDown) := pow_two q11EdgeS001G024082P00AtanDown
  have hBridge8 : (q11EdgeS001G024082P00AtanDown ^ 2) = N3.frac (3345149194802663328081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082P00AtanDown ^ 2)) = N3.frac (-3345149194802663328081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3345149194802663328081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082P00AtanH2 = N3.frac (135778909615250130481233065027332538330027397778347978257760788761815211277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_22a0b099f2d9a4af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082P00AtanH3 = N3.frac (16041997355594255850598877465167306147547137806695) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_24c38350a24bf6dd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3345149194802663328081 : Int) * (16041997355594255850598877465167306147547137806695 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-53662874537092579336168505974437477737772456214936303520577747543302295 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082P00AtanDown ^ 2)) * q11EdgeS001G024082P00AtanH3) = N3.frac (-53662874537092579336168505974437477737772456214936303520577747543302295) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-53662874537092579336168505974437477737772456214936303520577747543302295 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135778909615250130481233065027332538330027397778347978257760788761815211277 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G024082P00AtanDown ^ 2)) * q11EdgeS001G024082P00AtanH3)) = N3.frac (135778909615250130481233065027332538330027397778347978257760788761815211277) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135778909615250130481233065027332538330027397778347978257760788761815211277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135778909615250130481233065027332538330027397778347978257760788761815211277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G024082P00AtanDown ^ 2)) * q11EdgeS001G024082P00AtanH3)) = q11EdgeS001G024082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082P00AtanDown ^ 2) 2 3 q11EdgeS001G024082P00AtanH3 q11EdgeS001G024082P00AtanH2 q11EdgeS001G024082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4f318e7e76350aa8 : q11EdgeS001G024082P00AtanH1 = N3.frac (820992406699038468995395324133580562934084868266945198172139542489868946881282996314543422524673449) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G024082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P00AtanH1_exact : hsum (-q11EdgeS001G024082P00AtanDown ^ 2) 1 5 = q11EdgeS001G024082P00AtanH1 := by
  have hBridge1 : q11EdgeS001G024082P00AtanDown = N3.frac (57837264759) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57837264759 : Int) * (57837264759 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3345149194802663328081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082P00AtanDown * q11EdgeS001G024082P00AtanDown) = N3.frac (3345149194802663328081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P00AtanDown ^ 2) = (q11EdgeS001G024082P00AtanDown * q11EdgeS001G024082P00AtanDown) := pow_two q11EdgeS001G024082P00AtanDown
  have hBridge8 : (q11EdgeS001G024082P00AtanDown ^ 2) = N3.frac (3345149194802663328081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082P00AtanDown ^ 2)) = N3.frac (-3345149194802663328081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3345149194802663328081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082P00AtanH1 = N3.frac (820992406699038468995395324133580562934084868266945198172139542489868946881282996314543422524673449) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4f318e7e76350aa8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082P00AtanH2 = N3.frac (135778909615250130481233065027332538330027397778347978257760788761815211277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_22a0b099f2d9a4af
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3345149194802663328081 : Int) * (135778909615250130481233065027332538330027397778347978257760788761815211277 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-454200710170637575562677580565667062652124280122039419157158840561882514754538481432326981969437 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082P00AtanDown ^ 2)) * q11EdgeS001G024082P00AtanH2) = N3.frac (-454200710170637575562677580565667062652124280122039419157158840561882514754538481432326981969437) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-454200710170637575562677580565667062652124280122039419157158840561882514754538481432326981969437 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (820992406699038468995395324133580562934084868266945198172139542489868946881282996314543422524673449 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G024082P00AtanDown ^ 2)) * q11EdgeS001G024082P00AtanH2)) = N3.frac (820992406699038468995395324133580562934084868266945198172139542489868946881282996314543422524673449) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (820992406699038468995395324133580562934084868266945198172139542489868946881282996314543422524673449 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (820992406699038468995395324133580562934084868266945198172139542489868946881282996314543422524673449 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G024082P00AtanDown ^ 2)) * q11EdgeS001G024082P00AtanH2)) = q11EdgeS001G024082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082P00AtanDown ^ 2) 1 4 q11EdgeS001G024082P00AtanH2 q11EdgeS001G024082P00AtanH1 q11EdgeS001G024082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e5e00411a8fef923 : q11EdgeS001G024082P00AtanH0 = N3.frac (993250755700723677273320474302791802712947948311028927794102868413714799321839589416767872640931251798135656984203759342637) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G024082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P00AtanH0_exact : hsum (-q11EdgeS001G024082P00AtanDown ^ 2) 0 6 = q11EdgeS001G024082P00AtanH0 := by
  have hBridge1 : q11EdgeS001G024082P00AtanDown = N3.frac (57837264759) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57837264759 : Int) * (57837264759 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3345149194802663328081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082P00AtanDown * q11EdgeS001G024082P00AtanDown) = N3.frac (3345149194802663328081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P00AtanDown ^ 2) = (q11EdgeS001G024082P00AtanDown * q11EdgeS001G024082P00AtanDown) := pow_two q11EdgeS001G024082P00AtanDown
  have hBridge8 : (q11EdgeS001G024082P00AtanDown ^ 2) = N3.frac (3345149194802663328081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082P00AtanDown ^ 2)) = N3.frac (-3345149194802663328081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3345149194802663328081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082P00AtanH0 = N3.frac (993250755700723677273320474302791802712947948311028927794102868413714799321839589416767872640931251798135656984203759342637) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e5e00411a8fef923
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082P00AtanH1 = N3.frac (820992406699038468995395324133580562934084868266945198172139542489868946881282996314543422524673449) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4f318e7e76350aa8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3345149194802663328081 : Int) * (820992406699038468995395324133580562934084868266945198172139542489868946881282996314543422524673449 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-915447362736129744208406918367768903988781928222124645700983854434535154644270515645588371921813304687064225304025607123 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082P00AtanDown ^ 2)) * q11EdgeS001G024082P00AtanH1) = N3.frac (-915447362736129744208406918367768903988781928222124645700983854434535154644270515645588371921813304687064225304025607123) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-915447362736129744208406918367768903988781928222124645700983854434535154644270515645588371921813304687064225304025607123 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993250755700723677273320474302791802712947948311028927794102868413714799321839589416767872640931251798135656984203759342637 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G024082P00AtanDown ^ 2)) * q11EdgeS001G024082P00AtanH1)) = N3.frac (993250755700723677273320474302791802712947948311028927794102868413714799321839589416767872640931251798135656984203759342637) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993250755700723677273320474302791802712947948311028927794102868413714799321839589416767872640931251798135656984203759342637 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993250755700723677273320474302791802712947948311028927794102868413714799321839589416767872640931251798135656984203759342637 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G024082P00AtanDown ^ 2)) * q11EdgeS001G024082P00AtanH1)) = q11EdgeS001G024082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082P00AtanDown ^ 2) 0 5 q11EdgeS001G024082P00AtanH1 q11EdgeS001G024082P00AtanH0 q11EdgeS001G024082P00AtanH1_exact hBridge33
theorem q11EdgeS001G024082P00AtanP0_exact : (q11EdgeS001G024082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G024082P00AtanP0 := by
  have hBridge1 : q11EdgeS001G024082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G024082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6a09ee288c9bb33a : q11EdgeS001G024082P00AtanP1 = N3.frac (3345149194802663328081) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G024082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P00AtanP1_exact : (q11EdgeS001G024082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G024082P00AtanP1 := by
  have hBridge1 : q11EdgeS001G024082P00AtanP1 = N3.frac (3345149194802663328081) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6a09ee288c9bb33a
  have hBridge2 : q11EdgeS001G024082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G024082P00AtanDown = N3.frac (57837264759) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57837264759 : Int) * (57837264759 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3345149194802663328081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G024082P00AtanDown * q11EdgeS001G024082P00AtanDown) = N3.frac (3345149194802663328081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P00AtanDown ^ 2) = (q11EdgeS001G024082P00AtanDown * q11EdgeS001G024082P00AtanDown) := pow_two q11EdgeS001G024082P00AtanDown
  have hBridge10 : (q11EdgeS001G024082P00AtanDown ^ 2) = N3.frac (3345149194802663328081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3345149194802663328081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3345149194802663328081 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P00AtanP0 * (q11EdgeS001G024082P00AtanDown ^ 2)) = N3.frac (3345149194802663328081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3345149194802663328081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3345149194802663328081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082P00AtanP0 * (q11EdgeS001G024082P00AtanDown ^ 2)) = q11EdgeS001G024082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P00AtanDown ^ 2) 0 q11EdgeS001G024082P00AtanP0 q11EdgeS001G024082P00AtanP1 q11EdgeS001G024082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bac90d60d5f3cfc8 : q11EdgeS001G024082P00AtanP2 = N3.frac (11190023135488906806611297851674067043142561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G024082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P00AtanP2_exact : (q11EdgeS001G024082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G024082P00AtanP2 := by
  have hBridge1 : q11EdgeS001G024082P00AtanP2 = N3.frac (11190023135488906806611297851674067043142561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bac90d60d5f3cfc8
  have hBridge2 : q11EdgeS001G024082P00AtanP1 = N3.frac (3345149194802663328081) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6a09ee288c9bb33a
  have hBridge3 : q11EdgeS001G024082P00AtanDown = N3.frac (57837264759) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57837264759 : Int) * (57837264759 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3345149194802663328081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G024082P00AtanDown * q11EdgeS001G024082P00AtanDown) = N3.frac (3345149194802663328081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P00AtanDown ^ 2) = (q11EdgeS001G024082P00AtanDown * q11EdgeS001G024082P00AtanDown) := pow_two q11EdgeS001G024082P00AtanDown
  have hBridge10 : (q11EdgeS001G024082P00AtanDown ^ 2) = N3.frac (3345149194802663328081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3345149194802663328081 : Int) * (3345149194802663328081 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (11190023135488906806611297851674067043142561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P00AtanP1 * (q11EdgeS001G024082P00AtanDown ^ 2)) = N3.frac (11190023135488906806611297851674067043142561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11190023135488906806611297851674067043142561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (11190023135488906806611297851674067043142561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082P00AtanP1 * (q11EdgeS001G024082P00AtanDown ^ 2)) = q11EdgeS001G024082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P00AtanDown ^ 2) 1 q11EdgeS001G024082P00AtanP1 q11EdgeS001G024082P00AtanP2 q11EdgeS001G024082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a50b26fec1ef0e8a : q11EdgeS001G024082P00AtanP3 = N3.frac (37432296881503890611311809598272515107429773306375361021197555441) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G024082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P00AtanP3_exact : (q11EdgeS001G024082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G024082P00AtanP3 := by
  have hBridge1 : q11EdgeS001G024082P00AtanP3 = N3.frac (37432296881503890611311809598272515107429773306375361021197555441) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a50b26fec1ef0e8a
  have hBridge2 : q11EdgeS001G024082P00AtanP2 = N3.frac (11190023135488906806611297851674067043142561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bac90d60d5f3cfc8
  have hBridge3 : q11EdgeS001G024082P00AtanDown = N3.frac (57837264759) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57837264759 : Int) * (57837264759 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3345149194802663328081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G024082P00AtanDown * q11EdgeS001G024082P00AtanDown) = N3.frac (3345149194802663328081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P00AtanDown ^ 2) = (q11EdgeS001G024082P00AtanDown * q11EdgeS001G024082P00AtanDown) := pow_two q11EdgeS001G024082P00AtanDown
  have hBridge10 : (q11EdgeS001G024082P00AtanDown ^ 2) = N3.frac (3345149194802663328081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11190023135488906806611297851674067043142561 : Int) * (3345149194802663328081 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (37432296881503890611311809598272515107429773306375361021197555441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P00AtanP2 * (q11EdgeS001G024082P00AtanDown ^ 2)) = N3.frac (37432296881503890611311809598272515107429773306375361021197555441) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37432296881503890611311809598272515107429773306375361021197555441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (37432296881503890611311809598272515107429773306375361021197555441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082P00AtanP2 * (q11EdgeS001G024082P00AtanDown ^ 2)) = q11EdgeS001G024082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P00AtanDown ^ 2) 2 q11EdgeS001G024082P00AtanP2 q11EdgeS001G024082P00AtanP3 q11EdgeS001G024082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_943a559cfc3e7815 : q11EdgeS001G024082P00AtanP4 = N3.frac (125216617772776985178917817690768074381339546191944187073600642030523777192454569638721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G024082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P00AtanP4_exact : (q11EdgeS001G024082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G024082P00AtanP4 := by
  have hBridge1 : q11EdgeS001G024082P00AtanP4 = N3.frac (125216617772776985178917817690768074381339546191944187073600642030523777192454569638721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_943a559cfc3e7815
  have hBridge2 : q11EdgeS001G024082P00AtanP3 = N3.frac (37432296881503890611311809598272515107429773306375361021197555441) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a50b26fec1ef0e8a
  have hBridge3 : q11EdgeS001G024082P00AtanDown = N3.frac (57837264759) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57837264759 : Int) * (57837264759 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3345149194802663328081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G024082P00AtanDown * q11EdgeS001G024082P00AtanDown) = N3.frac (3345149194802663328081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P00AtanDown ^ 2) = (q11EdgeS001G024082P00AtanDown * q11EdgeS001G024082P00AtanDown) := pow_two q11EdgeS001G024082P00AtanDown
  have hBridge10 : (q11EdgeS001G024082P00AtanDown ^ 2) = N3.frac (3345149194802663328081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37432296881503890611311809598272515107429773306375361021197555441 : Int) * (3345149194802663328081 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (125216617772776985178917817690768074381339546191944187073600642030523777192454569638721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P00AtanP3 * (q11EdgeS001G024082P00AtanDown ^ 2)) = N3.frac (125216617772776985178917817690768074381339546191944187073600642030523777192454569638721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (125216617772776985178917817690768074381339546191944187073600642030523777192454569638721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (125216617772776985178917817690768074381339546191944187073600642030523777192454569638721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082P00AtanP3 * (q11EdgeS001G024082P00AtanDown ^ 2)) = q11EdgeS001G024082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P00AtanDown ^ 2) 3 q11EdgeS001G024082P00AtanP3 q11EdgeS001G024082P00AtanP4 q11EdgeS001G024082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9e70cb9349c01ed4 : q11EdgeS001G024082P00AtanP5 = N3.frac (418868268118517794265550552405623552043331552276337621951564557594587488101293531097482931648486375664224401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G024082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P00AtanP5_exact : (q11EdgeS001G024082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G024082P00AtanP5 := by
  have hBridge1 : q11EdgeS001G024082P00AtanP5 = N3.frac (418868268118517794265550552405623552043331552276337621951564557594587488101293531097482931648486375664224401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9e70cb9349c01ed4
  have hBridge2 : q11EdgeS001G024082P00AtanP4 = N3.frac (125216617772776985178917817690768074381339546191944187073600642030523777192454569638721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_943a559cfc3e7815
  have hBridge3 : q11EdgeS001G024082P00AtanDown = N3.frac (57837264759) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57837264759 : Int) * (57837264759 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3345149194802663328081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G024082P00AtanDown * q11EdgeS001G024082P00AtanDown) = N3.frac (3345149194802663328081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P00AtanDown ^ 2) = (q11EdgeS001G024082P00AtanDown * q11EdgeS001G024082P00AtanDown) := pow_two q11EdgeS001G024082P00AtanDown
  have hBridge10 : (q11EdgeS001G024082P00AtanDown ^ 2) = N3.frac (3345149194802663328081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (125216617772776985178917817690768074381339546191944187073600642030523777192454569638721 : Int) * (3345149194802663328081 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (418868268118517794265550552405623552043331552276337621951564557594587488101293531097482931648486375664224401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P00AtanP4 * (q11EdgeS001G024082P00AtanDown ^ 2)) = N3.frac (418868268118517794265550552405623552043331552276337621951564557594587488101293531097482931648486375664224401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (418868268118517794265550552405623552043331552276337621951564557594587488101293531097482931648486375664224401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (418868268118517794265550552405623552043331552276337621951564557594587488101293531097482931648486375664224401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082P00AtanP4 * (q11EdgeS001G024082P00AtanDown ^ 2)) = q11EdgeS001G024082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P00AtanDown ^ 2) 4 q11EdgeS001G024082P00AtanP4 q11EdgeS001G024082P00AtanP5 q11EdgeS001G024082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d678c128de14200c : q11EdgeS001G024082P00AtanP6 = N3.frac (1401176849825045894077598373235932449666813396115096873016193873898132924568322643059865217544473209232228187557114758674268704481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G024082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P00AtanP6_exact : (q11EdgeS001G024082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G024082P00AtanP6 := by
  have hBridge1 : q11EdgeS001G024082P00AtanP6 = N3.frac (1401176849825045894077598373235932449666813396115096873016193873898132924568322643059865217544473209232228187557114758674268704481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d678c128de14200c
  have hBridge2 : q11EdgeS001G024082P00AtanP5 = N3.frac (418868268118517794265550552405623552043331552276337621951564557594587488101293531097482931648486375664224401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9e70cb9349c01ed4
  have hBridge3 : q11EdgeS001G024082P00AtanDown = N3.frac (57837264759) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57837264759 : Int) * (57837264759 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3345149194802663328081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G024082P00AtanDown * q11EdgeS001G024082P00AtanDown) = N3.frac (3345149194802663328081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P00AtanDown ^ 2) = (q11EdgeS001G024082P00AtanDown * q11EdgeS001G024082P00AtanDown) := pow_two q11EdgeS001G024082P00AtanDown
  have hBridge10 : (q11EdgeS001G024082P00AtanDown ^ 2) = N3.frac (3345149194802663328081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (418868268118517794265550552405623552043331552276337621951564557594587488101293531097482931648486375664224401 : Int) * (3345149194802663328081 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1401176849825045894077598373235932449666813396115096873016193873898132924568322643059865217544473209232228187557114758674268704481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P00AtanP5 * (q11EdgeS001G024082P00AtanDown ^ 2)) = N3.frac (1401176849825045894077598373235932449666813396115096873016193873898132924568322643059865217544473209232228187557114758674268704481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1401176849825045894077598373235932449666813396115096873016193873898132924568322643059865217544473209232228187557114758674268704481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1401176849825045894077598373235932449666813396115096873016193873898132924568322643059865217544473209232228187557114758674268704481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082P00AtanP5 * (q11EdgeS001G024082P00AtanDown ^ 2)) = q11EdgeS001G024082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P00AtanDown ^ 2) 5 q11EdgeS001G024082P00AtanP5 q11EdgeS001G024082P00AtanP6 q11EdgeS001G024082P00AtanP5_exact hBridge19
def q11EdgeS001G024082P00AtanSeries : QI := ⟨((902837637573546471459738640993380090931322526747788585074190835493361135444252556242088193079069032149877050348451431281391859382784973648078085912188700275689 : Rat) / (5005 * 2 ^ 520)), ((902837637589170885355052238996271882987221270968090309764803365860147124836545685717414602613221582410530252624724586922678794947914604090707518147302230117399 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G024082P00AtanShifted : QI := ⟨((902837637573546471459738640993380090931322526747788585074190835493361135444252556242088193079069032149877050348451431281391859382784973648078085912188700275689 : Rat) / (5005 * 2 ^ 520)), ((902837637589170885355052238996271882987221270968090309764803365860147124836545685717414602613221582410530252624724586922678794947914604090707518147302230117399 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G024082P00AtanPositive : QI := ⟨((497476915962048429532025412174562737309874170058148755891067000742995660415511377184974849443720873839124391601038459737436285959387480375331507332561834898303132442751031173 : Rat) / (95462799072265625 * 2 ^ 520)), ((497476915962346441578480974360332315215807736685056250575700185930522918302919468796996973135592816771498139040996070931292341327075002017612446837375219609519388251180607611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G024082P00AtanValue : QI := ⟨((417331204771 : Rat) / 274877906944), ((834662409543 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_ff5ae49f48bfe79f : q11EdgeS001G024082P00AtanSeries.lo = N3.frac (902837637573546471459738640993380090931322526747788585074190835493361135444252556242088193079069032149877050348451431281391859382784973648078085912188700275689) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G024082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a95d7123e9cd364b : q11EdgeS001G024082P00AtanSeries.hi = N3.frac (902837637589170885355052238996271882987221270968090309764803365860147124836545685717414602613221582410530252624724586922678794947914604090707518147302230117399) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G024082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P00AtanSeries_exact : atser q11EdgeS001G024082P00AtanRatio = q11EdgeS001G024082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G024082P00AtanRatio q11EdgeS001G024082P00AtanDown q11EdgeS001G024082P00AtanUp q11EdgeS001G024082P00AtanH0 q11EdgeS001G024082P00AtanP6 q11EdgeS001G024082P00AtanSeries
    q11EdgeS001G024082P00AtanDown_exact q11EdgeS001G024082P00AtanUp_exact q11EdgeS001G024082P00AtanH0_exact q11EdgeS001G024082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082P00AtanDown = N3.frac (57837264759) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G024082P00AtanUp = N3.frac (7229658095) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G024082P00AtanH0 = N3.frac (993250755700723677273320474302791802712947948311028927794102868413714799321839589416767872640931251798135656984203759342637) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e5e00411a8fef923
  have hBridge7 : q11EdgeS001G024082P00AtanP6 = N3.frac (1401176849825045894077598373235932449666813396115096873016193873898132924568322643059865217544473209232228187557114758674268704481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d678c128de14200c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (57837264759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57837264759 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G024082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (57837264759 : Int) * (993250755700723677273320474302791802712947948311028927794102868413714799321839589416767872640931251798135656984203759342637 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (57446906929539583890357107479306025426363664963850826976535421439325361195093789984025457843978733350566066815593800309903215966229483 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G024082P00AtanDown * q11EdgeS001G024082P00AtanH0) = N3.frac (57446906929539583890357107479306025426363664963850826976535421439325361195093789984025457843978733350566066815593800309903215966229483) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (57837264759 : Int) * (1401176849825045894077598373235932449666813396115096873016193873898132924568322643059865217544473209232228187557114758674268704481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (81040236437512762205091927203714324663618927726956799881570607979120173354033052491188078473974828859546784799243555731590070901775526685079 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G024082P00AtanDown * q11EdgeS001G024082P00AtanP6) = N3.frac (81040236437512762205091927203714324663618927726956799881570607979120173354033052491188078473974828859546784799243555731590070901775526685079) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (81040236437512762205091927203714324663618927726956799881570607979120173354033052491188078473974828859546784799243555731590070901775526685079 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (81040236437512762205091927203714324663618927726956799881570607979120173354033052491188078473974828859546784799243555731590070901775526685079 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G024082P00AtanDown * q11EdgeS001G024082P00AtanP6) / (13 : Rat)) = N3.frac (81040236437512762205091927203714324663618927726956799881570607979120173354033052491188078473974828859546784799243555731590070901775526685079) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((57446906929539583890357107479306025426363664963850826976535421439325361195093789984025457843978733350566066815593800309903215966229483 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (81040236437512762205091927203714324663618927726956799881570607979120173354033052491188078473974828859546784799243555731590070901775526685079 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (902837637573546471459738640993380090931322526747788585074190835493361135444252556242088193079069032149877050348451431281391859382784973648078085912188700275689 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G024082P00AtanDown * q11EdgeS001G024082P00AtanH0) - ((q11EdgeS001G024082P00AtanDown * q11EdgeS001G024082P00AtanP6) / (13 : Rat))) = N3.frac (902837637573546471459738640993380090931322526747788585074190835493361135444252556242088193079069032149877050348451431281391859382784973648078085912188700275689) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((57446906929539583890357107479306025426363664963850826976535421439325361195093789984025457843978733350566066815593800309903215966229483 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (81040236437512762205091927203714324663618927726956799881570607979120173354033052491188078473974828859546784799243555731590070901775526685079 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (902837637573546533860720697878206988852106473607818576060765185250097044253620700164621675684519450364697475309069653132416154800322886972432680279344247786519 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G024082P00AtanDown * q11EdgeS001G024082P00AtanH0) + ((q11EdgeS001G024082P00AtanDown * q11EdgeS001G024082P00AtanP6) / (13 : Rat))) = N3.frac (902837637573546533860720697878206988852106473607818576060765185250097044253620700164621675684519450364697475309069653132416154800322886972432680279344247786519) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((7229658095 : Int) * 1099511627776 - (57837264759 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G024082P00AtanUp - q11EdgeS001G024082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((902837637573546533860720697878206988852106473607818576060765185250097044253620700164621675684519450364697475309069653132416154800322886972432680279344247786519 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (902837637589170885355052238996271882987221270968090309764803365860147124836545685717414602613221582410530252624724586922678794947914604090707518147302230117399 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G024082P00AtanDown * q11EdgeS001G024082P00AtanH0) + ((q11EdgeS001G024082P00AtanDown * q11EdgeS001G024082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G024082P00AtanUp - q11EdgeS001G024082P00AtanDown)) = N3.frac (902837637589170885355052238996271882987221270968090309764803365860147124836545685717414602613221582410530252624724586922678794947914604090707518147302230117399) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G024082P00AtanSeries.lo = N3.frac (902837637573546471459738640993380090931322526747788585074190835493361135444252556242088193079069032149877050348451431281391859382784973648078085912188700275689) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff5ae49f48bfe79f
  have hBridge52 : q11EdgeS001G024082P00AtanSeries.hi = N3.frac (902837637589170885355052238996271882987221270968090309764803365860147124836545685717414602613221582410530252624724586922678794947914604090707518147302230117399) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a95d7123e9cd364b
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (902837637573546471459738640993380090931322526747788585074190835493361135444252556242088193079069032149877050348451431281391859382784973648078085912188700275689 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (902837637573546471459738640993380090931322526747788585074190835493361135444252556242088193079069032149877050348451431281391859382784973648078085912188700275689 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G024082P00AtanDown * q11EdgeS001G024082P00AtanH0) - ((q11EdgeS001G024082P00AtanDown * q11EdgeS001G024082P00AtanP6) / (13 : Rat))) = q11EdgeS001G024082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (902837637589170885355052238996271882987221270968090309764803365860147124836545685717414602613221582410530252624724586922678794947914604090707518147302230117399 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (902837637589170885355052238996271882987221270968090309764803365860147124836545685717414602613221582410530252624724586922678794947914604090707518147302230117399 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G024082P00AtanDown * q11EdgeS001G024082P00AtanH0) + ((q11EdgeS001G024082P00AtanDown * q11EdgeS001G024082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G024082P00AtanUp - q11EdgeS001G024082P00AtanDown)) = q11EdgeS001G024082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b13dac45bddbb288 : q11EdgeS001G024082P00AtanShifted.lo = N3.frac (902837637573546471459738640993380090931322526747788585074190835493361135444252556242088193079069032149877050348451431281391859382784973648078085912188700275689) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G024082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c742b57a4094d70b : q11EdgeS001G024082P00AtanShifted.hi = N3.frac (902837637589170885355052238996271882987221270968090309764803365860147124836545685717414602613221582410530252624724586922678794947914604090707518147302230117399) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G024082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P00AtanShifted_exact : atanS q11EdgeS001G024082P00AtanReduced = q11EdgeS001G024082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G024082P00AtanReduced q11EdgeS001G024082P00AtanRatio q11EdgeS001G024082P00AtanIndex q11EdgeS001G024082P00AtanSeries q11EdgeS001G024082P00AtanShifted
    q11EdgeS001G024082P00AtanIndex_exact q11EdgeS001G024082P00AtanRatio_exact q11EdgeS001G024082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082P00AtanSeries.lo = N3.frac (902837637573546471459738640993380090931322526747788585074190835493361135444252556242088193079069032149877050348451431281391859382784973648078085912188700275689) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff5ae49f48bfe79f
  have hBridge5 : q11EdgeS001G024082P00AtanSeries.hi = N3.frac (902837637589170885355052238996271882987221270968090309764803365860147124836545685717414602613221582410530252624724586922678794947914604090707518147302230117399) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a95d7123e9cd364b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (902837637573546471459738640993380090931322526747788585074190835493361135444252556242088193079069032149877050348451431281391859382784973648078085912188700275689 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (902837637573546471459738640993380090931322526747788585074190835493361135444252556242088193079069032149877050348451431281391859382784973648078085912188700275689 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G024082P00AtanSeries.lo) = N3.frac (902837637573546471459738640993380090931322526747788585074190835493361135444252556242088193079069032149877050348451431281391859382784973648078085912188700275689) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (902837637589170885355052238996271882987221270968090309764803365860147124836545685717414602613221582410530252624724586922678794947914604090707518147302230117399 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (902837637589170885355052238996271882987221270968090309764803365860147124836545685717414602613221582410530252624724586922678794947914604090707518147302230117399 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G024082P00AtanSeries.hi) = N3.frac (902837637589170885355052238996271882987221270968090309764803365860147124836545685717414602613221582410530252624724586922678794947914604090707518147302230117399) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G024082P00AtanShifted.lo = N3.frac (902837637573546471459738640993380090931322526747788585074190835493361135444252556242088193079069032149877050348451431281391859382784973648078085912188700275689) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b13dac45bddbb288
  have hBridge17 : q11EdgeS001G024082P00AtanShifted.hi = N3.frac (902837637589170885355052238996271882987221270968090309764803365860147124836545685717414602613221582410530252624724586922678794947914604090707518147302230117399) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c742b57a4094d70b
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (902837637573546471459738640993380090931322526747788585074190835493361135444252556242088193079069032149877050348451431281391859382784973648078085912188700275689 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (902837637573546471459738640993380090931322526747788585074190835493361135444252556242088193079069032149877050348451431281391859382784973648078085912188700275689 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G024082P00AtanSeries.lo) = q11EdgeS001G024082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (902837637589170885355052238996271882987221270968090309764803365860147124836545685717414602613221582410530252624724586922678794947914604090707518147302230117399 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (902837637589170885355052238996271882987221270968090309764803365860147124836545685717414602613221582410530252624724586922678794947914604090707518147302230117399 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G024082P00AtanSeries.hi) = q11EdgeS001G024082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G024082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_274ba8e102979d90 : q11EdgeS001G024082P00AtanPositive.lo = N3.frac (497476915962048429532025412174562737309874170058148755891067000742995660415511377184974849443720873839124391601038459737436285959387480375331507332561834898303132442751031173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G024082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6bae1e89fe57479c : q11EdgeS001G024082P00AtanPositive.hi = N3.frac (497476915962346441578480974360332315215807736685056250575700185930522918302919468796996973135592816771498139040996070931292341327075002017612446837375219609519388251180607611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G024082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P00AtanPositive_exact : atanP q11EdgeS001G024082P00AtanMagnitude = q11EdgeS001G024082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G024082P00AtanMagnitude q11EdgeS001G024082P00AtanReduced q11EdgeS001G024082P00AtanShifted q11EdgeS001G024082P00AtanPositive
    q11EdgeS001G024082P00AtanReduced_exact q11EdgeS001G024082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082P00AtanMagnitude = N3.frac (2694273703833741059679) (141726033275000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (141726033275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141726033274999999999 rfl
  have hInt7 : (1 : Int) * 141726033275000000000 < (2694273703833741059679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2552547670558741059678 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G024082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G024082P00AtanShifted.lo = N3.frac (902837637573546471459738640993380090931322526747788585074190835493361135444252556242088193079069032149877050348451431281391859382784973648078085912188700275689) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b13dac45bddbb288
  have hBridge24 : q11EdgeS001G024082P00AtanShifted.hi = N3.frac (902837637589170885355052238996271882987221270968090309764803365860147124836545685717414602613221582410530252624724586922678794947914604090707518147302230117399) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c742b57a4094d70b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (902837637589170885355052238996271882987221270968090309764803365860147124836545685717414602613221582410530252624724586922678794947914604090707518147302230117399 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (497476915962048429532025412174562737309874170058148755891067000742995660415511377184974849443720873839124391601038459737436285959387480375331507332561834898303132442751031173 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G024082P00AtanShifted.hi) = N3.frac (497476915962048429532025412174562737309874170058148755891067000742995660415511377184974849443720873839124391601038459737436285959387480375331507332561834898303132442751031173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (902837637573546471459738640993380090931322526747788585074190835493361135444252556242088193079069032149877050348451431281391859382784973648078085912188700275689 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (497476915962346441578480974360332315215807736685056250575700185930522918302919468796996973135592816771498139040996070931292341327075002017612446837375219609519388251180607611 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G024082P00AtanShifted.lo) = N3.frac (497476915962346441578480974360332315215807736685056250575700185930522918302919468796996973135592816771498139040996070931292341327075002017612446837375219609519388251180607611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G024082P00AtanPositive.lo = N3.frac (497476915962048429532025412174562737309874170058148755891067000742995660415511377184974849443720873839124391601038459737436285959387480375331507332561834898303132442751031173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_274ba8e102979d90
  have hBridge46 : q11EdgeS001G024082P00AtanPositive.hi = N3.frac (497476915962346441578480974360332315215807736685056250575700185930522918302919468796996973135592816771498139040996070931292341327075002017612446837375219609519388251180607611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6bae1e89fe57479c
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (497476915962048429532025412174562737309874170058148755891067000742995660415511377184974849443720873839124391601038459737436285959387480375331507332561834898303132442751031173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (497476915962048429532025412174562737309874170058148755891067000742995660415511377184974849443720873839124391601038459737436285959387480375331507332561834898303132442751031173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G024082P00AtanShifted.hi) = q11EdgeS001G024082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (497476915962346441578480974360332315215807736685056250575700185930522918302919468796996973135592816771498139040996070931292341327075002017612446837375219609519388251180607611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (497476915962346441578480974360332315215807736685056250575700185930522918302919468796996973135592816771498139040996070931292341327075002017612446837375219609519388251180607611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G024082P00AtanShifted.lo) = q11EdgeS001G024082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G024082P00AtanValue_exact : atanI q11EdgeS001G024082P00AtanArgument = q11EdgeS001G024082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G024082P00AtanArgument q11EdgeS001G024082P00AtanMagnitude q11EdgeS001G024082P00AtanPositive q11EdgeS001G024082P00AtanValue
    q11EdgeS001G024082P00AtanMagnitude_exact q11EdgeS001G024082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082P00AtanArgument = N3.frac (2694273703833741059679) (141726033275000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (141726033275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141726033274999999999 rfl
  have hInt7 : (0 : Int) * 141726033275000000000 ≤ (2694273703833741059679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2694273703833741059679 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G024082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G024082P00AtanPositive.lo = N3.frac (497476915962048429532025412174562737309874170058148755891067000742995660415511377184974849443720873839124391601038459737436285959387480375331507332561834898303132442751031173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_274ba8e102979d90
  have hBridge10 : q11EdgeS001G024082P00AtanPositive.hi = N3.frac (497476915962346441578480974360332315215807736685056250575700185930522918302919468796996973135592816771498139040996070931292341327075002017612446837375219609519388251180607611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6bae1e89fe57479c
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1669324819084 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (497476915962048429532025412174562737309874170058148755891067000742995660415511377184974849443720873839124391601038459737436285959387480375331507332561834898303132442751031173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 235295711063020793665276333051048153781023712450047844726826353733589605759656492900247913391789534773930259316448953294856430211079007161408353777437014008901416527748661248 rfl
  have hInt13 : (497476915962048429532025412174562737309874170058148755891067000742995660415511377184974849443720873839124391601038459737436285959387480375331507332561834898303132442751031173 : Int) * 1099511627776 < ((1669324819084 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 92370688787383007523043955601394521355862156358862940700451112212833387260451430043567422850033471356873497764719809813166217169164120683229831834259523591098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G024082P00AtanPositive.lo) = N3.frac (1669324819084) 1099511627776 := root129_rdn_cert (1669324819084 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1669324819086 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (497476915962346441578480974360332315215807736685056250575700185930522918302919468796996973135592816771498139040996070931292341327075002017612446837375219609519388251180607611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 235297021507829102601657151012066729512547005316238278305296019940972354667725641330967211268004263960032410432470317747322896658380459752718179107237585087319828135344603135 rfl
  have hInt17 : (497476915962346441578480974360332315215807736685056250575700185930522918302919468796996973135592816771498139040996070931292341327075002017612446837375219609519388251180607611 : Int) * 1099511627776 ≤ (1669324819086 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 92369378342574698586663137640375945624338863492672507121981446005450638352382281612848124973818742170771346648698445360699750721862668091920006504458952512680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G024082P00AtanPositive.hi) = N3.frac (1669324819086) 1099511627776 := root129_rup_cert (1669324819086 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G024082P00AtanValue.lo = N3.frac (417331204771) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G024082P00AtanValue.hi = N3.frac (834662409543) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1669324819084 : Int) * 274877906944 = (417331204771 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G024082P00AtanPositive.lo) = q11EdgeS001G024082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1669324819086 : Int) * 549755813888 = (834662409543 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G024082P00AtanPositive.hi) = q11EdgeS001G024082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G024082P00 : EV := ⟨⟨((-181112356377 : Rat) / 549755813888), ((-362224712751 : Rat) / 1099511627776)⟩, ⟨((421617828725 : Rat) / 549755813888), ((843235657451 : Rat) / 1099511627776)⟩, ⟨((417331204771 : Rat) / 274877906944), ((834662409543 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G024082P00AtU_exact : edge q11EdgeS001G024082P00U q11EdgeS001G024082Y = q11EdgeS001G024082P00 := by
  refine q11Edge082_exact q11EdgeS001G024082P00U q11EdgeS001G024082Y q11EdgeS001G024082P00LogArgument q11EdgeS001G024082P00AtanArgument q11EdgeS001G024082P00LogValue q11EdgeS001G024082P00AtanValue q11EdgeS001G024082P00
    q11EdgeS001G024082P00LogArgument_exact q11EdgeS001G024082P00AtanArgument_exact q11EdgeS001G024082P00LogValue_exact q11EdgeS001G024082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082P00U = N3.frac (2694273703833741059679) (1253064208311491605000) := rfl
  have hBridge5 : q11EdgeS001G024082Y = N3.frac (28345206655000000) (250612841662298321) := rfl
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
  have hInt17 : 0 < (1253064208311491605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1253064208311491604999 rfl
  have hInt18 : (0 : Int) * 1253064208311491605000 ≤ (2694273703833741059679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2694273703833741059679 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G024082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250612841662298321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250612841662298320 rfl
  have hInt22 : (0 : Int) * 250612841662298321 ≤ (28345206655000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28345206655000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G024082P00LogValue.lo = N3.frac (421617828725) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G024082P00LogValue.hi = N3.frac (843235657451) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (421617828725 : Int) * (549755813888 : Int) = (421617828725 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P00LogValue.lo) = N3.frac (421617828725) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (843235657451 : Int) * (1099511627776 : Int) = (843235657451 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P00LogValue.hi) = N3.frac (843235657451) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G024082P00AtanValue.lo = N3.frac (417331204771) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G024082P00AtanValue.hi = N3.frac (834662409543) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((421617828725 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-128137985163 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P00LogValue.lo) - (1 : Rat)) = N3.frac (-128137985163) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (688879333694206441530054410240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2694273703833741059679 : Int) * (-128137985163 : Int) * (688879333694206441530054410240000 : Int) = (-345238803886908968123931599542677 : Int) * 1253064208311491605000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G024082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P00LogValue.lo) - (1 : Rat))) = N3.frac (-345238803886908968123931599542677) (688879333694206441530054410240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (37116343410248191892783104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (28345206655000000 : Int) * (417331204771 : Int) * (37116343410248191892783104 : Int) = (6373566402378295771015625 : Int) * 250612841662298321 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G024082Y * q11EdgeS001G024082P00AtanValue.lo) = N3.frac (6373566402378295771015625) (37116343410248191892783104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (688879333694206441530054410240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (37116343410248191892783104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (688879333694206441530054410240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-345238803886908968123931599542677 : Int) * 37116343410248191892783104 + (6373566402378295771015625 : Int) * 688879333694206441530054410240000) * (688879333694206441530054410240000 : Int) = (-226945411458767798613881599542677 : Int) * 688879333694206441530054410240000 * 37116343410248191892783104 := rfl
  have hBridge57 : ((q11EdgeS001G024082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082P00AtanValue.lo)) = N3.frac (-226945411458767798613881599542677) (688879333694206441530054410240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((843235657451 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-256275970325 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P00LogValue.hi) - (1 : Rat)) = N3.frac (-256275970325) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1900356782604707424910494924800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2694273703833741059679 : Int) * (-256275970325 : Int) * (1900356782604707424910494924800 : Int) = (-952382907270515396612454424863 : Int) * 1253064208311491605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G024082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P00LogValue.hi) - (1 : Rat))) = N3.frac (-952382907270515396612454424863) (1900356782604707424910494924800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2152747917794395129781420032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (28345206655000000 : Int) * (834662409543 : Int) * (2152747917794395129781420032 : Int) = (369666851338384048572890625 : Int) * 250612841662298321 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G024082Y * q11EdgeS001G024082P00AtanValue.hi) = N3.frac (369666851338384048572890625) (2152747917794395129781420032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1900356782604707424910494924800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2152747917794395129781420032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (55110346695536515322404352819200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-952382907270515396612454424863 : Int) * 2152747917794395129781420032 + (369666851338384048572890625 : Int) * 1900356782604707424910494924800) * (55110346695536515322404352819200 : Int) = (-18155632916582314858295178321027 : Int) * 1900356782604707424910494924800 * 2152747917794395129781420032 := rfl
  have hBridge77 : ((q11EdgeS001G024082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082P00AtanValue.hi)) = N3.frac (-18155632916582314858295178321027) (55110346695536515322404352819200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (688879333694206441530054410240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-362224712754 : Int) * 688879333694206441530054410240000 ≤ (-226945411458767798613881599542677 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 226976996039340984271510750363648 rfl
  have hInt80 : (-226945411458767798613881599542677 : Int) * 1099511627776 < ((-362224712754 : Int)+1) * 688879333694206441530054410240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 461902337654865457258543659876351 rfl
  have hBridge81 : (rdn ((q11EdgeS001G024082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082P00AtanValue.lo))) = N3.frac (-362224712754) 1099511627776 := root129_rdn_cert (-362224712754 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (55110346695536515322404352819200 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-362224712751 : Int)-1) * 55110346695536515322404352819200 < (-18155632916582314858295178321027 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38899230646681077884597932392447 rfl
  have hInt84 : (-18155632916582314858295178321027 : Int) * 1099511627776 ≤ (-362224712751 : Int) * 55110346695536515322404352819200 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16211116048855437437806420426752 rfl
  have hBridge85 : (rup ((q11EdgeS001G024082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082P00AtanValue.hi))) = N3.frac (-362224712751) 1099511627776 := root129_rup_cert (-362224712751 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G024082P00.g.lo = N3.frac (-181112356377) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-362224712754 : Int) * 549755813888 = (-181112356377 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G024082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082P00AtanValue.lo))) = q11EdgeS001G024082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G024082P00.g.hi = N3.frac (-362224712751) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-362224712751 : Int) * 1099511627776 = (-362224712751 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G024082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082P00AtanValue.hi))) = q11EdgeS001G024082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G024082P00.l.lo = N3.frac (421617828725) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (421617828725 : Int) * 549755813888 = (421617828725 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P00LogValue.lo) = q11EdgeS001G024082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G024082P00.l.hi = N3.frac (843235657451) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (843235657451 : Int) * 1099511627776 = (843235657451 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P00LogValue.hi) = q11EdgeS001G024082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G024082P00.a.lo = N3.frac (417331204771) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (417331204771 : Int) * 274877906944 = (417331204771 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G024082P00AtanValue.lo = q11EdgeS001G024082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G024082P00.a.hi = N3.frac (834662409543) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (834662409543 : Int) * 549755813888 = (834662409543 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G024082P00AtanValue.hi = q11EdgeS001G024082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G024082P00_exact : edge (q11EdgeS001G024082X - pinnedEdge 0) q11EdgeS001G024082Y = q11EdgeS001G024082P00 := by
  rw [q11EdgeS001G024082P00U_exact]
  exact q11EdgeS001G024082P00AtU_exact

end Li2Lean.P0.Q11Data
end
