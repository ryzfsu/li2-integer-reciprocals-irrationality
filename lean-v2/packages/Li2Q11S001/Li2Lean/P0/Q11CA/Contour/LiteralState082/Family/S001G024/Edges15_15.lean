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
def q11EdgeS001G024082E2U : Rat := ((501411339288630750929 : Rat) / 1253064208311491605000)
def q11EdgeS001G024082E2LogArgument : Rat := ((271499599675084790908703478243838434363041 : Rat) / 1570169910151305226732974699985476025000000)
def q11EdgeS001G024082E2AtanArgument : Rat := ((501411339288630750929 : Rat) / 141726033275000000000)
theorem q11EdgeS001G024082E2U_exact : q11EdgeS001G024082X - 2 = q11EdgeS001G024082E2U := by
  have hBridge1 : q11EdgeS001G024082X = N3.frac (3007539755911613960929) (1253064208311491605000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007539755911613960929 : Int) * 1 - (2 : Int) * 1253064208311491605000) * (1253064208311491605000 : Int) = (501411339288630750929 : Int) * 1253064208311491605000 * 1 := rfl
  have hBridge7 : (q11EdgeS001G024082X - (2 : Rat)) = N3.frac (501411339288630750929) (1253064208311491605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G024082E2U = N3.frac (501411339288630750929) (1253064208311491605000) := rfl
  have hInt9 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (501411339288630750929 : Int) * 1253064208311491605000 = (501411339288630750929 : Int) * 1253064208311491605000 := rfl
  have hBridge12 : (q11EdgeS001G024082X - (2 : Rat)) = q11EdgeS001G024082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G024082E2LogArgument_exact : q11EdgeS001G024082E2U ^ 2 + q11EdgeS001G024082Y ^ 2 = q11EdgeS001G024082E2LogArgument := by
  have hBridge1 : q11EdgeS001G024082E2U = N3.frac (501411339288630750929) (1253064208311491605000) := rfl
  have hInt2 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (501411339288630750929 : Int) * (501411339288630750929 : Int) * (1570169910151305226732974699985476025000000 : Int) = (251413331167218383683078478243838434363041 : Int) * 1253064208311491605000 * 1253064208311491605000 := rfl
  have hBridge6 : (q11EdgeS001G024082E2U * q11EdgeS001G024082E2U) = N3.frac (251413331167218383683078478243838434363041) (1570169910151305226732974699985476025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082E2U ^ 2) = (q11EdgeS001G024082E2U * q11EdgeS001G024082E2U) := pow_two q11EdgeS001G024082E2U
  have hBridge8 : (q11EdgeS001G024082E2U ^ 2) = N3.frac (251413331167218383683078478243838434363041) (1570169910151305226732974699985476025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((251413331167218383683078478243838434363041 : Int) * 62806796406052209069318987999419041 + (803450740314656289025000000000000 : Int) * 1570169910151305226732974699985476025000000) * (1570169910151305226732974699985476025000000 : Int) = (271499599675084790908703478243838434363041 : Int) * 1570169910151305226732974699985476025000000 * 62806796406052209069318987999419041 := rfl
  have hBridge21 : ((q11EdgeS001G024082E2U ^ 2) + (q11EdgeS001G024082Y ^ 2)) = N3.frac (271499599675084790908703478243838434363041) (1570169910151305226732974699985476025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G024082E2LogArgument = N3.frac (271499599675084790908703478243838434363041) (1570169910151305226732974699985476025000000) := rfl
  have hInt23 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (271499599675084790908703478243838434363041 : Int) * 1570169910151305226732974699985476025000000 = (271499599675084790908703478243838434363041 : Int) * 1570169910151305226732974699985476025000000 := rfl
  have hBridge26 : ((q11EdgeS001G024082E2U ^ 2) + (q11EdgeS001G024082Y ^ 2)) = q11EdgeS001G024082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G024082E2AtanArgument_exact : q11EdgeS001G024082E2U / q11EdgeS001G024082Y = q11EdgeS001G024082E2AtanArgument := by
  have hBridge1 : q11EdgeS001G024082E2U = N3.frac (501411339288630750929) (1253064208311491605000) := rfl
  have hBridge2 : q11EdgeS001G024082Y = N3.frac (28345206655000000) (250612841662298321) := rfl
  have hInt3 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (28345206655000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (501411339288630750929 : Int) * 250612841662298321 * (141726033275000000000 : Int) = (501411339288630750929 : Int) * 1253064208311491605000 * (28345206655000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G024082E2U / q11EdgeS001G024082Y) = N3.frac (501411339288630750929) (141726033275000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G024082E2AtanArgument = N3.frac (501411339288630750929) (141726033275000000000) := rfl
  have hInt10 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (501411339288630750929 : Int) * 141726033275000000000 = (501411339288630750929 : Int) * 141726033275000000000 := rfl
  have hBridge13 : (q11EdgeS001G024082E2U / q11EdgeS001G024082Y) = q11EdgeS001G024082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G024082E2LogK : Int := -2
def q11EdgeS001G024082E2LogDown : Rat := ((380235240593 : Rat) / 549755813888)
def q11EdgeS001G024082E2LogUp : Rat := ((760470481187 : Rat) / 1099511627776)
def q11EdgeS001G024082E2LogY : Rat := ((-169520573295 : Rat) / 929991054481)
theorem q11EdgeS001G024082E2LogK_exact : logRed q11EdgeS001G024082E2LogArgument = q11EdgeS001G024082E2LogK := by
  have hBridge1 : q11EdgeS001G024082E2LogArgument = N3.frac (271499599675084790908703478243838434363041) (1570169910151305226732974699985476025000000) := rfl
  have hInt2 : (1570169910151305226732974699985476025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (762868367968969264380664840483672070374561 : Int) * 271499599675084790908703478243838434363041 + (-131908308246973103641120971039329302359613 : Int) * 1570169910151305226732974699985476025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G024082E2LogArgument.num = (271499599675084790908703478243838434363041 : Int) ∧ q11EdgeS001G024082E2LogArgument.den = (1570169910151305226732974699985476025000000 : Nat) := N3.canonical hInt2 (762868367968969264380664840483672070374561) (-131908308246973103641120971039329302359613) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 271499599675084790908703478243838434363041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (271499599675084790908703478243838434363041 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 271499599675084790908703478243838434363041 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1570169910151305226732974699985476025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1570169910151305226732974699985476025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1570169910151305226732974699985476025000000 = 140 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (196271238768913153341621837498184503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (271499599675084790908703478243838434363041 : Int) * 8 * (196271238768913153341621837498184503125000 : Int) = (271499599675084790908703478243838434363041 : Int) * 1570169910151305226732974699985476025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G024082E2LogArgument / pow2z (-3 : Int)) = N3.frac (271499599675084790908703478243838434363041) (196271238768913153341621837498184503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (196271238768913153341621837498184503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196271238768913153341621837498184503124999 rfl
  have hInt42 : (4 : Int) * 196271238768913153341621837498184503125000 < (271499599675084790908703478243838434363041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29413843949601759359623084738777290589122 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G024082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (137 : Int) - 140 = -3 := rfl
  have he : (Nat.log2 q11EdgeS001G024082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G024082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 271499599675084790908703478243838434363041 : Int) - (Nat.log2 1570169910151305226732974699985476025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS001G024082E2LogArgument (-3) he hBridge43
theorem q11EdgeS001G024082E2LogDown_exact : rdn (q11EdgeS001G024082E2LogArgument / pow2z q11EdgeS001G024082E2LogK) = q11EdgeS001G024082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS001G024082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G024082E2LogK]
  have hBridge9 : pow2z q11EdgeS001G024082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G024082E2LogArgument = N3.frac (271499599675084790908703478243838434363041) (1570169910151305226732974699985476025000000) := rfl
  have hInt11 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (392542477537826306683243674996369006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (271499599675084790908703478243838434363041 : Int) * 4 * (392542477537826306683243674996369006250000 : Int) = (271499599675084790908703478243838434363041 : Int) * 1570169910151305226732974699985476025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS001G024082E2LogArgument / pow2z q11EdgeS001G024082E2LogK) = N3.frac (271499599675084790908703478243838434363041) (392542477537826306683243674996369006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (392542477537826306683243674996369006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (760470481186 : Int) * 392542477537826306683243674996369006250000 ≤ (271499599675084790908703478243838434363041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 149471202953642361816063823104402230926816 rfl
  have hInt19 : (271499599675084790908703478243838434363041 : Int) * 1099511627776 < ((760470481186 : Int)+1) * 392542477537826306683243674996369006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 243071274584183944867179851891966775323183 rfl
  have hBridge20 : (rdn (q11EdgeS001G024082E2LogArgument / pow2z q11EdgeS001G024082E2LogK)) = N3.frac (760470481186) 1099511627776 := root129_rdn_cert (760470481186 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS001G024082E2LogDown = N3.frac (380235240593) (549755813888) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (760470481186 : Int) * 549755813888 = (380235240593 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS001G024082E2LogArgument / pow2z q11EdgeS001G024082E2LogK)) = q11EdgeS001G024082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS001G024082E2LogUp_exact : rup (q11EdgeS001G024082E2LogArgument / pow2z q11EdgeS001G024082E2LogK) = q11EdgeS001G024082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS001G024082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G024082E2LogK]
  have hBridge16 : pow2z q11EdgeS001G024082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS001G024082E2LogArgument = N3.frac (271499599675084790908703478243838434363041) (1570169910151305226732974699985476025000000) := rfl
  have hInt18 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (392542477537826306683243674996369006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (271499599675084790908703478243838434363041 : Int) * 4 * (392542477537826306683243674996369006250000 : Int) = (271499599675084790908703478243838434363041 : Int) * 1570169910151305226732974699985476025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G024082E2LogArgument / pow2z q11EdgeS001G024082E2LogK) = N3.frac (271499599675084790908703478243838434363041) (392542477537826306683243674996369006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (392542477537826306683243674996369006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((760470481187 : Int)-1) * 392542477537826306683243674996369006250000 < (271499599675084790908703478243838434363041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 149471202953642361816063823104402230926815 rfl
  have hInt26 : (271499599675084790908703478243838434363041 : Int) * 1099511627776 ≤ (760470481187 : Int) * 392542477537826306683243674996369006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 243071274584183944867179851891966775323184 rfl
  have hBridge27 : (rup (q11EdgeS001G024082E2LogArgument / pow2z q11EdgeS001G024082E2LogK)) = N3.frac (760470481187) 1099511627776 := root129_rup_cert (760470481187 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS001G024082E2LogUp = N3.frac (760470481187) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (760470481187 : Int) * 1099511627776 = (760470481187 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS001G024082E2LogArgument / pow2z q11EdgeS001G024082E2LogK)) = q11EdgeS001G024082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS001G024082E2LogY_exact : logCoordinate q11EdgeS001G024082E2LogDown = q11EdgeS001G024082E2LogY := by
  have hBridge1 : q11EdgeS001G024082E2LogDown = N3.frac (380235240593) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((380235240593 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-169520573295 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G024082E2LogDown - (1 : Rat)) = N3.frac (-169520573295) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((380235240593 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (929991054481 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G024082E2LogDown + (1 : Rat)) = N3.frac (929991054481) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (929991054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (929991054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-169520573295 : Int) * 549755813888 * (929991054481 : Int) = (-169520573295 : Int) * 549755813888 * (929991054481 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G024082E2LogDown - (1 : Rat)) / (q11EdgeS001G024082E2LogDown + (1 : Rat))) = N3.frac (-169520573295) (929991054481) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G024082E2LogDown = ((q11EdgeS001G024082E2LogDown - (1 : Rat)) / (q11EdgeS001G024082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G024082E2LogDown = N3.frac (-169520573295) (929991054481) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G024082E2LogY = N3.frac (-169520573295) (929991054481) := rfl
  have hInt23 : (929991054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (929991054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-169520573295 : Int) * 929991054481 = (-169520573295 : Int) * 929991054481 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G024082E2LogDown = q11EdgeS001G024082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G024082E2LogH0 : Rat := ((37684190931974049090160906487071199702905173674329204972403154396037618022357394285779394548946228109788010837755225370652 : Rat) / 37263053190593304479374983444542451731943364971514869895876422620829665135269843335134977222213886728816084303185592365677)
def q11EdgeS001G024082E2LogH1 : Rat := ((43964343608067994488170093616057137035036780219482313556717870927753026444294723621349376924752237 : Rat) / 129253451458387801715039352613450243274790943329514796223091176567325784870641240712216974522938471)
def q11EdgeS001G024082E2LogH2 : Rat := ((51029039607412421917973760375039747616129990955055509456586507179304175712 : Rat) / 249076845165512718532894868052716406165926199039537548545335074375532809185)
def q11EdgeS001G024082E2LogH3 : Rat := ((8446679065305349121963531816519265712375563050231 : Rat) / 57597788621600918577217248409825700108279258360717)
def q11EdgeS001G024082E2LogH4 : Rat := ((9772351998493894616386196 : Rat) / 85623452780053548707756739)
def q11EdgeS001G024082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G024082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G024082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G024082E2LogP1 : Rat := ((28737224770265467157025 : Rat) / 864883361414682310179361)
def q11EdgeS001G024082E2LogP2 : Rat := ((825828087496759131621031091829958936006850625 : Rat) / 748023228851959981522301927400333767639990368321)
def q11EdgeS001G024082E2LogP3 : Rat := ((23732007371992824046522742540648683467546143573904213791342594390625 : Rat) / 646952844585747320864661994942120535495912205297500126091779413962422881)
def q11EdgeS001G024082E2LogP4 : Rat := ((681992030098554855979524265915793527210728559729415091759512839693187320871916931062890625 : Rat) / 559538750902111695736101093564719667856237849911319464169225872585825908530914461957649240359041)
def q11EdgeS001G024082E2LogP5 : Rat := ((19598558260471822633802538935469301112850483592118100961353635987639629256162724240055527128402009735697275390625 : Rat) / 483935755721990967264610174604447425090173571058634673972421072997787858899608355001752950937842684789819276664747952801)
def q11EdgeS001G024082E2LogP6 : Rat := ((563208173904321746822353245374973439191221387690486954285068522793813436835101534600861654234507799109375539232812103135237715087890625 : Rat) / 418547983117590126540647157353166284893808386247737714255549152849181329571855745949997132006309105215973156562802603552851796078155507872340161)
theorem q11EdgeS001G024082E2LogH6_exact : hsum (q11EdgeS001G024082E2LogY ^ 2) 6 0 = q11EdgeS001G024082E2LogH6 := by
  have hBridge1 : q11EdgeS001G024082E2LogY = N3.frac (-169520573295) (929991054481) := rfl
  have hInt2 : (929991054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (929991054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (864883361414682310179361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-169520573295 : Int) * (-169520573295 : Int) * (864883361414682310179361 : Int) = (28737224770265467157025 : Int) * 929991054481 * 929991054481 := rfl
  have hBridge6 : (q11EdgeS001G024082E2LogY * q11EdgeS001G024082E2LogY) = N3.frac (28737224770265467157025) (864883361414682310179361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082E2LogY ^ 2) = (q11EdgeS001G024082E2LogY * q11EdgeS001G024082E2LogY) := pow_two q11EdgeS001G024082E2LogY
  have hBridge8 : (q11EdgeS001G024082E2LogY ^ 2) = N3.frac (28737224770265467157025) (864883361414682310179361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G024082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G024082E2LogH5_exact : hsum (q11EdgeS001G024082E2LogY ^ 2) 5 1 = q11EdgeS001G024082E2LogH5 := by
  have hBridge1 : q11EdgeS001G024082E2LogY = N3.frac (-169520573295) (929991054481) := rfl
  have hInt2 : (929991054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (929991054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (864883361414682310179361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-169520573295 : Int) * (-169520573295 : Int) * (864883361414682310179361 : Int) = (28737224770265467157025 : Int) * 929991054481 * 929991054481 := rfl
  have hBridge6 : (q11EdgeS001G024082E2LogY * q11EdgeS001G024082E2LogY) = N3.frac (28737224770265467157025) (864883361414682310179361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082E2LogY ^ 2) = (q11EdgeS001G024082E2LogY * q11EdgeS001G024082E2LogY) := pow_two q11EdgeS001G024082E2LogY
  have hBridge8 : (q11EdgeS001G024082E2LogY ^ 2) = N3.frac (28737224770265467157025) (864883361414682310179361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (864883361414682310179361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28737224770265467157025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 864883361414682310179361 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G024082E2LogY ^ 2) * q11EdgeS001G024082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G024082E2LogY ^ 2) * q11EdgeS001G024082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G024082E2LogY ^ 2) * q11EdgeS001G024082E2LogH6)) = q11EdgeS001G024082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082E2LogY ^ 2) 5 0 q11EdgeS001G024082E2LogH6 q11EdgeS001G024082E2LogH5 q11EdgeS001G024082E2LogH6_exact hBridge32
theorem q11EdgeS001G024082E2LogH4_exact : hsum (q11EdgeS001G024082E2LogY ^ 2) 4 2 = q11EdgeS001G024082E2LogH4 := by
  have hBridge1 : q11EdgeS001G024082E2LogY = N3.frac (-169520573295) (929991054481) := rfl
  have hInt2 : (929991054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (929991054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (864883361414682310179361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-169520573295 : Int) * (-169520573295 : Int) * (864883361414682310179361 : Int) = (28737224770265467157025 : Int) * 929991054481 * 929991054481 := rfl
  have hBridge6 : (q11EdgeS001G024082E2LogY * q11EdgeS001G024082E2LogY) = N3.frac (28737224770265467157025) (864883361414682310179361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082E2LogY ^ 2) = (q11EdgeS001G024082E2LogY * q11EdgeS001G024082E2LogY) := pow_two q11EdgeS001G024082E2LogY
  have hBridge8 : (q11EdgeS001G024082E2LogY ^ 2) = N3.frac (28737224770265467157025) (864883361414682310179361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082E2LogH4 = N3.frac (9772351998493894616386196) (85623452780053548707756739) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (864883361414682310179361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9513716975561505411972971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28737224770265467157025 : Int) * (1 : Int) * (9513716975561505411972971 : Int) = (28737224770265467157025 : Int) * 864883361414682310179361 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G024082E2LogY ^ 2) * q11EdgeS001G024082E2LogH5) = N3.frac (28737224770265467157025) (9513716975561505411972971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9513716975561505411972971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (85623452780053548707756739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9513716975561505411972971 + (28737224770265467157025 : Int) * 9) * (85623452780053548707756739 : Int) = (9772351998493894616386196 : Int) * 9 * 9513716975561505411972971 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G024082E2LogY ^ 2) * q11EdgeS001G024082E2LogH5)) = N3.frac (9772351998493894616386196) (85623452780053548707756739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (85623452780053548707756739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (85623452780053548707756739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9772351998493894616386196 : Int) * 85623452780053548707756739 = (9772351998493894616386196 : Int) * 85623452780053548707756739 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G024082E2LogY ^ 2) * q11EdgeS001G024082E2LogH5)) = q11EdgeS001G024082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082E2LogY ^ 2) 4 1 q11EdgeS001G024082E2LogH5 q11EdgeS001G024082E2LogH4 q11EdgeS001G024082E2LogH5_exact hBridge32
theorem q11EdgeS001G024082E2LogH3_exact : hsum (q11EdgeS001G024082E2LogY ^ 2) 3 3 = q11EdgeS001G024082E2LogH3 := by
  have hBridge1 : q11EdgeS001G024082E2LogY = N3.frac (-169520573295) (929991054481) := rfl
  have hInt2 : (929991054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (929991054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (864883361414682310179361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-169520573295 : Int) * (-169520573295 : Int) * (864883361414682310179361 : Int) = (28737224770265467157025 : Int) * 929991054481 * 929991054481 := rfl
  have hBridge6 : (q11EdgeS001G024082E2LogY * q11EdgeS001G024082E2LogY) = N3.frac (28737224770265467157025) (864883361414682310179361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082E2LogY ^ 2) = (q11EdgeS001G024082E2LogY * q11EdgeS001G024082E2LogY) := pow_two q11EdgeS001G024082E2LogY
  have hBridge8 : (q11EdgeS001G024082E2LogY ^ 2) = N3.frac (28737224770265467157025) (864883361414682310179361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082E2LogH3 = N3.frac (8446679065305349121963531816519265712375563050231) (57597788621600918577217248409825700108279258360717) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082E2LogH4 = N3.frac (9772351998493894616386196) (85623452780053548707756739) := rfl
  have hInt19 : (864883361414682310179361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (85623452780053548707756739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8228255517371559796745321201403671444039894051531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28737224770265467157025 : Int) * (9772351998493894616386196 : Int) * (8228255517371559796745321201403671444039894051531 : Int) = (31203363990541332174030087873656324047952714100 : Int) * 864883361414682310179361 * 85623452780053548707756739 := rfl
  have hBridge23 : ((q11EdgeS001G024082E2LogY ^ 2) * q11EdgeS001G024082E2LogH4) = N3.frac (31203363990541332174030087873656324047952714100) (8228255517371559796745321201403671444039894051531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8228255517371559796745321201403671444039894051531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (57597788621600918577217248409825700108279258360717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8228255517371559796745321201403671444039894051531 + (31203363990541332174030087873656324047952714100 : Int) * 7) * (57597788621600918577217248409825700108279258360717 : Int) = (8446679065305349121963531816519265712375563050231 : Int) * 7 * 8228255517371559796745321201403671444039894051531 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G024082E2LogY ^ 2) * q11EdgeS001G024082E2LogH4)) = N3.frac (8446679065305349121963531816519265712375563050231) (57597788621600918577217248409825700108279258360717) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (57597788621600918577217248409825700108279258360717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (57597788621600918577217248409825700108279258360717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8446679065305349121963531816519265712375563050231 : Int) * 57597788621600918577217248409825700108279258360717 = (8446679065305349121963531816519265712375563050231 : Int) * 57597788621600918577217248409825700108279258360717 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G024082E2LogY ^ 2) * q11EdgeS001G024082E2LogH4)) = q11EdgeS001G024082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082E2LogY ^ 2) 3 2 q11EdgeS001G024082E2LogH4 q11EdgeS001G024082E2LogH3 q11EdgeS001G024082E2LogH4_exact hBridge32
theorem q11EdgeS001G024082E2LogH2_exact : hsum (q11EdgeS001G024082E2LogY ^ 2) 2 4 = q11EdgeS001G024082E2LogH2 := by
  have hBridge1 : q11EdgeS001G024082E2LogY = N3.frac (-169520573295) (929991054481) := rfl
  have hInt2 : (929991054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (929991054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (864883361414682310179361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-169520573295 : Int) * (-169520573295 : Int) * (864883361414682310179361 : Int) = (28737224770265467157025 : Int) * 929991054481 * 929991054481 := rfl
  have hBridge6 : (q11EdgeS001G024082E2LogY * q11EdgeS001G024082E2LogY) = N3.frac (28737224770265467157025) (864883361414682310179361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082E2LogY ^ 2) = (q11EdgeS001G024082E2LogY * q11EdgeS001G024082E2LogY) := pow_two q11EdgeS001G024082E2LogY
  have hBridge8 : (q11EdgeS001G024082E2LogY ^ 2) = N3.frac (28737224770265467157025) (864883361414682310179361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082E2LogH2 = N3.frac (51029039607412421917973760375039747616129990955055509456586507179304175712) (249076845165512718532894868052716406165926199039537548545335074375532809185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082E2LogH3 = N3.frac (8446679065305349121963531816519265712375563050231) (57597788621600918577217248409825700108279258360717) := rfl
  have hInt19 : (864883361414682310179361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (57597788621600918577217248409825700108279258360717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49815369033102543706578973610543281233185239807907509709067014875106561837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28737224770265467157025 : Int) * (8446679065305349121963531816519265712375563050231 : Int) * (49815369033102543706578973610543281233185239807907509709067014875106561837 : Int) = (242734114861975642278957352899293276588950229429599949503898460839522775 : Int) * 864883361414682310179361 * 57597788621600918577217248409825700108279258360717 := rfl
  have hBridge23 : ((q11EdgeS001G024082E2LogY ^ 2) * q11EdgeS001G024082E2LogH3) = N3.frac (242734114861975642278957352899293276588950229429599949503898460839522775) (49815369033102543706578973610543281233185239807907509709067014875106561837) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49815369033102543706578973610543281233185239807907509709067014875106561837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (249076845165512718532894868052716406165926199039537548545335074375532809185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49815369033102543706578973610543281233185239807907509709067014875106561837 + (242734114861975642278957352899293276588950229429599949503898460839522775 : Int) * 5) * (249076845165512718532894868052716406165926199039537548545335074375532809185 : Int) = (51029039607412421917973760375039747616129990955055509456586507179304175712 : Int) * 5 * 49815369033102543706578973610543281233185239807907509709067014875106561837 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G024082E2LogY ^ 2) * q11EdgeS001G024082E2LogH3)) = N3.frac (51029039607412421917973760375039747616129990955055509456586507179304175712) (249076845165512718532894868052716406165926199039537548545335074375532809185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (249076845165512718532894868052716406165926199039537548545335074375532809185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (249076845165512718532894868052716406165926199039537548545335074375532809185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51029039607412421917973760375039747616129990955055509456586507179304175712 : Int) * 249076845165512718532894868052716406165926199039537548545335074375532809185 = (51029039607412421917973760375039747616129990955055509456586507179304175712 : Int) * 249076845165512718532894868052716406165926199039537548545335074375532809185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G024082E2LogY ^ 2) * q11EdgeS001G024082E2LogH3)) = q11EdgeS001G024082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082E2LogY ^ 2) 2 3 q11EdgeS001G024082E2LogH3 q11EdgeS001G024082E2LogH2 q11EdgeS001G024082E2LogH3_exact hBridge32
theorem q11EdgeS001G024082E2LogH1_exact : hsum (q11EdgeS001G024082E2LogY ^ 2) 1 5 = q11EdgeS001G024082E2LogH1 := by
  have hBridge1 : q11EdgeS001G024082E2LogY = N3.frac (-169520573295) (929991054481) := rfl
  have hInt2 : (929991054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (929991054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (864883361414682310179361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-169520573295 : Int) * (-169520573295 : Int) * (864883361414682310179361 : Int) = (28737224770265467157025 : Int) * 929991054481 * 929991054481 := rfl
  have hBridge6 : (q11EdgeS001G024082E2LogY * q11EdgeS001G024082E2LogY) = N3.frac (28737224770265467157025) (864883361414682310179361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082E2LogY ^ 2) = (q11EdgeS001G024082E2LogY * q11EdgeS001G024082E2LogY) := pow_two q11EdgeS001G024082E2LogY
  have hBridge8 : (q11EdgeS001G024082E2LogY ^ 2) = N3.frac (28737224770265467157025) (864883361414682310179361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082E2LogH1 = N3.frac (43964343608067994488170093616057137035036780219482313556717870927753026444294723621349376924752237) (129253451458387801715039352613450243274790943329514796223091176567325784870641240712216974522938471) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082E2LogH2 = N3.frac (51029039607412421917973760375039747616129990955055509456586507179304175712) (249076845165512718532894868052716406165926199039537548545335074375532809185) := rfl
  have hInt19 : (864883361414682310179361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (249076845165512718532894868052716406165926199039537548545335074375532809185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43084483819462600571679784204483414424930314443171598741030392189108594956880413570738991507646157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28737224770265467157025 : Int) * (51029039607412421917973760375039747616129990955055509456586507179304175712 : Int) * (43084483819462600571679784204483414424930314443171598741030392189108594956880413570738991507646157 : Int) = (293286596201797972163436470524574203368821925436904938562492912881477162471436683536795139035360 : Int) * 864883361414682310179361 * 249076845165512718532894868052716406165926199039537548545335074375532809185 := rfl
  have hBridge23 : ((q11EdgeS001G024082E2LogY ^ 2) * q11EdgeS001G024082E2LogH2) = N3.frac (293286596201797972163436470524574203368821925436904938562492912881477162471436683536795139035360) (43084483819462600571679784204483414424930314443171598741030392189108594956880413570738991507646157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43084483819462600571679784204483414424930314443171598741030392189108594956880413570738991507646157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (129253451458387801715039352613450243274790943329514796223091176567325784870641240712216974522938471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43084483819462600571679784204483414424930314443171598741030392189108594956880413570738991507646157 + (293286596201797972163436470524574203368821925436904938562492912881477162471436683536795139035360 : Int) * 3) * (129253451458387801715039352613450243274790943329514796223091176567325784870641240712216974522938471 : Int) = (43964343608067994488170093616057137035036780219482313556717870927753026444294723621349376924752237 : Int) * 3 * 43084483819462600571679784204483414424930314443171598741030392189108594956880413570738991507646157 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G024082E2LogY ^ 2) * q11EdgeS001G024082E2LogH2)) = N3.frac (43964343608067994488170093616057137035036780219482313556717870927753026444294723621349376924752237) (129253451458387801715039352613450243274790943329514796223091176567325784870641240712216974522938471) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (129253451458387801715039352613450243274790943329514796223091176567325784870641240712216974522938471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (129253451458387801715039352613450243274790943329514796223091176567325784870641240712216974522938471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43964343608067994488170093616057137035036780219482313556717870927753026444294723621349376924752237 : Int) * 129253451458387801715039352613450243274790943329514796223091176567325784870641240712216974522938471 = (43964343608067994488170093616057137035036780219482313556717870927753026444294723621349376924752237 : Int) * 129253451458387801715039352613450243274790943329514796223091176567325784870641240712216974522938471 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G024082E2LogY ^ 2) * q11EdgeS001G024082E2LogH2)) = q11EdgeS001G024082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082E2LogY ^ 2) 1 4 q11EdgeS001G024082E2LogH2 q11EdgeS001G024082E2LogH1 q11EdgeS001G024082E2LogH2_exact hBridge32
theorem q11EdgeS001G024082E2LogH0_exact : hsum (q11EdgeS001G024082E2LogY ^ 2) 0 6 = q11EdgeS001G024082E2LogH0 := by
  have hBridge1 : q11EdgeS001G024082E2LogY = N3.frac (-169520573295) (929991054481) := rfl
  have hInt2 : (929991054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (929991054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (864883361414682310179361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-169520573295 : Int) * (-169520573295 : Int) * (864883361414682310179361 : Int) = (28737224770265467157025 : Int) * 929991054481 * 929991054481 := rfl
  have hBridge6 : (q11EdgeS001G024082E2LogY * q11EdgeS001G024082E2LogY) = N3.frac (28737224770265467157025) (864883361414682310179361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082E2LogY ^ 2) = (q11EdgeS001G024082E2LogY * q11EdgeS001G024082E2LogY) := pow_two q11EdgeS001G024082E2LogY
  have hBridge8 : (q11EdgeS001G024082E2LogY ^ 2) = N3.frac (28737224770265467157025) (864883361414682310179361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082E2LogH0 = N3.frac (37684190931974049090160906487071199702905173674329204972403154396037618022357394285779394548946228109788010837755225370652) (37263053190593304479374983444542451731943364971514869895876422620829665135269843335134977222213886728816084303185592365677) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082E2LogH1 = N3.frac (43964343608067994488170093616057137035036780219482313556717870927753026444294723621349376924752237) (129253451458387801715039352613450243274790943329514796223091176567325784870641240712216974522938471) := rfl
  have hInt19 : (864883361414682310179361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (129253451458387801715039352613450243274790943329514796223091176567325784870641240712216974522938471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37263053190593304479374983444542451731943364971514869895876422620829665135269843335134977222213886728816084303185592365677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28737224770265467157025 : Int) * (43964343608067994488170093616057137035036780219482313556717870927753026444294723621349376924752237 : Int) * (37263053190593304479374983444542451731943364971514869895876422620829665135269843335134977222213886728816084303185592365677 : Int) = (421137741380744610785923042528747970961808702814335076526731775207952887087550950644417326732341380971926534569633004975 : Int) * 864883361414682310179361 * 129253451458387801715039352613450243274790943329514796223091176567325784870641240712216974522938471 := rfl
  have hBridge23 : ((q11EdgeS001G024082E2LogY ^ 2) * q11EdgeS001G024082E2LogH1) = N3.frac (421137741380744610785923042528747970961808702814335076526731775207952887087550950644417326732341380971926534569633004975) (37263053190593304479374983444542451731943364971514869895876422620829665135269843335134977222213886728816084303185592365677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37263053190593304479374983444542451731943364971514869895876422620829665135269843335134977222213886728816084303185592365677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37263053190593304479374983444542451731943364971514869895876422620829665135269843335134977222213886728816084303185592365677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37263053190593304479374983444542451731943364971514869895876422620829665135269843335134977222213886728816084303185592365677 + (421137741380744610785923042528747970961808702814335076526731775207952887087550950644417326732341380971926534569633004975 : Int) * 1) * (37263053190593304479374983444542451731943364971514869895876422620829665135269843335134977222213886728816084303185592365677 : Int) = (37684190931974049090160906487071199702905173674329204972403154396037618022357394285779394548946228109788010837755225370652 : Int) * 1 * 37263053190593304479374983444542451731943364971514869895876422620829665135269843335134977222213886728816084303185592365677 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G024082E2LogY ^ 2) * q11EdgeS001G024082E2LogH1)) = N3.frac (37684190931974049090160906487071199702905173674329204972403154396037618022357394285779394548946228109788010837755225370652) (37263053190593304479374983444542451731943364971514869895876422620829665135269843335134977222213886728816084303185592365677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37263053190593304479374983444542451731943364971514869895876422620829665135269843335134977222213886728816084303185592365677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37263053190593304479374983444542451731943364971514869895876422620829665135269843335134977222213886728816084303185592365677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37684190931974049090160906487071199702905173674329204972403154396037618022357394285779394548946228109788010837755225370652 : Int) * 37263053190593304479374983444542451731943364971514869895876422620829665135269843335134977222213886728816084303185592365677 = (37684190931974049090160906487071199702905173674329204972403154396037618022357394285779394548946228109788010837755225370652 : Int) * 37263053190593304479374983444542451731943364971514869895876422620829665135269843335134977222213886728816084303185592365677 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G024082E2LogY ^ 2) * q11EdgeS001G024082E2LogH1)) = q11EdgeS001G024082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082E2LogY ^ 2) 0 5 q11EdgeS001G024082E2LogH1 q11EdgeS001G024082E2LogH0 q11EdgeS001G024082E2LogH1_exact hBridge32
theorem q11EdgeS001G024082E2LogP0_exact : (q11EdgeS001G024082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G024082E2LogP0 := by
  have hBridge1 : q11EdgeS001G024082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G024082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G024082E2LogP1_exact : (q11EdgeS001G024082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G024082E2LogP1 := by
  have hBridge1 : q11EdgeS001G024082E2LogP1 = N3.frac (28737224770265467157025) (864883361414682310179361) := rfl
  have hBridge2 : q11EdgeS001G024082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G024082E2LogY = N3.frac (-169520573295) (929991054481) := rfl
  have hInt4 : (929991054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (929991054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (864883361414682310179361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-169520573295 : Int) * (-169520573295 : Int) * (864883361414682310179361 : Int) = (28737224770265467157025 : Int) * 929991054481 * 929991054481 := rfl
  have hBridge8 : (q11EdgeS001G024082E2LogY * q11EdgeS001G024082E2LogY) = N3.frac (28737224770265467157025) (864883361414682310179361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082E2LogY ^ 2) = (q11EdgeS001G024082E2LogY * q11EdgeS001G024082E2LogY) := pow_two q11EdgeS001G024082E2LogY
  have hBridge10 : (q11EdgeS001G024082E2LogY ^ 2) = N3.frac (28737224770265467157025) (864883361414682310179361) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (864883361414682310179361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (864883361414682310179361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (28737224770265467157025 : Int) * (864883361414682310179361 : Int) = (28737224770265467157025 : Int) * 1 * 864883361414682310179361 := rfl
  have hBridge15 : (q11EdgeS001G024082E2LogP0 * (q11EdgeS001G024082E2LogY ^ 2)) = N3.frac (28737224770265467157025) (864883361414682310179361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (864883361414682310179361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (864883361414682310179361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28737224770265467157025 : Int) * 864883361414682310179361 = (28737224770265467157025 : Int) * 864883361414682310179361 := rfl
  have hBridge19 : (q11EdgeS001G024082E2LogP0 * (q11EdgeS001G024082E2LogY ^ 2)) = q11EdgeS001G024082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082E2LogY ^ 2) 0 q11EdgeS001G024082E2LogP0 q11EdgeS001G024082E2LogP1 q11EdgeS001G024082E2LogP0_exact hBridge19
theorem q11EdgeS001G024082E2LogP2_exact : (q11EdgeS001G024082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G024082E2LogP2 := by
  have hBridge1 : q11EdgeS001G024082E2LogP2 = N3.frac (825828087496759131621031091829958936006850625) (748023228851959981522301927400333767639990368321) := rfl
  have hBridge2 : q11EdgeS001G024082E2LogP1 = N3.frac (28737224770265467157025) (864883361414682310179361) := rfl
  have hBridge3 : q11EdgeS001G024082E2LogY = N3.frac (-169520573295) (929991054481) := rfl
  have hInt4 : (929991054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (929991054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (864883361414682310179361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-169520573295 : Int) * (-169520573295 : Int) * (864883361414682310179361 : Int) = (28737224770265467157025 : Int) * 929991054481 * 929991054481 := rfl
  have hBridge8 : (q11EdgeS001G024082E2LogY * q11EdgeS001G024082E2LogY) = N3.frac (28737224770265467157025) (864883361414682310179361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082E2LogY ^ 2) = (q11EdgeS001G024082E2LogY * q11EdgeS001G024082E2LogY) := pow_two q11EdgeS001G024082E2LogY
  have hBridge10 : (q11EdgeS001G024082E2LogY ^ 2) = N3.frac (28737224770265467157025) (864883361414682310179361) := hBridge9.trans hBridge8
  have hInt11 : (864883361414682310179361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (864883361414682310179361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (748023228851959981522301927400333767639990368321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28737224770265467157025 : Int) * (28737224770265467157025 : Int) * (748023228851959981522301927400333767639990368321 : Int) = (825828087496759131621031091829958936006850625 : Int) * 864883361414682310179361 * 864883361414682310179361 := rfl
  have hBridge15 : (q11EdgeS001G024082E2LogP1 * (q11EdgeS001G024082E2LogY ^ 2)) = N3.frac (825828087496759131621031091829958936006850625) (748023228851959981522301927400333767639990368321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (748023228851959981522301927400333767639990368321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (748023228851959981522301927400333767639990368321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (825828087496759131621031091829958936006850625 : Int) * 748023228851959981522301927400333767639990368321 = (825828087496759131621031091829958936006850625 : Int) * 748023228851959981522301927400333767639990368321 := rfl
  have hBridge19 : (q11EdgeS001G024082E2LogP1 * (q11EdgeS001G024082E2LogY ^ 2)) = q11EdgeS001G024082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082E2LogY ^ 2) 1 q11EdgeS001G024082E2LogP1 q11EdgeS001G024082E2LogP2 q11EdgeS001G024082E2LogP1_exact hBridge19
theorem q11EdgeS001G024082E2LogP3_exact : (q11EdgeS001G024082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G024082E2LogP3 := by
  have hBridge1 : q11EdgeS001G024082E2LogP3 = N3.frac (23732007371992824046522742540648683467546143573904213791342594390625) (646952844585747320864661994942120535495912205297500126091779413962422881) := rfl
  have hBridge2 : q11EdgeS001G024082E2LogP2 = N3.frac (825828087496759131621031091829958936006850625) (748023228851959981522301927400333767639990368321) := rfl
  have hBridge3 : q11EdgeS001G024082E2LogY = N3.frac (-169520573295) (929991054481) := rfl
  have hInt4 : (929991054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (929991054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (864883361414682310179361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-169520573295 : Int) * (-169520573295 : Int) * (864883361414682310179361 : Int) = (28737224770265467157025 : Int) * 929991054481 * 929991054481 := rfl
  have hBridge8 : (q11EdgeS001G024082E2LogY * q11EdgeS001G024082E2LogY) = N3.frac (28737224770265467157025) (864883361414682310179361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082E2LogY ^ 2) = (q11EdgeS001G024082E2LogY * q11EdgeS001G024082E2LogY) := pow_two q11EdgeS001G024082E2LogY
  have hBridge10 : (q11EdgeS001G024082E2LogY ^ 2) = N3.frac (28737224770265467157025) (864883361414682310179361) := hBridge9.trans hBridge8
  have hInt11 : (748023228851959981522301927400333767639990368321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (864883361414682310179361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (646952844585747320864661994942120535495912205297500126091779413962422881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (825828087496759131621031091829958936006850625 : Int) * (28737224770265467157025 : Int) * (646952844585747320864661994942120535495912205297500126091779413962422881 : Int) = (23732007371992824046522742540648683467546143573904213791342594390625 : Int) * 748023228851959981522301927400333767639990368321 * 864883361414682310179361 := rfl
  have hBridge15 : (q11EdgeS001G024082E2LogP2 * (q11EdgeS001G024082E2LogY ^ 2)) = N3.frac (23732007371992824046522742540648683467546143573904213791342594390625) (646952844585747320864661994942120535495912205297500126091779413962422881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (646952844585747320864661994942120535495912205297500126091779413962422881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (646952844585747320864661994942120535495912205297500126091779413962422881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23732007371992824046522742540648683467546143573904213791342594390625 : Int) * 646952844585747320864661994942120535495912205297500126091779413962422881 = (23732007371992824046522742540648683467546143573904213791342594390625 : Int) * 646952844585747320864661994942120535495912205297500126091779413962422881 := rfl
  have hBridge19 : (q11EdgeS001G024082E2LogP2 * (q11EdgeS001G024082E2LogY ^ 2)) = q11EdgeS001G024082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082E2LogY ^ 2) 2 q11EdgeS001G024082E2LogP2 q11EdgeS001G024082E2LogP3 q11EdgeS001G024082E2LogP2_exact hBridge19
theorem q11EdgeS001G024082E2LogP4_exact : (q11EdgeS001G024082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G024082E2LogP4 := by
  have hBridge1 : q11EdgeS001G024082E2LogP4 = N3.frac (681992030098554855979524265915793527210728559729415091759512839693187320871916931062890625) (559538750902111695736101093564719667856237849911319464169225872585825908530914461957649240359041) := rfl
  have hBridge2 : q11EdgeS001G024082E2LogP3 = N3.frac (23732007371992824046522742540648683467546143573904213791342594390625) (646952844585747320864661994942120535495912205297500126091779413962422881) := rfl
  have hBridge3 : q11EdgeS001G024082E2LogY = N3.frac (-169520573295) (929991054481) := rfl
  have hInt4 : (929991054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (929991054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (864883361414682310179361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-169520573295 : Int) * (-169520573295 : Int) * (864883361414682310179361 : Int) = (28737224770265467157025 : Int) * 929991054481 * 929991054481 := rfl
  have hBridge8 : (q11EdgeS001G024082E2LogY * q11EdgeS001G024082E2LogY) = N3.frac (28737224770265467157025) (864883361414682310179361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082E2LogY ^ 2) = (q11EdgeS001G024082E2LogY * q11EdgeS001G024082E2LogY) := pow_two q11EdgeS001G024082E2LogY
  have hBridge10 : (q11EdgeS001G024082E2LogY ^ 2) = N3.frac (28737224770265467157025) (864883361414682310179361) := hBridge9.trans hBridge8
  have hInt11 : (646952844585747320864661994942120535495912205297500126091779413962422881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (864883361414682310179361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (559538750902111695736101093564719667856237849911319464169225872585825908530914461957649240359041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23732007371992824046522742540648683467546143573904213791342594390625 : Int) * (28737224770265467157025 : Int) * (559538750902111695736101093564719667856237849911319464169225872585825908530914461957649240359041 : Int) = (681992030098554855979524265915793527210728559729415091759512839693187320871916931062890625 : Int) * 646952844585747320864661994942120535495912205297500126091779413962422881 * 864883361414682310179361 := rfl
  have hBridge15 : (q11EdgeS001G024082E2LogP3 * (q11EdgeS001G024082E2LogY ^ 2)) = N3.frac (681992030098554855979524265915793527210728559729415091759512839693187320871916931062890625) (559538750902111695736101093564719667856237849911319464169225872585825908530914461957649240359041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (559538750902111695736101093564719667856237849911319464169225872585825908530914461957649240359041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (559538750902111695736101093564719667856237849911319464169225872585825908530914461957649240359041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (681992030098554855979524265915793527210728559729415091759512839693187320871916931062890625 : Int) * 559538750902111695736101093564719667856237849911319464169225872585825908530914461957649240359041 = (681992030098554855979524265915793527210728559729415091759512839693187320871916931062890625 : Int) * 559538750902111695736101093564719667856237849911319464169225872585825908530914461957649240359041 := rfl
  have hBridge19 : (q11EdgeS001G024082E2LogP3 * (q11EdgeS001G024082E2LogY ^ 2)) = q11EdgeS001G024082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082E2LogY ^ 2) 3 q11EdgeS001G024082E2LogP3 q11EdgeS001G024082E2LogP4 q11EdgeS001G024082E2LogP3_exact hBridge19
theorem q11EdgeS001G024082E2LogP5_exact : (q11EdgeS001G024082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G024082E2LogP5 := by
  have hBridge1 : q11EdgeS001G024082E2LogP5 = N3.frac (19598558260471822633802538935469301112850483592118100961353635987639629256162724240055527128402009735697275390625) (483935755721990967264610174604447425090173571058634673972421072997787858899608355001752950937842684789819276664747952801) := rfl
  have hBridge2 : q11EdgeS001G024082E2LogP4 = N3.frac (681992030098554855979524265915793527210728559729415091759512839693187320871916931062890625) (559538750902111695736101093564719667856237849911319464169225872585825908530914461957649240359041) := rfl
  have hBridge3 : q11EdgeS001G024082E2LogY = N3.frac (-169520573295) (929991054481) := rfl
  have hInt4 : (929991054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (929991054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (864883361414682310179361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-169520573295 : Int) * (-169520573295 : Int) * (864883361414682310179361 : Int) = (28737224770265467157025 : Int) * 929991054481 * 929991054481 := rfl
  have hBridge8 : (q11EdgeS001G024082E2LogY * q11EdgeS001G024082E2LogY) = N3.frac (28737224770265467157025) (864883361414682310179361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082E2LogY ^ 2) = (q11EdgeS001G024082E2LogY * q11EdgeS001G024082E2LogY) := pow_two q11EdgeS001G024082E2LogY
  have hBridge10 : (q11EdgeS001G024082E2LogY ^ 2) = N3.frac (28737224770265467157025) (864883361414682310179361) := hBridge9.trans hBridge8
  have hInt11 : (559538750902111695736101093564719667856237849911319464169225872585825908530914461957649240359041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (864883361414682310179361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (483935755721990967264610174604447425090173571058634673972421072997787858899608355001752950937842684789819276664747952801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (681992030098554855979524265915793527210728559729415091759512839693187320871916931062890625 : Int) * (28737224770265467157025 : Int) * (483935755721990967264610174604447425090173571058634673972421072997787858899608355001752950937842684789819276664747952801 : Int) = (19598558260471822633802538935469301112850483592118100961353635987639629256162724240055527128402009735697275390625 : Int) * 559538750902111695736101093564719667856237849911319464169225872585825908530914461957649240359041 * 864883361414682310179361 := rfl
  have hBridge15 : (q11EdgeS001G024082E2LogP4 * (q11EdgeS001G024082E2LogY ^ 2)) = N3.frac (19598558260471822633802538935469301112850483592118100961353635987639629256162724240055527128402009735697275390625) (483935755721990967264610174604447425090173571058634673972421072997787858899608355001752950937842684789819276664747952801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (483935755721990967264610174604447425090173571058634673972421072997787858899608355001752950937842684789819276664747952801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (483935755721990967264610174604447425090173571058634673972421072997787858899608355001752950937842684789819276664747952801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19598558260471822633802538935469301112850483592118100961353635987639629256162724240055527128402009735697275390625 : Int) * 483935755721990967264610174604447425090173571058634673972421072997787858899608355001752950937842684789819276664747952801 = (19598558260471822633802538935469301112850483592118100961353635987639629256162724240055527128402009735697275390625 : Int) * 483935755721990967264610174604447425090173571058634673972421072997787858899608355001752950937842684789819276664747952801 := rfl
  have hBridge19 : (q11EdgeS001G024082E2LogP4 * (q11EdgeS001G024082E2LogY ^ 2)) = q11EdgeS001G024082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082E2LogY ^ 2) 4 q11EdgeS001G024082E2LogP4 q11EdgeS001G024082E2LogP5 q11EdgeS001G024082E2LogP4_exact hBridge19
theorem q11EdgeS001G024082E2LogP6_exact : (q11EdgeS001G024082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G024082E2LogP6 := by
  have hBridge1 : q11EdgeS001G024082E2LogP6 = N3.frac (563208173904321746822353245374973439191221387690486954285068522793813436835101534600861654234507799109375539232812103135237715087890625) (418547983117590126540647157353166284893808386247737714255549152849181329571855745949997132006309105215973156562802603552851796078155507872340161) := rfl
  have hBridge2 : q11EdgeS001G024082E2LogP5 = N3.frac (19598558260471822633802538935469301112850483592118100961353635987639629256162724240055527128402009735697275390625) (483935755721990967264610174604447425090173571058634673972421072997787858899608355001752950937842684789819276664747952801) := rfl
  have hBridge3 : q11EdgeS001G024082E2LogY = N3.frac (-169520573295) (929991054481) := rfl
  have hInt4 : (929991054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (929991054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (864883361414682310179361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-169520573295 : Int) * (-169520573295 : Int) * (864883361414682310179361 : Int) = (28737224770265467157025 : Int) * 929991054481 * 929991054481 := rfl
  have hBridge8 : (q11EdgeS001G024082E2LogY * q11EdgeS001G024082E2LogY) = N3.frac (28737224770265467157025) (864883361414682310179361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082E2LogY ^ 2) = (q11EdgeS001G024082E2LogY * q11EdgeS001G024082E2LogY) := pow_two q11EdgeS001G024082E2LogY
  have hBridge10 : (q11EdgeS001G024082E2LogY ^ 2) = N3.frac (28737224770265467157025) (864883361414682310179361) := hBridge9.trans hBridge8
  have hInt11 : (483935755721990967264610174604447425090173571058634673972421072997787858899608355001752950937842684789819276664747952801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (864883361414682310179361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (418547983117590126540647157353166284893808386247737714255549152849181329571855745949997132006309105215973156562802603552851796078155507872340161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19598558260471822633802538935469301112850483592118100961353635987639629256162724240055527128402009735697275390625 : Int) * (28737224770265467157025 : Int) * (418547983117590126540647157353166284893808386247737714255549152849181329571855745949997132006309105215973156562802603552851796078155507872340161 : Int) = (563208173904321746822353245374973439191221387690486954285068522793813436835101534600861654234507799109375539232812103135237715087890625 : Int) * 483935755721990967264610174604447425090173571058634673972421072997787858899608355001752950937842684789819276664747952801 * 864883361414682310179361 := rfl
  have hBridge15 : (q11EdgeS001G024082E2LogP5 * (q11EdgeS001G024082E2LogY ^ 2)) = N3.frac (563208173904321746822353245374973439191221387690486954285068522793813436835101534600861654234507799109375539232812103135237715087890625) (418547983117590126540647157353166284893808386247737714255549152849181329571855745949997132006309105215973156562802603552851796078155507872340161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (418547983117590126540647157353166284893808386247737714255549152849181329571855745949997132006309105215973156562802603552851796078155507872340161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (418547983117590126540647157353166284893808386247737714255549152849181329571855745949997132006309105215973156562802603552851796078155507872340161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (563208173904321746822353245374973439191221387690486954285068522793813436835101534600861654234507799109375539232812103135237715087890625 : Int) * 418547983117590126540647157353166284893808386247737714255549152849181329571855745949997132006309105215973156562802603552851796078155507872340161 = (563208173904321746822353245374973439191221387690486954285068522793813436835101534600861654234507799109375539232812103135237715087890625 : Int) * 418547983117590126540647157353166284893808386247737714255549152849181329571855745949997132006309105215973156562802603552851796078155507872340161 := rfl
  have hBridge19 : (q11EdgeS001G024082E2LogP5 * (q11EdgeS001G024082E2LogY ^ 2)) = q11EdgeS001G024082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082E2LogY ^ 2) 5 q11EdgeS001G024082E2LogP5 q11EdgeS001G024082E2LogP6 q11EdgeS001G024082E2LogP5_exact hBridge19
def q11EdgeS001G024082E2LogPositive : QI := ⟨((-482404803371 : Rat) / 274877906944), ((-964809606183 : Rat) / 549755813888)⟩
theorem q11EdgeS001G024082E2LogPositive_exact : logPos q11EdgeS001G024082E2LogArgument q11EdgeS001G024082E2LogK = q11EdgeS001G024082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G024082E2LogArgument q11EdgeS001G024082E2LogK q11EdgeS001G024082E2LogDown q11EdgeS001G024082E2LogUp q11EdgeS001G024082E2LogY q11EdgeS001G024082E2LogH0 q11EdgeS001G024082E2LogP6 q11EdgeS001G024082E2LogPositive
    q11EdgeS001G024082E2LogDown_exact q11EdgeS001G024082E2LogUp_exact q11EdgeS001G024082E2LogY_exact q11EdgeS001G024082E2LogH0_exact q11EdgeS001G024082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082E2LogDown = N3.frac (380235240593) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G024082E2LogUp = N3.frac (760470481187) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G024082E2LogY = N3.frac (-169520573295) (929991054481) := rfl
  have hBridge7 : q11EdgeS001G024082E2LogH0 = N3.frac (37684190931974049090160906487071199702905173674329204972403154396037618022357394285779394548946228109788010837755225370652) (37263053190593304479374983444542451731943364971514869895876422620829665135269843335134977222213886728816084303185592365677) := rfl
  have hBridge8 : q11EdgeS001G024082E2LogP6 = N3.frac (563208173904321746822353245374973439191221387690486954285068522793813436835101534600861654234507799109375539232812103135237715087890625) (418547983117590126540647157353166284893808386247737714255549152849181329571855745949997132006309105215973156562802603552851796078155507872340161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (380235240593 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 380235240592 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G024082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (929991054481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 929991054480 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-169520573295 : Int) * 1 < (0 : Int) * 929991054481 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 169520573294 rfl
  have hBridge16 : q11EdgeS001G024082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G024082E2LogY) = N3.frac (169520573295) (929991054481) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-169520573295) (929991054481))
  have hInt18 : (929991054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (37263053190593304479374983444542451731943364971514869895876422620829665135269843335134977222213886728816084303185592365677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34654306129901458702792241569401952270759054741230552382437636946811381914235723107721847343352608776253161929832961151602576581448637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-169520573295 : Int) * (37684190931974049090160906487071199702905173674329204972403154396037618022357394285779394548946228109788010837755225370652 : Int) * (34654306129901458702792241569401952270759054741230552382437636946811381914235723107721847343352608776253161929832961151602576581448637 : Int) = (-6388245650946481147826550011485194279119918718293828451483347387082696483536249606707680029835362527299107798133939035714855907938340 : Int) * 929991054481 * 37263053190593304479374983444542451731943364971514869895876422620829665135269843335134977222213886728816084303185592365677 := rfl
  have hBridge22 : (q11EdgeS001G024082E2LogY * q11EdgeS001G024082E2LogH0) = N3.frac (-6388245650946481147826550011485194279119918718293828451483347387082696483536249606707680029835362527299107798133939035714855907938340) (34654306129901458702792241569401952270759054741230552382437636946811381914235723107721847343352608776253161929832961151602576581448637) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (34654306129901458702792241569401952270759054741230552382437636946811381914235723107721847343352608776253161929832961151602576581448637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34654306129901458702792241569401952270759054741230552382437636946811381914235723107721847343352608776253161929832961151602576581448637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-6388245650946481147826550011485194279119918718293828451483347387082696483536249606707680029835362527299107798133939035714855907938340 : Int) * (34654306129901458702792241569401952270759054741230552382437636946811381914235723107721847343352608776253161929832961151602576581448637 : Int) = (-12776491301892962295653100022970388558239837436587656902966694774165392967072499213415360059670725054598215596267878071429711815876680 : Int) * 1 * 34654306129901458702792241569401952270759054741230552382437636946811381914235723107721847343352608776253161929832961151602576581448637 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G024082E2LogY * q11EdgeS001G024082E2LogH0)) = N3.frac (-12776491301892962295653100022970388558239837436587656902966694774165392967072499213415360059670725054598215596267878071429711815876680) (34654306129901458702792241569401952270759054741230552382437636946811381914235723107721847343352608776253161929832961151602576581448637) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (929991054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (418547983117590126540647157353166284893808386247737714255549152849181329571855745949997132006309105215973156562802603552851796078155507872340161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (389245880170423427601090674575026246212530122234494535781230822563936390246107713436056677893473159904634453116430898778768838849438621055695723061515311441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (169520573295 : Int) * (563208173904321746822353245374973439191221387690486954285068522793813436835101534600861654234507799109375539232812103135237715087890625 : Int) * (389245880170423427601090674575026246212530122234494535781230822563936390246107713436056677893473159904634453116430898778768838849438621055695723061515311441 : Int) = (95475372524690680999461166676969304657093670772556804508123272842366028891560682525072346626815826477170031820196072198500164377805090062255859375 : Int) * 929991054481 * 418547983117590126540647157353166284893808386247737714255549152849181329571855745949997132006309105215973156562802603552851796078155507872340161 := rfl
  have hBridge32 : ((-q11EdgeS001G024082E2LogY) * q11EdgeS001G024082E2LogP6) = N3.frac (95475372524690680999461166676969304657093670772556804508123272842366028891560682525072346626815826477170031820196072198500164377805090062255859375) (389245880170423427601090674575026246212530122234494535781230822563936390246107713436056677893473159904634453116430898778768838849438621055695723061515311441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (929991054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (929991054481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (864883361414682310179361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-169520573295 : Int) * (-169520573295 : Int) * (864883361414682310179361 : Int) = (28737224770265467157025 : Int) * 929991054481 * 929991054481 := rfl
  have hBridge37 : (q11EdgeS001G024082E2LogY * q11EdgeS001G024082E2LogY) = N3.frac (28737224770265467157025) (864883361414682310179361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G024082E2LogY ^ 2) = (q11EdgeS001G024082E2LogY * q11EdgeS001G024082E2LogY) := pow_two q11EdgeS001G024082E2LogY
  have hBridge39 : (q11EdgeS001G024082E2LogY ^ 2) = N3.frac (28737224770265467157025) (864883361414682310179361) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (864883361414682310179361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (864883361414682310179361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 864883361414682310179361 - (28737224770265467157025 : Int) * 1) * (864883361414682310179361 : Int) = (836146136644416843022336 : Int) * 1 * 864883361414682310179361 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G024082E2LogY ^ 2)) = N3.frac (836146136644416843022336) (864883361414682310179361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (389245880170423427601090674575026246212530122234494535781230822563936390246107713436056677893473159904634453116430898778768838849438621055695723061515311441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (864883361414682310179361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (376312521930000484525506359728568166242656472687607786177252897950440139896973506210007725821594545613624289234810564176204410178499908072489482762548412416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (836146136644416843022336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (95475372524690680999461166676969304657093670772556804508123272842366028891560682525072346626815826477170031820196072198500164377805090062255859375 : Int) * 864883361414682310179361 * (376312521930000484525506359728568166242656472687607786177252897950440139896973506210007725821594545613624289234810564176204410178499908072489482762548412416 : Int) = (95475372524690680999461166676969304657093670772556804508123272842366028891560682525072346626815826477170031820196072198500164377805090062255859375 : Int) * 389245880170423427601090674575026246212530122234494535781230822563936390246107713436056677893473159904634453116430898778768838849438621055695723061515311441 * (836146136644416843022336 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G024082E2LogY) * q11EdgeS001G024082E2LogP6) / ((1 : Rat) - (q11EdgeS001G024082E2LogY ^ 2))) = N3.frac (95475372524690680999461166676969304657093670772556804508123272842366028891560682525072346626815826477170031820196072198500164377805090062255859375) (376312521930000484525506359728568166242656472687607786177252897950440139896973506210007725821594545613624289234810564176204410178499908072489482762548412416) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (376312521930000484525506359728568166242656472687607786177252897950440139896973506210007725821594545613624289234810564176204410178499908072489482762548412416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (188156260965000242262753179864284083121328236343803893088626448975220069948486753105003862910797272806812144617405282088102205089249954036244741381274206208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (95475372524690680999461166676969304657093670772556804508123272842366028891560682525072346626815826477170031820196072198500164377805090062255859375 : Int) * (188156260965000242262753179864284083121328236343803893088626448975220069948486753105003862910797272806812144617405282088102205089249954036244741381274206208 : Int) = (95475372524690680999461166676969304657093670772556804508123272842366028891560682525072346626815826477170031820196072198500164377805090062255859375 : Int) * 1 * 376312521930000484525506359728568166242656472687607786177252897950440139896973506210007725821594545613624289234810564176204410178499908072489482762548412416 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G024082E2LogY) * q11EdgeS001G024082E2LogP6) / ((1 : Rat) - (q11EdgeS001G024082E2LogY ^ 2)))) = N3.frac (95475372524690680999461166676969304657093670772556804508123272842366028891560682525072346626815826477170031820196072198500164377805090062255859375) (188156260965000242262753179864284083121328236343803893088626448975220069948486753105003862910797272806812144617405282088102205089249954036244741381274206208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS001G024082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS001G024082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS001G024082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS001G024082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((760470481187 : Int) * 549755813888 - (380235240593 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G024082E2LogUp - q11EdgeS001G024082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (760470481186 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (380235240593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (760470481186 : Int) = (1 : Int) * 1099511627776 * (380235240593 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G024082E2LogUp - q11EdgeS001G024082E2LogDown) / q11EdgeS001G024082E2LogDown) = N3.frac (1) (760470481186) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (34654306129901458702792241569401952270759054741230552382437636946811381914235723107721847343352608776253161929832961151602576581448637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (188156260965000242262753179864284083121328236343803893088626448975220069948486753105003862910797272806812144617405282088102205089249954036244741381274206208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (14488032094305018654231994849549874400342274198472899767824236571091945386033479989085297444131390006124535135540206720783869791872246460790845086358113878016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-12776491301892962295653100022970388558239837436587656902966694774165392967072499213415360059670725054598215596267878071429711815876680 : Int) * 188156260965000242262753179864284083121328236343803893088626448975220069948486753105003862910797272806812144617405282088102205089249954036244741381274206208 - (95475372524690680999461166676969304657093670772556804508123272842366028891560682525072346626815826477170031820196072198500164377805090062255859375 : Int) * 34654306129901458702792241569401952270759054741230552382437636946811381914235723107721847343352608776253161929832961151602576581448637) * (14488032094305018654231994849549874400342274198472899767824236571091945386033479989085297444131390006124535135540206720783869791872246460790845086358113878016 : Int) = (-5341506928326001733787296225373552924722818435180321960119476114760673328580269244315829449172594243521235011148248606727547480832878729040482657814031934115 : Int) * 34654306129901458702792241569401952270759054741230552382437636946811381914235723107721847343352608776253161929832961151602576581448637 * 188156260965000242262753179864284083121328236343803893088626448975220069948486753105003862910797272806812144617405282088102205089249954036244741381274206208 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G024082E2LogY * q11EdgeS001G024082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G024082E2LogY) * q11EdgeS001G024082E2LogP6) / ((1 : Rat) - (q11EdgeS001G024082E2LogY ^ 2))))) = N3.frac (-5341506928326001733787296225373552924722818435180321960119476114760673328580269244315829449172594243521235011148248606727547480832878729040482657814031934115) (14488032094305018654231994849549874400342274198472899767824236571091945386033479989085297444131390006124535135540206720783869791872246460790845086358113878016) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G024082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (14488032094305018654231994849549874400342274198472899767824236571091945386033479989085297444131390006124535135540206720783869791872246460790845086358113878016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6908432051804074599376676010870873642130982493626069911872976575418446248070468897383354875627226832449214523096183166877684493957637052913115065745408000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5341506928326001733787296225373552924722818435180321960119476114760673328580269244315829449172594243521235011148248606727547480832878729040482657814031934115 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 14488032094305018654231994849549874400342274198472899767824236571091945386033479989085297444131390006124535135540206720783869791872246460790845086358113878016) * (6908432051804074599376676010870873642130982493626069911872976575418446248070468897383354875627226832449214523096183166877684493957637052913115065745408000000000000000000000 : Int) = (-12124149381821178646874893793526642306804117576762298289985149551265364300511325240601438365595680040487992771921703443530687424649125119395946956965717533670094872532414463 : Int) * 14488032094305018654231994849549874400342274198472899767824236571091945386033479989085297444131390006124535135540206720783869791872246460790845086358113878016 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G024082E2LogY * q11EdgeS001G024082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G024082E2LogY) * q11EdgeS001G024082E2LogP6) / ((1 : Rat) - (q11EdgeS001G024082E2LogY ^ 2))))) + ((q11EdgeS001G024082E2LogK : Rat) * L2.hi)) = N3.frac (-12124149381821178646874893793526642306804117576762298289985149551265364300511325240601438365595680040487992771921703443530687424649125119395946956965717533670094872532414463) (6908432051804074599376676010870873642130982493626069911872976575418446248070468897383354875627226832449214523096183166877684493957637052913115065745408000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (34654306129901458702792241569401952270759054741230552382437636946811381914235723107721847343352608776253161929832961151602576581448637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (188156260965000242262753179864284083121328236343803893088626448975220069948486753105003862910797272806812144617405282088102205089249954036244741381274206208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (14488032094305018654231994849549874400342274198472899767824236571091945386033479989085297444131390006124535135540206720783869791872246460790845086358113878016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-12776491301892962295653100022970388558239837436587656902966694774165392967072499213415360059670725054598215596267878071429711815876680 : Int) * 188156260965000242262753179864284083121328236343803893088626448975220069948486753105003862910797272806812144617405282088102205089249954036244741381274206208 + (95475372524690680999461166676969304657093670772556804508123272842366028891560682525072346626815826477170031820196072198500164377805090062255859375 : Int) * 34654306129901458702792241569401952270759054741230552382437636946811381914235723107721847343352608776253161929832961151602576581448637) * (14488032094305018654231994849549874400342274198472899767824236571091945386033479989085297444131390006124535135540206720783869791872246460790845086358113878016 : Int) = (-5341506913622794364984931351456533256469545517987896661145728220509689310855900795015484340311452862991597733664063706417352362263853414858498788226629590365 : Int) * 34654306129901458702792241569401952270759054741230552382437636946811381914235723107721847343352608776253161929832961151602576581448637 * 188156260965000242262753179864284083121328236343803893088626448975220069948486753105003862910797272806812144617405282088102205089249954036244741381274206208 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G024082E2LogY * q11EdgeS001G024082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G024082E2LogY) * q11EdgeS001G024082E2LogP6) / ((1 : Rat) - (q11EdgeS001G024082E2LogY ^ 2))))) = N3.frac (-5341506913622794364984931351456533256469545517987896661145728220509689310855900795015484340311452862991597733664063706417352362263853414858498788226629590365) (14488032094305018654231994849549874400342274198472899767824236571091945386033479989085297444131390006124535135540206720783869791872246460790845086358113878016) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (14488032094305018654231994849549874400342274198472899767824236571091945386033479989085297444131390006124535135540206720783869791872246460790845086358113878016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (760470481186 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (14488032094305018654231994849549874400342274198472899767824236571091945386033479989085297444131390006124535135540206720783869791872246460790845086358113878016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5341506913622794364984931351456533256469545517987896661145728220509689310855900795015484340311452862991597733664063706417352362263853414858498788226629590365 : Int) * 760470481186 + (1 : Int) * 14488032094305018654231994849549874400342274198472899767824236571091945386033479989085297444131390006124535135540206720783869791872246460790845086358113878016) * (14488032094305018654231994849549874400342274198472899767824236571091945386033479989085297444131390006124535135540206720783869791872246460790845086358113878016 : Int) = (-5341506913603742958713763467574141287007387041279869387262917472954030490318803044384801676940883030107834029639706597693483585958065054614446644070626319709 : Int) * 14488032094305018654231994849549874400342274198472899767824236571091945386033479989085297444131390006124535135540206720783869791872246460790845086358113878016 * 760470481186 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G024082E2LogY * q11EdgeS001G024082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G024082E2LogY) * q11EdgeS001G024082E2LogP6) / ((1 : Rat) - (q11EdgeS001G024082E2LogY ^ 2))))) + ((q11EdgeS001G024082E2LogUp - q11EdgeS001G024082E2LogDown) / q11EdgeS001G024082E2LogDown)) = N3.frac (-5341506913603742958713763467574141287007387041279869387262917472954030490318803044384801676940883030107834029639706597693483585958065054614446644070626319709) (14488032094305018654231994849549874400342274198472899767824236571091945386033479989085297444131390006124535135540206720783869791872246460790845086358113878016) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G024082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (14488032094305018654231994849549874400342274198472899767824236571091945386033479989085297444131390006124535135540206720783869791872246460790845086358113878016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6908432051804074599376676010870873642130982493626069911872976575418446248070468897383354875627226832449214523096183166877684493957637052913115065745408000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5341506913603742958713763467574141287007387041279869387262917472954030490318803044384801676940883030107834029639706597693483585958065054614446644070626319709 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 14488032094305018654231994849549874400342274198472899767824236571091945386033479989085297444131390006124535135540206720783869791872246460790845086358113878016) * (6908432051804074599376676010870873642130982493626069911872976575418446248070468897383354875627226832449214523096183166877684493957637052913115065745408000000000000000000000 : Int) = (-12124149374801058610223993514487249036777006817218139201060148792997204130052953757240570072308508593977882118808908191185453047195371606122896766360959219858038478826704897 : Int) * 14488032094305018654231994849549874400342274198472899767824236571091945386033479989085297444131390006124535135540206720783869791872246460790845086358113878016 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G024082E2LogY * q11EdgeS001G024082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G024082E2LogY) * q11EdgeS001G024082E2LogP6) / ((1 : Rat) - (q11EdgeS001G024082E2LogY ^ 2))))) + ((q11EdgeS001G024082E2LogUp - q11EdgeS001G024082E2LogDown) / q11EdgeS001G024082E2LogDown)) + ((q11EdgeS001G024082E2LogK : Rat) * L2.lo)) = N3.frac (-12124149374801058610223993514487249036777006817218139201060148792997204130052953757240570072308508593977882118808908191185453047195371606122896766360959219858038478826704897) (6908432051804074599376676010870873642130982493626069911872976575418446248070468897383354875627226832449214523096183166877684493957637052913115065745408000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6908432051804074599376676010870873642130982493626069911872976575418446248070468897383354875627226832449214523096183166877684493957637052913115065745408000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1929619213484 : Int) * 6908432051804074599376676010870873642130982493626069911872976575418446248070468897383354875627226832449214523096183166877684493957637052913115065745408000000000000000000000 ≤ (-12124149381821178646874893793526642306804117576762298289985149551265364300511325240601438365595680040487992771921703443530687424649125119395946956965717533670094872532414463 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4246494339376390403347696834830007853702841897897190794321394802222101959311598138022924416087459391892654133747246377425254776012795641715227871251371329533742463385075712 rfl
  have hInt115 : (-12124149381821178646874893793526642306804117576762298289985149551265364300511325240601438365595680040487992771921703443530687424649125119395946956965717533670094872532414463 : Int) * 1099511627776 < ((-1929619213484 : Int)+1) * 6908432051804074599376676010870873642130982493626069911872976575418446248070468897383354875627226832449214523096183166877684493957637052913115065745408000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2661937712427684196028979176040865788428140595728879117551581773196344288758870759360430459539767440556560389348936789452429717944841411197887194494036670466257536614924287 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G024082E2LogY * q11EdgeS001G024082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G024082E2LogY) * q11EdgeS001G024082E2LogP6) / ((1 : Rat) - (q11EdgeS001G024082E2LogY ^ 2))))) + ((q11EdgeS001G024082E2LogK : Rat) * L2.hi))) = N3.frac (-1929619213484) 1099511627776 := root129_rdn_cert (-1929619213484 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6908432051804074599376676010870873642130982493626069911872976575418446248070468897383354875627226832449214523096183166877684493957637052913115065745408000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1929619212366 : Int)-1) * 6908432051804074599376676010870873642130982493626069911872976575418446248070468897383354875627226832449214523096183166877684493957637052913115065745408000000000000000000000 < (-12124149374801058610223993514487249036777006817218139201060148792997204130052953757240570072308508593977882118808908191185453047195371606122896766360959219858038478826704897 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6231501155169208162056500646992212470037484134609816937665639793191300580805836133740379311595366192048021074823980845462194565262444162150574904193784506806788081139580927 rfl
  have hInt119 : (-12124149374801058610223993514487249036777006817218139201060148792997204130052953757240570072308508593977882118808908191185453047195371606122896766360959219858038478826704897 : Int) * 1099511627776 ≤ (-1929619212366 : Int) * 6908432051804074599376676010870873642130982493626069911872976575418446248070468897383354875627226832449214523096183166877684493957637052913115065745408000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 676930896634866437320175363878661172093498359016252974207336782227145667264632763642975564031860640401193448272202321415489928695192890762540161551623493193211918860419072 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G024082E2LogY * q11EdgeS001G024082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G024082E2LogY) * q11EdgeS001G024082E2LogP6) / ((1 : Rat) - (q11EdgeS001G024082E2LogY ^ 2))))) + ((q11EdgeS001G024082E2LogUp - q11EdgeS001G024082E2LogDown) / q11EdgeS001G024082E2LogDown)) + ((q11EdgeS001G024082E2LogK : Rat) * L2.lo))) = N3.frac (-1929619212366) 1099511627776 := root129_rup_cert (-1929619212366 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G024082E2LogPositive.lo = N3.frac (-482404803371) (274877906944) := rfl
  have hBridge122 : q11EdgeS001G024082E2LogPositive.hi = N3.frac (-964809606183) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1929619213484 : Int) * 274877906944 = (-482404803371 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G024082E2LogY * q11EdgeS001G024082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G024082E2LogY) * q11EdgeS001G024082E2LogP6) / ((1 : Rat) - (q11EdgeS001G024082E2LogY ^ 2))))) + ((q11EdgeS001G024082E2LogK : Rat) * L2.hi))) = q11EdgeS001G024082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1929619212366 : Int) * 549755813888 = (-964809606183 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G024082E2LogY * q11EdgeS001G024082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G024082E2LogY) * q11EdgeS001G024082E2LogP6) / ((1 : Rat) - (q11EdgeS001G024082E2LogY ^ 2))))) + ((q11EdgeS001G024082E2LogUp - q11EdgeS001G024082E2LogDown) / q11EdgeS001G024082E2LogDown)) + ((q11EdgeS001G024082E2LogK : Rat) * L2.lo))) = q11EdgeS001G024082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G024082E2LogValue : QI := ⟨((-482404803371 : Rat) / 274877906944), ((-964809606183 : Rat) / 549755813888)⟩
theorem q11EdgeS001G024082E2LogValue_exact : logI q11EdgeS001G024082E2LogArgument = q11EdgeS001G024082E2LogValue := by
  refine q11LogI082_exact q11EdgeS001G024082E2LogArgument q11EdgeS001G024082E2LogK q11EdgeS001G024082E2LogPositive q11EdgeS001G024082E2LogValue q11EdgeS001G024082E2LogK_exact q11EdgeS001G024082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082E2LogArgument = N3.frac (271499599675084790908703478243838434363041) (1570169910151305226732974699985476025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1570169910151305226732974699985476025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570169910151305226732974699985476024999999 rfl
  have hInt7 : (0 : Int) * 1570169910151305226732974699985476025000000 < (271499599675084790908703478243838434363041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 271499599675084790908703478243838434363040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G024082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G024082E2LogPositive.lo = N3.frac (-482404803371) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G024082E2LogPositive.hi = N3.frac (-964809606183) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G024082E2LogValue.lo = N3.frac (-482404803371) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G024082E2LogValue.hi = N3.frac (-964809606183) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-482404803371 : Int) * 274877906944 = (-482404803371 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G024082E2LogPositive.lo = q11EdgeS001G024082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-964809606183 : Int) * 549755813888 = (-964809606183 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G024082E2LogPositive.hi = q11EdgeS001G024082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G024082E2AtanMagnitude : Rat := ((501411339288630750929 : Rat) / 141726033275000000000)
def q11EdgeS001G024082E2AtanReduced : Rat := ((141726033275000000000 : Rat) / 501411339288630750929)
def q11EdgeS001G024082E2AtanRatio : Rat := ((65492793811369249071 : Rat) / 2147371390429523003716)
def q11EdgeS001G024082E2AtanDown : Rat := ((33534063391 : Rat) / 1099511627776)
def q11EdgeS001G024082E2AtanUp : Rat := ((1047939481 : Rat) / 34359738368)
def q11EdgeS001G024082E2AtanIndex : Nat := 1
theorem q11EdgeS001G024082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G024082E2AtanArgument = q11EdgeS001G024082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS001G024082E2AtanArgument = N3.frac (501411339288630750929) (141726033275000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (141726033275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141726033274999999999 rfl
  have hInt5 : (0 : Int) * 141726033275000000000 ≤ (501411339288630750929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 501411339288630750929 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G024082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G024082E2AtanMagnitude = N3.frac (501411339288630750929) (141726033275000000000) := rfl
  have hInt8 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (501411339288630750929 : Int) * 141726033275000000000 = (501411339288630750929 : Int) * 141726033275000000000 := rfl
  have hBridge11 : q11EdgeS001G024082E2AtanArgument = q11EdgeS001G024082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G024082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS001G024082E2AtanMagnitude = q11EdgeS001G024082E2AtanReduced := by
  have hBridge1 : q11EdgeS001G024082E2AtanMagnitude = N3.frac (501411339288630750929) (141726033275000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (141726033275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141726033274999999999 rfl
  have hInt5 : (1 : Int) * 141726033275000000000 < (501411339288630750929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 359685306013630750928 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G024082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (501411339288630750929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (501411339288630750929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 141726033275000000000 * (501411339288630750929 : Int) = (141726033275000000000 : Int) * 1 * (501411339288630750929 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G024082E2AtanMagnitude) = N3.frac (141726033275000000000) (501411339288630750929) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G024082E2AtanReduced = N3.frac (141726033275000000000) (501411339288630750929) := rfl
  have hInt14 : (501411339288630750929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (501411339288630750929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (141726033275000000000 : Int) * 501411339288630750929 = (141726033275000000000 : Int) * 501411339288630750929 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G024082E2AtanMagnitude) = q11EdgeS001G024082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G024082E2AtanIndex_exact : atIdx q11EdgeS001G024082E2AtanReduced = q11EdgeS001G024082E2AtanIndex := by
  have hBridge1 : q11EdgeS001G024082E2AtanReduced = N3.frac (141726033275000000000) (501411339288630750929) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (501411339288630750929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 501411339288630750928 rfl
  have hInt12 : (1 : Int) * 501411339288630750929 ≤ (141726033275000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 632396926911369249071 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS001G024082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (501411339288630750929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 501411339288630750928 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (141726033275000000000 : Int) * 8 < (3 : Int) * 501411339288630750929 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 370425751665892252786 rfl
  have hBridge25 : q11EdgeS001G024082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS001G024082E2AtanIndex]
theorem q11EdgeS001G024082E2AtanRatio_exact : (q11EdgeS001G024082E2AtanReduced - (q11EdgeS001G024082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS001G024082E2AtanReduced * ((q11EdgeS001G024082E2AtanIndex : Rat) / 4)) = q11EdgeS001G024082E2AtanRatio := by
  have hBridge1 : q11EdgeS001G024082E2AtanReduced = N3.frac (141726033275000000000) (501411339288630750929) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS001G024082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS001G024082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS001G024082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G024082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (501411339288630750929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2005645357154523003716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((141726033275000000000 : Int) * 4 - (1 : Int) * 501411339288630750929) * (2005645357154523003716 : Int) = (65492793811369249071 : Int) * 501411339288630750929 * 4 := rfl
  have hBridge16 : (q11EdgeS001G024082E2AtanReduced - ((q11EdgeS001G024082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (65492793811369249071) (2005645357154523003716) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (501411339288630750929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (501411339288630750929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (141726033275000000000 : Int) * (1 : Int) * (501411339288630750929 : Int) = (35431508318750000000 : Int) * 501411339288630750929 * 4 := rfl
  have hBridge22 : (q11EdgeS001G024082E2AtanReduced * ((q11EdgeS001G024082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (35431508318750000000) (501411339288630750929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (501411339288630750929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (501411339288630750929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 501411339288630750929 + (35431508318750000000 : Int) * 1) * (501411339288630750929 : Int) = (536842847607380750929 : Int) * 1 * 501411339288630750929 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G024082E2AtanReduced * ((q11EdgeS001G024082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (536842847607380750929) (501411339288630750929) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2005645357154523003716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (501411339288630750929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2147371390429523003716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (536842847607380750929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (65492793811369249071 : Int) * 501411339288630750929 * (2147371390429523003716 : Int) = (65492793811369249071 : Int) * 2005645357154523003716 * (536842847607380750929 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G024082E2AtanReduced - ((q11EdgeS001G024082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G024082E2AtanReduced * ((q11EdgeS001G024082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (65492793811369249071) (2147371390429523003716) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G024082E2AtanRatio = N3.frac (65492793811369249071) (2147371390429523003716) := rfl
  have hInt35 : (2147371390429523003716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2147371390429523003716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (65492793811369249071 : Int) * 2147371390429523003716 = (65492793811369249071 : Int) * 2147371390429523003716 := rfl
  have hBridge38 : ((q11EdgeS001G024082E2AtanReduced - ((q11EdgeS001G024082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G024082E2AtanReduced * ((q11EdgeS001G024082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G024082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G024082E2AtanDown_exact : rdn q11EdgeS001G024082E2AtanRatio = q11EdgeS001G024082E2AtanDown := by
  have hBridge1 : q11EdgeS001G024082E2AtanRatio = N3.frac (65492793811369249071) (2147371390429523003716) := rfl
  have hInt2 : 0 < (2147371390429523003716 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (33534063391 : Int) * 2147371390429523003716 ≤ (65492793811369249071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 453107016940913235140 rfl
  have hInt4 : (65492793811369249071 : Int) * 1099511627776 < ((33534063391 : Int)+1) * 2147371390429523003716 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1694264373488609768575 rfl
  have hBridge5 : (rdn q11EdgeS001G024082E2AtanRatio) = N3.frac (33534063391) 1099511627776 := root129_rdn_cert (33534063391 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G024082E2AtanDown = N3.frac (33534063391) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33534063391 : Int) * 1099511627776 = (33534063391 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G024082E2AtanRatio) = q11EdgeS001G024082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G024082E2AtanUp_exact : rup q11EdgeS001G024082E2AtanRatio = q11EdgeS001G024082E2AtanUp := by
  have hBridge1 : q11EdgeS001G024082E2AtanRatio = N3.frac (65492793811369249071) (2147371390429523003716) := rfl
  have hInt2 : 0 < (2147371390429523003716 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((33534063392 : Int)-1) * 2147371390429523003716 < (65492793811369249071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 453107016940913235139 rfl
  have hInt4 : (65492793811369249071 : Int) * 1099511627776 ≤ (33534063392 : Int) * 2147371390429523003716 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1694264373488609768576 rfl
  have hBridge5 : (rup q11EdgeS001G024082E2AtanRatio) = N3.frac (33534063392) 1099511627776 := root129_rup_cert (33534063392 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G024082E2AtanUp = N3.frac (1047939481) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33534063392 : Int) * 34359738368 = (1047939481 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G024082E2AtanRatio) = q11EdgeS001G024082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G024082E2AtanH0 : Rat := ((8944723077880049585533226032986194423538158203269887508446207537650370689363630400966699198282020223523359656843800066086533 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G024082E2AtanH1 : Rat := ((2465689033840517365667375049101003085439037700696397148773278460610894905415100813354390539468901947 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G024082E2AtanH2 : Rat := ((1223612067851863924876492562770641954638795707882951491163700243421917535493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G024082E2AtanH3 : Rat := ((144584061998713899266214108665290894396060983563455 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G024082E2AtanH4 : Rat := ((13288063215093316463998007 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G024082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G024082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G024082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G024082E2AtanP1 : Rat := ((1124533407511606418881 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G024082E2AtanP2 : Rat := ((1264575384609664667796381242974241233292161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G024082E2AtanP3 : Rat := ((1422057266310406457929801564146299440722966734415338363219691841 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G024082E2AtanP4 : Rat := ((1599150903360681319151373495448368719638232987836314751253565832734554874834384049921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G024082E2AtanP5 : Rat := ((1798298614481450580585222663157362304845849223358736062309187729276972241292872719381720622592508340958401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G024082E2AtanP6 : Rat := ((2022246868666226273921147433589346081727615302303948601262153216230902054704840131689972070717936705510447256259057071001969281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G024082E2AtanH6_exact : hsum (-q11EdgeS001G024082E2AtanDown ^ 2) 6 0 = q11EdgeS001G024082E2AtanH6 := by
  have hBridge1 : q11EdgeS001G024082E2AtanDown = N3.frac (33534063391) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33534063391 : Int) * (33534063391 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1124533407511606418881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082E2AtanDown * q11EdgeS001G024082E2AtanDown) = N3.frac (1124533407511606418881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082E2AtanDown ^ 2) = (q11EdgeS001G024082E2AtanDown * q11EdgeS001G024082E2AtanDown) := pow_two q11EdgeS001G024082E2AtanDown
  have hBridge8 : (q11EdgeS001G024082E2AtanDown ^ 2) = N3.frac (1124533407511606418881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082E2AtanDown ^ 2)) = N3.frac (-1124533407511606418881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1124533407511606418881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G024082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G024082E2AtanH5_exact : hsum (-q11EdgeS001G024082E2AtanDown ^ 2) 5 1 = q11EdgeS001G024082E2AtanH5 := by
  have hBridge1 : q11EdgeS001G024082E2AtanDown = N3.frac (33534063391) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33534063391 : Int) * (33534063391 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1124533407511606418881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082E2AtanDown * q11EdgeS001G024082E2AtanDown) = N3.frac (1124533407511606418881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082E2AtanDown ^ 2) = (q11EdgeS001G024082E2AtanDown * q11EdgeS001G024082E2AtanDown) := pow_two q11EdgeS001G024082E2AtanDown
  have hBridge8 : (q11EdgeS001G024082E2AtanDown ^ 2) = N3.frac (1124533407511606418881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082E2AtanDown ^ 2)) = N3.frac (-1124533407511606418881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1124533407511606418881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1124533407511606418881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G024082E2AtanDown ^ 2)) * q11EdgeS001G024082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G024082E2AtanDown ^ 2)) * q11EdgeS001G024082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G024082E2AtanDown ^ 2)) * q11EdgeS001G024082E2AtanH6)) = q11EdgeS001G024082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082E2AtanDown ^ 2) 5 0 q11EdgeS001G024082E2AtanH6 q11EdgeS001G024082E2AtanH5 q11EdgeS001G024082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ed71a24010307a40 : q11EdgeS001G024082E2AtanH4 = N3.frac (13288063215093316463998007) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G024082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082E2AtanH4_exact : hsum (-q11EdgeS001G024082E2AtanDown ^ 2) 4 2 = q11EdgeS001G024082E2AtanH4 := by
  have hBridge1 : q11EdgeS001G024082E2AtanDown = N3.frac (33534063391) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33534063391 : Int) * (33534063391 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1124533407511606418881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082E2AtanDown * q11EdgeS001G024082E2AtanDown) = N3.frac (1124533407511606418881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082E2AtanDown ^ 2) = (q11EdgeS001G024082E2AtanDown * q11EdgeS001G024082E2AtanDown) := pow_two q11EdgeS001G024082E2AtanDown
  have hBridge8 : (q11EdgeS001G024082E2AtanDown ^ 2) = N3.frac (1124533407511606418881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082E2AtanDown ^ 2)) = N3.frac (-1124533407511606418881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1124533407511606418881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082E2AtanH4 = N3.frac (13288063215093316463998007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ed71a24010307a40
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1124533407511606418881 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1124533407511606418881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G024082E2AtanDown ^ 2)) * q11EdgeS001G024082E2AtanH5) = N3.frac (-1124533407511606418881) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1124533407511606418881 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13288063215093316463998007 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G024082E2AtanDown ^ 2)) * q11EdgeS001G024082E2AtanH5)) = N3.frac (13288063215093316463998007) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13288063215093316463998007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13288063215093316463998007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G024082E2AtanDown ^ 2)) * q11EdgeS001G024082E2AtanH5)) = q11EdgeS001G024082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082E2AtanDown ^ 2) 4 1 q11EdgeS001G024082E2AtanH5 q11EdgeS001G024082E2AtanH4 q11EdgeS001G024082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6f36e394de728c5e : q11EdgeS001G024082E2AtanH3 = N3.frac (144584061998713899266214108665290894396060983563455) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G024082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082E2AtanH3_exact : hsum (-q11EdgeS001G024082E2AtanDown ^ 2) 3 3 = q11EdgeS001G024082E2AtanH3 := by
  have hBridge1 : q11EdgeS001G024082E2AtanDown = N3.frac (33534063391) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33534063391 : Int) * (33534063391 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1124533407511606418881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082E2AtanDown * q11EdgeS001G024082E2AtanDown) = N3.frac (1124533407511606418881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082E2AtanDown ^ 2) = (q11EdgeS001G024082E2AtanDown * q11EdgeS001G024082E2AtanDown) := pow_two q11EdgeS001G024082E2AtanDown
  have hBridge8 : (q11EdgeS001G024082E2AtanDown ^ 2) = N3.frac (1124533407511606418881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082E2AtanDown ^ 2)) = N3.frac (-1124533407511606418881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1124533407511606418881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082E2AtanH3 = N3.frac (144584061998713899266214108665290894396060983563455) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6f36e394de728c5e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082E2AtanH4 = N3.frac (13288063215093316463998007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ed71a24010307a40
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1124533407511606418881 : Int) * (13288063215093316463998007 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-14942871006498519421527110517303507125191170167 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082E2AtanDown ^ 2)) * q11EdgeS001G024082E2AtanH4) = N3.frac (-14942871006498519421527110517303507125191170167) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-14942871006498519421527110517303507125191170167 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144584061998713899266214108665290894396060983563455 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G024082E2AtanDown ^ 2)) * q11EdgeS001G024082E2AtanH4)) = N3.frac (144584061998713899266214108665290894396060983563455) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144584061998713899266214108665290894396060983563455 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144584061998713899266214108665290894396060983563455 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G024082E2AtanDown ^ 2)) * q11EdgeS001G024082E2AtanH4)) = q11EdgeS001G024082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082E2AtanDown ^ 2) 3 2 q11EdgeS001G024082E2AtanH4 q11EdgeS001G024082E2AtanH3 q11EdgeS001G024082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3d6093f6d047930f : q11EdgeS001G024082E2AtanH2 = N3.frac (1223612067851863924876492562770641954638795707882951491163700243421917535493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G024082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082E2AtanH2_exact : hsum (-q11EdgeS001G024082E2AtanDown ^ 2) 2 4 = q11EdgeS001G024082E2AtanH2 := by
  have hBridge1 : q11EdgeS001G024082E2AtanDown = N3.frac (33534063391) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33534063391 : Int) * (33534063391 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1124533407511606418881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082E2AtanDown * q11EdgeS001G024082E2AtanDown) = N3.frac (1124533407511606418881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082E2AtanDown ^ 2) = (q11EdgeS001G024082E2AtanDown * q11EdgeS001G024082E2AtanDown) := pow_two q11EdgeS001G024082E2AtanDown
  have hBridge8 : (q11EdgeS001G024082E2AtanDown ^ 2) = N3.frac (1124533407511606418881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082E2AtanDown ^ 2)) = N3.frac (-1124533407511606418881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1124533407511606418881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082E2AtanH2 = N3.frac (1223612067851863924876492562770641954638795707882951491163700243421917535493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3d6093f6d047930f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082E2AtanH3 = N3.frac (144584061998713899266214108665290894396060983563455) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6f36e394de728c5e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1124533407511606418881 : Int) * (144584061998713899266214108665290894396060983563455 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-162589607911283104946521048840115365930126530370489362914570814773593855 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082E2AtanDown ^ 2)) * q11EdgeS001G024082E2AtanH3) = N3.frac (-162589607911283104946521048840115365930126530370489362914570814773593855) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-162589607911283104946521048840115365930126530370489362914570814773593855 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223612067851863924876492562770641954638795707882951491163700243421917535493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G024082E2AtanDown ^ 2)) * q11EdgeS001G024082E2AtanH3)) = N3.frac (1223612067851863924876492562770641954638795707882951491163700243421917535493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223612067851863924876492562770641954638795707882951491163700243421917535493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223612067851863924876492562770641954638795707882951491163700243421917535493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G024082E2AtanDown ^ 2)) * q11EdgeS001G024082E2AtanH3)) = q11EdgeS001G024082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082E2AtanDown ^ 2) 2 3 q11EdgeS001G024082E2AtanH3 q11EdgeS001G024082E2AtanH2 q11EdgeS001G024082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_158185e2d23a6209 : q11EdgeS001G024082E2AtanH1 = N3.frac (2465689033840517365667375049101003085439037700696397148773278460610894905415100813354390539468901947) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G024082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082E2AtanH1_exact : hsum (-q11EdgeS001G024082E2AtanDown ^ 2) 1 5 = q11EdgeS001G024082E2AtanH1 := by
  have hBridge1 : q11EdgeS001G024082E2AtanDown = N3.frac (33534063391) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33534063391 : Int) * (33534063391 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1124533407511606418881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082E2AtanDown * q11EdgeS001G024082E2AtanDown) = N3.frac (1124533407511606418881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082E2AtanDown ^ 2) = (q11EdgeS001G024082E2AtanDown * q11EdgeS001G024082E2AtanDown) := pow_two q11EdgeS001G024082E2AtanDown
  have hBridge8 : (q11EdgeS001G024082E2AtanDown ^ 2) = N3.frac (1124533407511606418881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082E2AtanDown ^ 2)) = N3.frac (-1124533407511606418881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1124533407511606418881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082E2AtanH1 = N3.frac (2465689033840517365667375049101003085439037700696397148773278460610894905415100813354390539468901947) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_158185e2d23a6209
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082E2AtanH2 = N3.frac (1223612067851863924876492562770641954638795707882951491163700243421917535493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3d6093f6d047930f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1124533407511606418881 : Int) * (1223612067851863924876492562770641954638795707882951491163700243421917535493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1375992648133779498875021524829606927086022625536800515554596423768877861539021922130670942843333 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082E2AtanDown ^ 2)) * q11EdgeS001G024082E2AtanH2) = N3.frac (-1375992648133779498875021524829606927086022625536800515554596423768877861539021922130670942843333) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1375992648133779498875021524829606927086022625536800515554596423768877861539021922130670942843333 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465689033840517365667375049101003085439037700696397148773278460610894905415100813354390539468901947 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G024082E2AtanDown ^ 2)) * q11EdgeS001G024082E2AtanH2)) = N3.frac (2465689033840517365667375049101003085439037700696397148773278460610894905415100813354390539468901947) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465689033840517365667375049101003085439037700696397148773278460610894905415100813354390539468901947 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465689033840517365667375049101003085439037700696397148773278460610894905415100813354390539468901947 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G024082E2AtanDown ^ 2)) * q11EdgeS001G024082E2AtanH2)) = q11EdgeS001G024082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082E2AtanDown ^ 2) 1 4 q11EdgeS001G024082E2AtanH2 q11EdgeS001G024082E2AtanH1 q11EdgeS001G024082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_533c2907b2089acf : q11EdgeS001G024082E2AtanH0 = N3.frac (8944723077880049585533226032986194423538158203269887508446207537650370689363630400966699198282020223523359656843800066086533) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G024082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082E2AtanH0_exact : hsum (-q11EdgeS001G024082E2AtanDown ^ 2) 0 6 = q11EdgeS001G024082E2AtanH0 := by
  have hBridge1 : q11EdgeS001G024082E2AtanDown = N3.frac (33534063391) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33534063391 : Int) * (33534063391 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1124533407511606418881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G024082E2AtanDown * q11EdgeS001G024082E2AtanDown) = N3.frac (1124533407511606418881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082E2AtanDown ^ 2) = (q11EdgeS001G024082E2AtanDown * q11EdgeS001G024082E2AtanDown) := pow_two q11EdgeS001G024082E2AtanDown
  have hBridge8 : (q11EdgeS001G024082E2AtanDown ^ 2) = N3.frac (1124533407511606418881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082E2AtanDown ^ 2)) = N3.frac (-1124533407511606418881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1124533407511606418881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082E2AtanH0 = N3.frac (8944723077880049585533226032986194423538158203269887508446207537650370689363630400966699198282020223523359656843800066086533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_533c2907b2089acf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082E2AtanH1 = N3.frac (2465689033840517365667375049101003085439037700696397148773278460610894905415100813354390539468901947) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_158185e2d23a6209
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1124533407511606418881 : Int) * (2465689033840517365667375049101003085439037700696397148773278460610894905415100813354390539468901947 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-2772749691088677624533898004241721014272368883371963512027132762973320924724338425021950833657362402044834041769998461307 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082E2AtanDown ^ 2)) * q11EdgeS001G024082E2AtanH1) = N3.frac (-2772749691088677624533898004241721014272368883371963512027132762973320924724338425021950833657362402044834041769998461307) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-2772749691088677624533898004241721014272368883371963512027132762973320924724338425021950833657362402044834041769998461307 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8944723077880049585533226032986194423538158203269887508446207537650370689363630400966699198282020223523359656843800066086533 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G024082E2AtanDown ^ 2)) * q11EdgeS001G024082E2AtanH1)) = N3.frac (8944723077880049585533226032986194423538158203269887508446207537650370689363630400966699198282020223523359656843800066086533) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8944723077880049585533226032986194423538158203269887508446207537650370689363630400966699198282020223523359656843800066086533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8944723077880049585533226032986194423538158203269887508446207537650370689363630400966699198282020223523359656843800066086533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G024082E2AtanDown ^ 2)) * q11EdgeS001G024082E2AtanH1)) = q11EdgeS001G024082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082E2AtanDown ^ 2) 0 5 q11EdgeS001G024082E2AtanH1 q11EdgeS001G024082E2AtanH0 q11EdgeS001G024082E2AtanH1_exact hBridge33
theorem q11EdgeS001G024082E2AtanP0_exact : (q11EdgeS001G024082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G024082E2AtanP0 := by
  have hBridge1 : q11EdgeS001G024082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G024082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cfd22722d0657396 : q11EdgeS001G024082E2AtanP1 = N3.frac (1124533407511606418881) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G024082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082E2AtanP1_exact : (q11EdgeS001G024082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G024082E2AtanP1 := by
  have hBridge1 : q11EdgeS001G024082E2AtanP1 = N3.frac (1124533407511606418881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cfd22722d0657396
  have hBridge2 : q11EdgeS001G024082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G024082E2AtanDown = N3.frac (33534063391) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33534063391 : Int) * (33534063391 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1124533407511606418881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G024082E2AtanDown * q11EdgeS001G024082E2AtanDown) = N3.frac (1124533407511606418881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082E2AtanDown ^ 2) = (q11EdgeS001G024082E2AtanDown * q11EdgeS001G024082E2AtanDown) := pow_two q11EdgeS001G024082E2AtanDown
  have hBridge10 : (q11EdgeS001G024082E2AtanDown ^ 2) = N3.frac (1124533407511606418881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1124533407511606418881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1124533407511606418881 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082E2AtanP0 * (q11EdgeS001G024082E2AtanDown ^ 2)) = N3.frac (1124533407511606418881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1124533407511606418881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1124533407511606418881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082E2AtanP0 * (q11EdgeS001G024082E2AtanDown ^ 2)) = q11EdgeS001G024082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082E2AtanDown ^ 2) 0 q11EdgeS001G024082E2AtanP0 q11EdgeS001G024082E2AtanP1 q11EdgeS001G024082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9abaf9333fdb505b : q11EdgeS001G024082E2AtanP2 = N3.frac (1264575384609664667796381242974241233292161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G024082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082E2AtanP2_exact : (q11EdgeS001G024082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G024082E2AtanP2 := by
  have hBridge1 : q11EdgeS001G024082E2AtanP2 = N3.frac (1264575384609664667796381242974241233292161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9abaf9333fdb505b
  have hBridge2 : q11EdgeS001G024082E2AtanP1 = N3.frac (1124533407511606418881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cfd22722d0657396
  have hBridge3 : q11EdgeS001G024082E2AtanDown = N3.frac (33534063391) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33534063391 : Int) * (33534063391 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1124533407511606418881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G024082E2AtanDown * q11EdgeS001G024082E2AtanDown) = N3.frac (1124533407511606418881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082E2AtanDown ^ 2) = (q11EdgeS001G024082E2AtanDown * q11EdgeS001G024082E2AtanDown) := pow_two q11EdgeS001G024082E2AtanDown
  have hBridge10 : (q11EdgeS001G024082E2AtanDown ^ 2) = N3.frac (1124533407511606418881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1124533407511606418881 : Int) * (1124533407511606418881 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1264575384609664667796381242974241233292161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082E2AtanP1 * (q11EdgeS001G024082E2AtanDown ^ 2)) = N3.frac (1264575384609664667796381242974241233292161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1264575384609664667796381242974241233292161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1264575384609664667796381242974241233292161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082E2AtanP1 * (q11EdgeS001G024082E2AtanDown ^ 2)) = q11EdgeS001G024082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082E2AtanDown ^ 2) 1 q11EdgeS001G024082E2AtanP1 q11EdgeS001G024082E2AtanP2 q11EdgeS001G024082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7f859aac6103896a : q11EdgeS001G024082E2AtanP3 = N3.frac (1422057266310406457929801564146299440722966734415338363219691841) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G024082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082E2AtanP3_exact : (q11EdgeS001G024082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G024082E2AtanP3 := by
  have hBridge1 : q11EdgeS001G024082E2AtanP3 = N3.frac (1422057266310406457929801564146299440722966734415338363219691841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7f859aac6103896a
  have hBridge2 : q11EdgeS001G024082E2AtanP2 = N3.frac (1264575384609664667796381242974241233292161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9abaf9333fdb505b
  have hBridge3 : q11EdgeS001G024082E2AtanDown = N3.frac (33534063391) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33534063391 : Int) * (33534063391 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1124533407511606418881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G024082E2AtanDown * q11EdgeS001G024082E2AtanDown) = N3.frac (1124533407511606418881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082E2AtanDown ^ 2) = (q11EdgeS001G024082E2AtanDown * q11EdgeS001G024082E2AtanDown) := pow_two q11EdgeS001G024082E2AtanDown
  have hBridge10 : (q11EdgeS001G024082E2AtanDown ^ 2) = N3.frac (1124533407511606418881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1264575384609664667796381242974241233292161 : Int) * (1124533407511606418881 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1422057266310406457929801564146299440722966734415338363219691841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082E2AtanP2 * (q11EdgeS001G024082E2AtanDown ^ 2)) = N3.frac (1422057266310406457929801564146299440722966734415338363219691841) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1422057266310406457929801564146299440722966734415338363219691841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1422057266310406457929801564146299440722966734415338363219691841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082E2AtanP2 * (q11EdgeS001G024082E2AtanDown ^ 2)) = q11EdgeS001G024082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082E2AtanDown ^ 2) 2 q11EdgeS001G024082E2AtanP2 q11EdgeS001G024082E2AtanP3 q11EdgeS001G024082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_31aa907105bd52e6 : q11EdgeS001G024082E2AtanP4 = N3.frac (1599150903360681319151373495448368719638232987836314751253565832734554874834384049921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G024082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082E2AtanP4_exact : (q11EdgeS001G024082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G024082E2AtanP4 := by
  have hBridge1 : q11EdgeS001G024082E2AtanP4 = N3.frac (1599150903360681319151373495448368719638232987836314751253565832734554874834384049921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_31aa907105bd52e6
  have hBridge2 : q11EdgeS001G024082E2AtanP3 = N3.frac (1422057266310406457929801564146299440722966734415338363219691841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7f859aac6103896a
  have hBridge3 : q11EdgeS001G024082E2AtanDown = N3.frac (33534063391) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33534063391 : Int) * (33534063391 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1124533407511606418881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G024082E2AtanDown * q11EdgeS001G024082E2AtanDown) = N3.frac (1124533407511606418881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082E2AtanDown ^ 2) = (q11EdgeS001G024082E2AtanDown * q11EdgeS001G024082E2AtanDown) := pow_two q11EdgeS001G024082E2AtanDown
  have hBridge10 : (q11EdgeS001G024082E2AtanDown ^ 2) = N3.frac (1124533407511606418881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1422057266310406457929801564146299440722966734415338363219691841 : Int) * (1124533407511606418881 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1599150903360681319151373495448368719638232987836314751253565832734554874834384049921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082E2AtanP3 * (q11EdgeS001G024082E2AtanDown ^ 2)) = N3.frac (1599150903360681319151373495448368719638232987836314751253565832734554874834384049921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1599150903360681319151373495448368719638232987836314751253565832734554874834384049921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1599150903360681319151373495448368719638232987836314751253565832734554874834384049921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082E2AtanP3 * (q11EdgeS001G024082E2AtanDown ^ 2)) = q11EdgeS001G024082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082E2AtanDown ^ 2) 3 q11EdgeS001G024082E2AtanP3 q11EdgeS001G024082E2AtanP4 q11EdgeS001G024082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_813e1a1f75e70b55 : q11EdgeS001G024082E2AtanP5 = N3.frac (1798298614481450580585222663157362304845849223358736062309187729276972241292872719381720622592508340958401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G024082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082E2AtanP5_exact : (q11EdgeS001G024082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G024082E2AtanP5 := by
  have hBridge1 : q11EdgeS001G024082E2AtanP5 = N3.frac (1798298614481450580585222663157362304845849223358736062309187729276972241292872719381720622592508340958401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_813e1a1f75e70b55
  have hBridge2 : q11EdgeS001G024082E2AtanP4 = N3.frac (1599150903360681319151373495448368719638232987836314751253565832734554874834384049921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_31aa907105bd52e6
  have hBridge3 : q11EdgeS001G024082E2AtanDown = N3.frac (33534063391) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33534063391 : Int) * (33534063391 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1124533407511606418881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G024082E2AtanDown * q11EdgeS001G024082E2AtanDown) = N3.frac (1124533407511606418881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082E2AtanDown ^ 2) = (q11EdgeS001G024082E2AtanDown * q11EdgeS001G024082E2AtanDown) := pow_two q11EdgeS001G024082E2AtanDown
  have hBridge10 : (q11EdgeS001G024082E2AtanDown ^ 2) = N3.frac (1124533407511606418881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1599150903360681319151373495448368719638232987836314751253565832734554874834384049921 : Int) * (1124533407511606418881 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1798298614481450580585222663157362304845849223358736062309187729276972241292872719381720622592508340958401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082E2AtanP4 * (q11EdgeS001G024082E2AtanDown ^ 2)) = N3.frac (1798298614481450580585222663157362304845849223358736062309187729276972241292872719381720622592508340958401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1798298614481450580585222663157362304845849223358736062309187729276972241292872719381720622592508340958401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1798298614481450580585222663157362304845849223358736062309187729276972241292872719381720622592508340958401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082E2AtanP4 * (q11EdgeS001G024082E2AtanDown ^ 2)) = q11EdgeS001G024082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082E2AtanDown ^ 2) 4 q11EdgeS001G024082E2AtanP4 q11EdgeS001G024082E2AtanP5 q11EdgeS001G024082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_beca9ed277b0d86d : q11EdgeS001G024082E2AtanP6 = N3.frac (2022246868666226273921147433589346081727615302303948601262153216230902054704840131689972070717936705510447256259057071001969281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G024082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082E2AtanP6_exact : (q11EdgeS001G024082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G024082E2AtanP6 := by
  have hBridge1 : q11EdgeS001G024082E2AtanP6 = N3.frac (2022246868666226273921147433589346081727615302303948601262153216230902054704840131689972070717936705510447256259057071001969281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_beca9ed277b0d86d
  have hBridge2 : q11EdgeS001G024082E2AtanP5 = N3.frac (1798298614481450580585222663157362304845849223358736062309187729276972241292872719381720622592508340958401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_813e1a1f75e70b55
  have hBridge3 : q11EdgeS001G024082E2AtanDown = N3.frac (33534063391) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33534063391 : Int) * (33534063391 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1124533407511606418881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G024082E2AtanDown * q11EdgeS001G024082E2AtanDown) = N3.frac (1124533407511606418881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082E2AtanDown ^ 2) = (q11EdgeS001G024082E2AtanDown * q11EdgeS001G024082E2AtanDown) := pow_two q11EdgeS001G024082E2AtanDown
  have hBridge10 : (q11EdgeS001G024082E2AtanDown ^ 2) = N3.frac (1124533407511606418881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1798298614481450580585222663157362304845849223358736062309187729276972241292872719381720622592508340958401 : Int) * (1124533407511606418881 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2022246868666226273921147433589346081727615302303948601262153216230902054704840131689972070717936705510447256259057071001969281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082E2AtanP5 * (q11EdgeS001G024082E2AtanDown ^ 2)) = N3.frac (2022246868666226273921147433589346081727615302303948601262153216230902054704840131689972070717936705510447256259057071001969281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2022246868666226273921147433589346081727615302303948601262153216230902054704840131689972070717936705510447256259057071001969281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2022246868666226273921147433589346081727615302303948601262153216230902054704840131689972070717936705510447256259057071001969281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082E2AtanP5 * (q11EdgeS001G024082E2AtanDown ^ 2)) = q11EdgeS001G024082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082E2AtanDown ^ 2) 5 q11EdgeS001G024082E2AtanP5 q11EdgeS001G024082E2AtanP6 q11EdgeS001G024082E2AtanP5_exact hBridge19
def q11EdgeS001G024082E2AtanSeries : QI := ⟨((4714070639513975020363596677583155716693960539802065000838659897209967217711154950832459867029321781374938667700560891179549554349913035775107300934525371267049 : Rat) / (45045 * 2 ^ 520)), ((4714070639654594184282532639620443834498614629086464316751560358815483071315692462743930494585039883067776981394285828129672664196020452304067944227525846910999 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G024082E2AtanShifted : QI := ⟨((4061776255875426364906614497993342077653126191334491162851520086275916458643244386611051697379038455872790034930118532955056475089306544124149188426019988892243265314497034649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4061776255888836853438505440818456464442067938120515320698428863007452469935769784715765463501080684434258065164199816274441567080038419713447704055068118151780713921405191783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS001G024082E2AtanPositive : QI := ⟨((19099596722571660076534463187046941992487364875811411237189353463665164684248931867892840484198806667052418760833653278135787648379693675693656067923546825991704205810740820377 : Rat) / (4295825958251953125 * 2 ^ 520)), ((19099596722585070565140079069838397234543678687544234996942061560878705622262594695835499423750373178276245241722144737834603585713688522982259679213149659016285246180280698471 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS001G024082E2AtanValue : QI := ⟨((712114133015 : Rat) / 549755813888), ((89014266627 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_e75f923ff9fee8fc : q11EdgeS001G024082E2AtanSeries.lo = N3.frac (4714070639513975020363596677583155716693960539802065000838659897209967217711154950832459867029321781374938667700560891179549554349913035775107300934525371267049) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G024082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9e98929c2372e428 : q11EdgeS001G024082E2AtanSeries.hi = N3.frac (4714070639654594184282532639620443834498614629086464316751560358815483071315692462743930494585039883067776981394285828129672664196020452304067944227525846910999) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G024082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082E2AtanSeries_exact : atser q11EdgeS001G024082E2AtanRatio = q11EdgeS001G024082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G024082E2AtanRatio q11EdgeS001G024082E2AtanDown q11EdgeS001G024082E2AtanUp q11EdgeS001G024082E2AtanH0 q11EdgeS001G024082E2AtanP6 q11EdgeS001G024082E2AtanSeries
    q11EdgeS001G024082E2AtanDown_exact q11EdgeS001G024082E2AtanUp_exact q11EdgeS001G024082E2AtanH0_exact q11EdgeS001G024082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082E2AtanDown = N3.frac (33534063391) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G024082E2AtanUp = N3.frac (1047939481) (34359738368) := rfl
  have hBridge6 : q11EdgeS001G024082E2AtanH0 = N3.frac (8944723077880049585533226032986194423538158203269887508446207537650370689363630400966699198282020223523359656843800066086533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_533c2907b2089acf
  have hBridge7 : q11EdgeS001G024082E2AtanP6 = N3.frac (2022246868666226273921147433589346081727615302303948601262153216230902054704840131689972070717936705510447256259057071001969281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_beca9ed277b0d86d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (33534063391 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33534063391 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G024082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (33534063391 : Int) * (8944723077880049585533226032986194423538158203269887508446207537650370689363630400966699198282020223523359656843800066086533 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (299952910708570212695494478326890500826779299695839071189674171481109549891768351315912038595218144471176332101891998401475786913413403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G024082E2AtanDown * q11EdgeS001G024082E2AtanH0) = N3.frac (299952910708570212695494478326890500826779299695839071189674171481109549891768351315912038595218144471176332101891998401475786913413403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (33534063391 : Int) * (2022246868666226273921147433589346081727615302303948601262153216230902054704840131689972070717936705510447256259057071001969281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (67814154686104483490421488173442094166891318342722240744330828562241599595584258770612311378474824363313037304153241336866825754888691871 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G024082E2AtanDown * q11EdgeS001G024082E2AtanP6) = N3.frac (67814154686104483490421488173442094166891318342722240744330828562241599595584258770612311378474824363313037304153241336866825754888691871) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (67814154686104483490421488173442094166891318342722240744330828562241599595584258770612311378474824363313037304153241336866825754888691871 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (67814154686104483490421488173442094166891318342722240744330828562241599595584258770612311378474824363313037304153241336866825754888691871 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G024082E2AtanDown * q11EdgeS001G024082E2AtanP6) / (13 : Rat)) = N3.frac (67814154686104483490421488173442094166891318342722240744330828562241599595584258770612311378474824363313037304153241336866825754888691871) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((299952910708570212695494478326890500826779299695839071189674171481109549891768351315912038595218144471176332101891998401475786913413403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (67814154686104483490421488173442094166891318342722240744330828562241599595584258770612311378474824363313037304153241336866825754888691871 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4714070639513975020363596677583155716693960539802065000838659897209967217711154950832459867029321781374938667700560891179549554349913035775107300934525371267049 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G024082E2AtanDown * q11EdgeS001G024082E2AtanH0) - ((q11EdgeS001G024082E2AtanDown * q11EdgeS001G024082E2AtanP6) / (13 : Rat))) = N3.frac (4714070639513975020363596677583155716693960539802065000838659897209967217711154950832459867029321781374938667700560891179549554349913035775107300934525371267049) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((299952910708570212695494478326890500826779299695839071189674171481109549891768351315912038595218144471176332101891998401475786913413403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (67814154686104483490421488173442094166891318342722240744330828562241599595584258770612311378474824363313037304153241336866825754888691871 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4714070639513975020833548769557859787282581452844018713415216733325032346069367592768794152226720694655281985553391424017308902867694998239594403415904005933079 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G024082E2AtanDown * q11EdgeS001G024082E2AtanH0) + ((q11EdgeS001G024082E2AtanDown * q11EdgeS001G024082E2AtanP6) / (13 : Rat))) = N3.frac (4714070639513975020833548769557859787282581452844018713415216733325032346069367592768794152226720694655281985553391424017308902867694998239594403415904005933079) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1047939481 : Int) * 1099511627776 - (33534063391 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G024082E2AtanUp - q11EdgeS001G024082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((4714070639513975020833548769557859787282581452844018713415216733325032346069367592768794152226720694655281985553391424017308902867694998239594403415904005933079 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4714070639654594184282532639620443834498614629086464316751560358815483071315692462743930494585039883067776981394285828129672664196020452304067944227525846910999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G024082E2AtanDown * q11EdgeS001G024082E2AtanH0) + ((q11EdgeS001G024082E2AtanDown * q11EdgeS001G024082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G024082E2AtanUp - q11EdgeS001G024082E2AtanDown)) = N3.frac (4714070639654594184282532639620443834498614629086464316751560358815483071315692462743930494585039883067776981394285828129672664196020452304067944227525846910999) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G024082E2AtanSeries.lo = N3.frac (4714070639513975020363596677583155716693960539802065000838659897209967217711154950832459867029321781374938667700560891179549554349913035775107300934525371267049) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e75f923ff9fee8fc
  have hBridge52 : q11EdgeS001G024082E2AtanSeries.hi = N3.frac (4714070639654594184282532639620443834498614629086464316751560358815483071315692462743930494585039883067776981394285828129672664196020452304067944227525846910999) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e98929c2372e428
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (4714070639513975020363596677583155716693960539802065000838659897209967217711154950832459867029321781374938667700560891179549554349913035775107300934525371267049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4714070639513975020363596677583155716693960539802065000838659897209967217711154950832459867029321781374938667700560891179549554349913035775107300934525371267049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G024082E2AtanDown * q11EdgeS001G024082E2AtanH0) - ((q11EdgeS001G024082E2AtanDown * q11EdgeS001G024082E2AtanP6) / (13 : Rat))) = q11EdgeS001G024082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (4714070639654594184282532639620443834498614629086464316751560358815483071315692462743930494585039883067776981394285828129672664196020452304067944227525846910999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4714070639654594184282532639620443834498614629086464316751560358815483071315692462743930494585039883067776981394285828129672664196020452304067944227525846910999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G024082E2AtanDown * q11EdgeS001G024082E2AtanH0) + ((q11EdgeS001G024082E2AtanDown * q11EdgeS001G024082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G024082E2AtanUp - q11EdgeS001G024082E2AtanDown)) = q11EdgeS001G024082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6b20b097a995c454 : q11EdgeS001G024082E2AtanShifted.lo = N3.frac (4061776255875426364906614497993342077653126191334491162851520086275916458643244386611051697379038455872790034930118532955056475089306544124149188426019988892243265314497034649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G024082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d00be8c9b8594954 : q11EdgeS001G024082E2AtanShifted.hi = N3.frac (4061776255888836853438505440818456464442067938120515320698428863007452469935769784715765463501080684434258065164199816274441567080038419713447704055068118151780713921405191783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G024082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082E2AtanShifted_exact : atanS q11EdgeS001G024082E2AtanReduced = q11EdgeS001G024082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G024082E2AtanReduced q11EdgeS001G024082E2AtanRatio q11EdgeS001G024082E2AtanIndex q11EdgeS001G024082E2AtanSeries q11EdgeS001G024082E2AtanShifted
    q11EdgeS001G024082E2AtanIndex_exact q11EdgeS001G024082E2AtanRatio_exact q11EdgeS001G024082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS001G024082E2AtanSeries.lo = N3.frac (4714070639513975020363596677583155716693960539802065000838659897209967217711154950832459867029321781374938667700560891179549554349913035775107300934525371267049) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e75f923ff9fee8fc
  have hBridge9 : q11EdgeS001G024082E2AtanSeries.hi = N3.frac (4714070639654594184282532639620443834498614629086464316751560358815483071315692462743930494585039883067776981394285828129672664196020452304067944227525846910999) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e98929c2372e428
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4714070639513975020363596677583155716693960539802065000838659897209967217711154950832459867029321781374938667700560891179549554349913035775107300934525371267049 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4061776255875426364906614497993342077653126191334491162851520086275916458643244386611051697379038455872790034930118532955056475089306544124149188426019988892243265314497034649 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS001G024082E2AtanSeries.lo) = N3.frac (4061776255875426364906614497993342077653126191334491162851520086275916458643244386611051697379038455872790034930118532955056475089306544124149188426019988892243265314497034649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4714070639654594184282532639620443834498614629086464316751560358815483071315692462743930494585039883067776981394285828129672664196020452304067944227525846910999 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4061776255888836853438505440818456464442067938120515320698428863007452469935769784715765463501080684434258065164199816274441567080038419713447704055068118151780713921405191783 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS001G024082E2AtanSeries.hi) = N3.frac (4061776255888836853438505440818456464442067938120515320698428863007452469935769784715765463501080684434258065164199816274441567080038419713447704055068118151780713921405191783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS001G024082E2AtanShifted.lo = N3.frac (4061776255875426364906614497993342077653126191334491162851520086275916458643244386611051697379038455872790034930118532955056475089306544124149188426019988892243265314497034649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b20b097a995c454
  have hBridge21 : q11EdgeS001G024082E2AtanShifted.hi = N3.frac (4061776255888836853438505440818456464442067938120515320698428863007452469935769784715765463501080684434258065164199816274441567080038419713447704055068118151780713921405191783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d00be8c9b8594954
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4061776255875426364906614497993342077653126191334491162851520086275916458643244386611051697379038455872790034930118532955056475089306544124149188426019988892243265314497034649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4061776255875426364906614497993342077653126191334491162851520086275916458643244386611051697379038455872790034930118532955056475089306544124149188426019988892243265314497034649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS001G024082E2AtanSeries.lo) = q11EdgeS001G024082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4061776255888836853438505440818456464442067938120515320698428863007452469935769784715765463501080684434258065164199816274441567080038419713447704055068118151780713921405191783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4061776255888836853438505440818456464442067938120515320698428863007452469935769784715765463501080684434258065164199816274441567080038419713447704055068118151780713921405191783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS001G024082E2AtanSeries.hi) = q11EdgeS001G024082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS001G024082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_b4781e8910f0c116 : q11EdgeS001G024082E2AtanPositive.lo = N3.frac (19099596722571660076534463187046941992487364875811411237189353463665164684248931867892840484198806667052418760833653278135787648379693675693656067923546825991704205810740820377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G024082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_23df0f08c447ebaa : q11EdgeS001G024082E2AtanPositive.hi = N3.frac (19099596722585070565140079069838397234543678687544234996942061560878705622262594695835499423750373178276245241722144737834603585713688522982259679213149659016285246180280698471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G024082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082E2AtanPositive_exact : atanP q11EdgeS001G024082E2AtanMagnitude = q11EdgeS001G024082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G024082E2AtanMagnitude q11EdgeS001G024082E2AtanReduced q11EdgeS001G024082E2AtanShifted q11EdgeS001G024082E2AtanPositive
    q11EdgeS001G024082E2AtanReduced_exact q11EdgeS001G024082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082E2AtanMagnitude = N3.frac (501411339288630750929) (141726033275000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (141726033275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141726033274999999999 rfl
  have hInt7 : (1 : Int) * 141726033275000000000 < (501411339288630750929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 359685306013630750928 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G024082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G024082E2AtanShifted.lo = N3.frac (4061776255875426364906614497993342077653126191334491162851520086275916458643244386611051697379038455872790034930118532955056475089306544124149188426019988892243265314497034649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b20b097a995c454
  have hBridge24 : q11EdgeS001G024082E2AtanShifted.hi = N3.frac (4061776255888836853438505440818456464442067938120515320698428863007452469935769784715765463501080684434258065164199816274441567080038419713447704055068118151780713921405191783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d00be8c9b8594954
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4061776255888836853438505440818456464442067938120515320698428863007452469935769784715765463501080684434258065164199816274441567080038419713447704055068118151780713921405191783 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19099596722571660076534463187046941992487364875811411237189353463665164684248931867892840484198806667052418760833653278135787648379693675693656067923546825991704205810740820377 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G024082E2AtanShifted.hi) = N3.frac (19099596722571660076534463187046941992487364875811411237189353463665164684248931867892840484198806667052418760833653278135787648379693675693656067923546825991704205810740820377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4061776255875426364906614497993342077653126191334491162851520086275916458643244386611051697379038455872790034930118532955056475089306544124149188426019988892243265314497034649 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19099596722585070565140079069838397234543678687544234996942061560878705622262594695835499423750373178276245241722144737834603585713688522982259679213149659016285246180280698471 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G024082E2AtanShifted.lo) = N3.frac (19099596722585070565140079069838397234543678687544234996942061560878705622262594695835499423750373178276245241722144737834603585713688522982259679213149659016285246180280698471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G024082E2AtanPositive.lo = N3.frac (19099596722571660076534463187046941992487364875811411237189353463665164684248931867892840484198806667052418760833653278135787648379693675693656067923546825991704205810740820377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b4781e8910f0c116
  have hBridge46 : q11EdgeS001G024082E2AtanPositive.hi = N3.frac (19099596722585070565140079069838397234543678687544234996942061560878705622262594695835499423750373178276245241722144737834603585713688522982259679213149659016285246180280698471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_23df0f08c447ebaa
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (19099596722571660076534463187046941992487364875811411237189353463665164684248931867892840484198806667052418760833653278135787648379693675693656067923546825991704205810740820377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19099596722571660076534463187046941992487364875811411237189353463665164684248931867892840484198806667052418760833653278135787648379693675693656067923546825991704205810740820377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G024082E2AtanShifted.hi) = q11EdgeS001G024082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (19099596722585070565140079069838397234543678687544234996942061560878705622262594695835499423750373178276245241722144737834603585713688522982259679213149659016285246180280698471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19099596722585070565140079069838397234543678687544234996942061560878705622262594695835499423750373178276245241722144737834603585713688522982259679213149659016285246180280698471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G024082E2AtanShifted.lo) = q11EdgeS001G024082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G024082E2AtanValue_exact : atanI q11EdgeS001G024082E2AtanArgument = q11EdgeS001G024082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G024082E2AtanArgument q11EdgeS001G024082E2AtanMagnitude q11EdgeS001G024082E2AtanPositive q11EdgeS001G024082E2AtanValue
    q11EdgeS001G024082E2AtanMagnitude_exact q11EdgeS001G024082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082E2AtanArgument = N3.frac (501411339288630750929) (141726033275000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (141726033275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141726033274999999999 rfl
  have hInt7 : (0 : Int) * 141726033275000000000 ≤ (501411339288630750929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 501411339288630750929 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G024082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G024082E2AtanPositive.lo = N3.frac (19099596722571660076534463187046941992487364875811411237189353463665164684248931867892840484198806667052418760833653278135787648379693675693656067923546825991704205810740820377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b4781e8910f0c116
  have hBridge10 : q11EdgeS001G024082E2AtanPositive.hi = N3.frac (19099596722585070565140079069838397234543678687544234996942061560878705622262594695835499423750373178276245241722144737834603585713688522982259679213149659016285246180280698471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_23df0f08c447ebaa
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1424228266030 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (19099596722571660076534463187046941992487364875811411237189353463665164684248931867892840484198806667052418760833653278135787648379693675693656067923546825991704205810740820377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14424079277658740944143704644661395468624737805249044486021242657852645258103606748157070234874975335706485482626558314811480016514984468085132498375519043272957197164899991552 rfl
  have hInt13 : (19099596722571660076534463187046941992487364875811411237189353463665164684248931867892840484198806667052418760833653278135787648379693675693656067923546825991704205810740820377 : Int) * 1099511627776 < ((1424228266030 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 320908715609430109330708344698524912535126291151940858206243309736389427801249784314619896007059940179683586026036025049539115595956284923585854150825148727042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS001G024082E2AtanPositive.lo) = N3.frac (1424228266030) 1099511627776 := root129_rdn_cert (1424228266030 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1424228266032 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (19099596722585070565140079069838397234543678687544234996942061560878705622262594695835499423750373178276245241722144737834603585713688522982259679213149659016285246180280698471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14424079440422789673701471592487167684093133003476494333229803314479942651455098031626262350431767936899316012493377932862345207493140418139595629247403968413317128443444330495 rfl
  have hInt17 : (19099596722585070565140079069838397234543678687544234996942061560878705622262594695835499423750373178276245241722144737834603585713688522982259679213149659016285246180280698471 : Int) * 1099511627776 ≤ (1424228266032 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 320908552845381379772941396872752697066731092924491010997682653109092034449758500845427780450267338986853056159216406998673924617800334869122723278940223586682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS001G024082E2AtanPositive.hi) = N3.frac (1424228266032) 1099511627776 := root129_rup_cert (1424228266032 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G024082E2AtanValue.lo = N3.frac (712114133015) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G024082E2AtanValue.hi = N3.frac (89014266627) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1424228266030 : Int) * 549755813888 = (712114133015 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G024082E2AtanPositive.lo) = q11EdgeS001G024082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1424228266032 : Int) * 68719476736 = (89014266627 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G024082E2AtanPositive.hi) = q11EdgeS001G024082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G024082E2 : EV := ⟨⟨((-41559315495 : Rat) / 68719476736), ((-664949047695 : Rat) / 1099511627776)⟩, ⟨((-482404803371 : Rat) / 549755813888), ((-964809606183 : Rat) / 1099511627776)⟩, ⟨((712114133015 : Rat) / 549755813888), ((89014266627 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS001G024082E2AtU_exact : edge q11EdgeS001G024082E2U q11EdgeS001G024082Y = q11EdgeS001G024082E2 := by
  refine q11Edge082_exact q11EdgeS001G024082E2U q11EdgeS001G024082Y q11EdgeS001G024082E2LogArgument q11EdgeS001G024082E2AtanArgument q11EdgeS001G024082E2LogValue q11EdgeS001G024082E2AtanValue q11EdgeS001G024082E2
    q11EdgeS001G024082E2LogArgument_exact q11EdgeS001G024082E2AtanArgument_exact q11EdgeS001G024082E2LogValue_exact q11EdgeS001G024082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082E2U = N3.frac (501411339288630750929) (1253064208311491605000) := rfl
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
  have hInt18 : (0 : Int) * 1253064208311491605000 ≤ (501411339288630750929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 501411339288630750929 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G024082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250612841662298321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250612841662298320 rfl
  have hInt22 : (0 : Int) * 250612841662298321 ≤ (28345206655000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28345206655000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G024082E2LogValue.lo = N3.frac (-482404803371) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G024082E2LogValue.hi = N3.frac (-964809606183) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-482404803371 : Int) * (549755813888 : Int) = (-482404803371 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082E2LogValue.lo) = N3.frac (-482404803371) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-964809606183 : Int) * (1099511627776 : Int) = (-964809606183 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082E2LogValue.hi) = N3.frac (-964809606183) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G024082E2AtanValue.lo = N3.frac (712114133015) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G024082E2AtanValue.hi = N3.frac (89014266627) (68719476736) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-482404803371 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-1032160617259 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082E2LogValue.lo) - (1 : Rat)) = N3.frac (-1032160617259) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (688879333694206441530054410240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (501411339288630750929 : Int) * (-1032160617259 : Int) * (688879333694206441530054410240000 : Int) = (-517537037460814993839805327683611 : Int) * 1253064208311491605000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G024082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082E2LogValue.lo) - (1 : Rat))) = N3.frac (-517537037460814993839805327683611) (688879333694206441530054410240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2152747917794395129781420032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (28345206655000000 : Int) * (712114133015 : Int) * (2152747917794395129781420032 : Int) = (315390972847755206481640625 : Int) * 250612841662298321 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G024082Y * q11EdgeS001G024082E2AtanValue.lo) = N3.frac (315390972847755206481640625) (2152747917794395129781420032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (688879333694206441530054410240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2152747917794395129781420032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (688879333694206441530054410240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-517537037460814993839805327683611 : Int) * 2152747917794395129781420032 + (315390972847755206481640625 : Int) * 688879333694206441530054410240000) * (688879333694206441530054410240000 : Int) = (-416611926149533327765680327683611 : Int) * 688879333694206441530054410240000 * 2152747917794395129781420032 := rfl
  have hBridge57 : ((q11EdgeS001G024082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082E2AtanValue.lo)) = N3.frac (-416611926149533327765680327683611) (688879333694206441530054410240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-964809606183 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2064321233959 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082E2LogValue.hi) - (1 : Rat)) = N3.frac (-2064321233959) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1377758667388412883060108820480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (501411339288630750929 : Int) * (-2064321233959 : Int) * (1377758667388412883060108820480000 : Int) = (-1035074074641341049017266065597911 : Int) * 1253064208311491605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G024082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082E2LogValue.hi) - (1 : Rat))) = N3.frac (-1035074074641341049017266065597911) (1377758667388412883060108820480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (269093489724299391222677504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (28345206655000000 : Int) * (89014266627 : Int) * (269093489724299391222677504 : Int) = (39423871606024762541953125 : Int) * 250612841662298321 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS001G024082Y * q11EdgeS001G024082E2AtanValue.hi) = N3.frac (39423871606024762541953125) (269093489724299391222677504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1377758667388412883060108820480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (269093489724299391222677504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1377758667388412883060108820480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1035074074641341049017266065597911 : Int) * 269093489724299391222677504 + (39423871606024762541953125 : Int) * 1377758667388412883060108820480000) * (1377758667388412883060108820480000 : Int) = (-833223852018494264802466065597911 : Int) * 1377758667388412883060108820480000 * 269093489724299391222677504 := rfl
  have hBridge77 : ((q11EdgeS001G024082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082E2AtanValue.hi)) = N3.frac (-833223852018494264802466065597911) (1377758667388412883060108820480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (688879333694206441530054410240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-664949047920 : Int) * 688879333694206441530054410240000 ≤ (-416611926149533327765680327683611 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 158460520935513955416892573220864 rfl
  have hInt80 : (-416611926149533327765680327683611 : Int) * 1099511627776 < ((-664949047920 : Int)+1) * 688879333694206441530054410240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 530418812758692486113161837019135 rfl
  have hBridge81 : (rdn ((q11EdgeS001G024082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082E2AtanValue.lo))) = N3.frac (-664949047920) 1099511627776 := root129_rdn_cert (-664949047920 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1377758667388412883060108820480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-664949047695 : Int)-1) * 1377758667388412883060108820480000 < (-833223852018494264802466065597911 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 191585586197323619744303298904063 rfl
  have hInt84 : (-833223852018494264802466065597911 : Int) * 1099511627776 ≤ (-664949047695 : Int) * 1377758667388412883060108820480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1186173081191089263315805521575936 rfl
  have hBridge85 : (rup ((q11EdgeS001G024082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082E2AtanValue.hi))) = N3.frac (-664949047695) 1099511627776 := root129_rup_cert (-664949047695 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G024082E2.g.lo = N3.frac (-41559315495) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-664949047920 : Int) * 68719476736 = (-41559315495 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G024082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082E2AtanValue.lo))) = q11EdgeS001G024082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G024082E2.g.hi = N3.frac (-664949047695) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-664949047695 : Int) * 1099511627776 = (-664949047695 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G024082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082E2AtanValue.hi))) = q11EdgeS001G024082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G024082E2.l.lo = N3.frac (-482404803371) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-482404803371 : Int) * 549755813888 = (-482404803371 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082E2LogValue.lo) = q11EdgeS001G024082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G024082E2.l.hi = N3.frac (-964809606183) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-964809606183 : Int) * 1099511627776 = (-964809606183 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082E2LogValue.hi) = q11EdgeS001G024082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G024082E2.a.lo = N3.frac (712114133015) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (712114133015 : Int) * 549755813888 = (712114133015 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G024082E2AtanValue.lo = q11EdgeS001G024082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G024082E2.a.hi = N3.frac (89014266627) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (89014266627 : Int) * 68719476736 = (89014266627 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS001G024082E2AtanValue.hi = q11EdgeS001G024082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G024082E2_exact : edge (q11EdgeS001G024082X - 2) q11EdgeS001G024082Y = q11EdgeS001G024082E2 := by
  rw [q11EdgeS001G024082E2U_exact]
  exact q11EdgeS001G024082E2AtU_exact

end Li2Lean.P0.Q11Data
end
