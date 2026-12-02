/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G010.Coordinates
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
def q11EdgeS000G010082P05U : Rat := ((3828333763722435998773 : Rat) / 2500162150095165822500)
def q11EdgeS000G010082P05LogArgument : Rat := ((14658265234742340145371143717921142057505529 : Rat) / 6250810776768482474785293283772101506250000)
def q11EdgeS000G010082P05AtanArgument : Rat := ((3828333763722435998773 : Rat) / 46106705425000000000)
theorem q11EdgeS000G010082P05U_exact : q11EdgeS000G010082X - pinnedEdge 5 = q11EdgeS000G010082P05U := by
  have hBridge1 : q11EdgeS000G010082X = N3.frac (12031951290111412186921) (5000324300190331645000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2500162150095165822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031951290111412186921 : Int) * 32 - (28 : Int) * 5000324300190331645000) * (2500162150095165822500 : Int) = (3828333763722435998773 : Int) * 5000324300190331645000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G010082X - pinnedEdge 5) = N3.frac (3828333763722435998773) (2500162150095165822500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G010082P05U = N3.frac (3828333763722435998773) (2500162150095165822500) := rfl
  have hInt9 : (2500162150095165822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2500162150095165822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3828333763722435998773 : Int) * 2500162150095165822500 = (3828333763722435998773 : Int) * 2500162150095165822500 := rfl
  have hBridge12 : (q11EdgeS000G010082X - pinnedEdge 5) = q11EdgeS000G010082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G010082P05LogArgument_exact : q11EdgeS000G010082P05U ^ 2 + q11EdgeS000G010082Y ^ 2 = q11EdgeS000G010082P05LogArgument := by
  have hBridge1 : q11EdgeS000G010082P05U = N3.frac (3828333763722435998773) (2500162150095165822500) := rfl
  have hInt2 : (2500162150095165822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2500162150095165822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6250810776768482474785293283772101506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3828333763722435998773 : Int) * (3828333763722435998773 : Int) * (6250810776768482474785293283772101506250000 : Int) = (14656139406457192420940518717921142057505529 : Int) * 2500162150095165822500 * 2500162150095165822500 := rfl
  have hBridge6 : (q11EdgeS000G010082P05U * q11EdgeS000G010082P05U) = N3.frac (14656139406457192420940518717921142057505529) (6250810776768482474785293283772101506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P05U ^ 2) = (q11EdgeS000G010082P05U * q11EdgeS000G010082P05U) := pow_two q11EdgeS000G010082P05U
  have hBridge8 : (q11EdgeS000G010082P05U ^ 2) = N3.frac (14656139406457192420940518717921142057505529) (6250810776768482474785293283772101506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082Y = N3.frac (18442682170000000) (1000064860038066329) := rfl
  have hInt10 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000129724282957195965646925403536241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18442682170000000 : Int) * (18442682170000000 : Int) * (1000129724282957195965646925403536241 : Int) = (340132525623635908900000000000000 : Int) * 1000064860038066329 * 1000064860038066329 := rfl
  have hBridge14 : (q11EdgeS000G010082Y * q11EdgeS000G010082Y) = N3.frac (340132525623635908900000000000000) (1000129724282957195965646925403536241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G010082Y ^ 2) = (q11EdgeS000G010082Y * q11EdgeS000G010082Y) := pow_two q11EdgeS000G010082Y
  have hBridge16 : (q11EdgeS000G010082Y ^ 2) = N3.frac (340132525623635908900000000000000) (1000129724282957195965646925403536241) := hBridge15.trans hBridge14
  have hInt17 : (6250810776768482474785293283772101506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000129724282957195965646925403536241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6250810776768482474785293283772101506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((14656139406457192420940518717921142057505529 : Int) * 1000129724282957195965646925403536241 + (340132525623635908900000000000000 : Int) * 6250810776768482474785293283772101506250000) * (6250810776768482474785293283772101506250000 : Int) = (14658265234742340145371143717921142057505529 : Int) * 6250810776768482474785293283772101506250000 * 1000129724282957195965646925403536241 := rfl
  have hBridge21 : ((q11EdgeS000G010082P05U ^ 2) + (q11EdgeS000G010082Y ^ 2)) = N3.frac (14658265234742340145371143717921142057505529) (6250810776768482474785293283772101506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G010082P05LogArgument = N3.frac (14658265234742340145371143717921142057505529) (6250810776768482474785293283772101506250000) := rfl
  have hInt23 : (6250810776768482474785293283772101506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6250810776768482474785293283772101506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14658265234742340145371143717921142057505529 : Int) * 6250810776768482474785293283772101506250000 = (14658265234742340145371143717921142057505529 : Int) * 6250810776768482474785293283772101506250000 := rfl
  have hBridge26 : ((q11EdgeS000G010082P05U ^ 2) + (q11EdgeS000G010082Y ^ 2)) = q11EdgeS000G010082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G010082P05AtanArgument_exact : q11EdgeS000G010082P05U / q11EdgeS000G010082Y = q11EdgeS000G010082P05AtanArgument := by
  have hBridge1 : q11EdgeS000G010082P05U = N3.frac (3828333763722435998773) (2500162150095165822500) := rfl
  have hBridge2 : q11EdgeS000G010082Y = N3.frac (18442682170000000) (1000064860038066329) := rfl
  have hInt3 : (2500162150095165822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46106705425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18442682170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3828333763722435998773 : Int) * 1000064860038066329 * (46106705425000000000 : Int) = (3828333763722435998773 : Int) * 2500162150095165822500 * (18442682170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G010082P05U / q11EdgeS000G010082Y) = N3.frac (3828333763722435998773) (46106705425000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G010082P05AtanArgument = N3.frac (3828333763722435998773) (46106705425000000000) := rfl
  have hInt10 : (46106705425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (46106705425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3828333763722435998773 : Int) * 46106705425000000000 = (3828333763722435998773 : Int) * 46106705425000000000 := rfl
  have hBridge13 : (q11EdgeS000G010082P05U / q11EdgeS000G010082Y) = q11EdgeS000G010082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G010082P05LogK : Int := 1
def q11EdgeS000G010082P05LogDown : Rat := ((1289187406577 : Rat) / 1099511627776)
def q11EdgeS000G010082P05LogUp : Rat := ((644593703289 : Rat) / 549755813888)
def q11EdgeS000G010082P05LogY : Rat := ((189675778801 : Rat) / 2388699034353)
theorem q11EdgeS000G010082P05LogK_exact : logRed q11EdgeS000G010082P05LogArgument = q11EdgeS000G010082P05LogK := by
  have hBridge1 : q11EdgeS000G010082P05LogArgument = N3.frac (14658265234742340145371143717921142057505529) (6250810776768482474785293283772101506250000) := rfl
  have hInt2 : (6250810776768482474785293283772101506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2547128225367739832653456950184376937323431 : Int) * 14658265234742340145371143717921142057505529 + (5973062127092727022867257312442971208823559 : Int) * 6250810776768482474785293283772101506250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G010082P05LogArgument.num = (14658265234742340145371143717921142057505529 : Int) ∧ q11EdgeS000G010082P05LogArgument.den = (6250810776768482474785293283772101506250000 : Nat) := N3.canonical hInt2 (-2547128225367739832653456950184376937323431) (5973062127092727022867257312442971208823559) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14658265234742340145371143717921142057505529 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14658265234742340145371143717921142057505529 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14658265234742340145371143717921142057505529 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6250810776768482474785293283772101506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6250810776768482474785293283772101506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6250810776768482474785293283772101506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6250810776768482474785293283772101506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12501621553536964949570586567544203012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14658265234742340145371143717921142057505529 : Int) * 1 * (12501621553536964949570586567544203012500000 : Int) = (14658265234742340145371143717921142057505529 : Int) * 6250810776768482474785293283772101506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G010082P05LogArgument / pow2z (1 : Int)) = N3.frac (14658265234742340145371143717921142057505529) (12501621553536964949570586567544203012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12501621553536964949570586567544203012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12501621553536964949570586567544203012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14658265234742340145371143717921142057505529 : Int) * 3 ≤ (4 : Int) * 12501621553536964949570586567544203012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6031690509920839362168915116413385877483413 rfl
  have hBridge42 : (q11EdgeS000G010082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12501621553536964949570586567544203012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12501621553536964949570586567544203012499999 rfl
  have hInt45 : (2 : Int) * 12501621553536964949570586567544203012500000 ≤ (14658265234742340145371143717921142057505529 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18971552597153090536972258018675020147516587 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G010082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G010082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G010082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14658265234742340145371143717921142057505529 : Int) - (Nat.log2 6250810776768482474785293283772101506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G010082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G010082P05LogDown_exact : rdn (q11EdgeS000G010082P05LogArgument / pow2z q11EdgeS000G010082P05LogK) = q11EdgeS000G010082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G010082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G010082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G010082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P05LogArgument = N3.frac (14658265234742340145371143717921142057505529) (6250810776768482474785293283772101506250000) := rfl
  have hInt10 : (6250810776768482474785293283772101506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12501621553536964949570586567544203012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14658265234742340145371143717921142057505529 : Int) * 1 * (12501621553536964949570586567544203012500000 : Int) = (14658265234742340145371143717921142057505529 : Int) * 6250810776768482474785293283772101506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P05LogArgument / pow2z q11EdgeS000G010082P05LogK) = N3.frac (14658265234742340145371143717921142057505529) (12501621553536964949570586567544203012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12501621553536964949570586567544203012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1289187406577 : Int) * 12501621553536964949570586567544203012500000 ≤ (14658265234742340145371143717921142057505529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12455556343844614137328164957572275697473504 rfl
  have hInt18 : (14658265234742340145371143717921142057505529 : Int) * 1099511627776 < ((1289187406577 : Int)+1) * 12501621553536964949570586567544203012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46065209692350812242421609971927315026495 rfl
  have hBridge19 : (rdn (q11EdgeS000G010082P05LogArgument / pow2z q11EdgeS000G010082P05LogK)) = N3.frac (1289187406577) 1099511627776 := root129_rdn_cert (1289187406577 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G010082P05LogDown = N3.frac (1289187406577) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1289187406577 : Int) * 1099511627776 = (1289187406577 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G010082P05LogArgument / pow2z q11EdgeS000G010082P05LogK)) = q11EdgeS000G010082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G010082P05LogUp_exact : rup (q11EdgeS000G010082P05LogArgument / pow2z q11EdgeS000G010082P05LogK) = q11EdgeS000G010082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G010082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G010082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G010082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P05LogArgument = N3.frac (14658265234742340145371143717921142057505529) (6250810776768482474785293283772101506250000) := rfl
  have hInt10 : (6250810776768482474785293283772101506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12501621553536964949570586567544203012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14658265234742340145371143717921142057505529 : Int) * 1 * (12501621553536964949570586567544203012500000 : Int) = (14658265234742340145371143717921142057505529 : Int) * 6250810776768482474785293283772101506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P05LogArgument / pow2z q11EdgeS000G010082P05LogK) = N3.frac (14658265234742340145371143717921142057505529) (12501621553536964949570586567544203012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12501621553536964949570586567544203012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1289187406578 : Int)-1) * 12501621553536964949570586567544203012500000 < (14658265234742340145371143717921142057505529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12455556343844614137328164957572275697473503 rfl
  have hInt18 : (14658265234742340145371143717921142057505529 : Int) * 1099511627776 ≤ (1289187406578 : Int) * 12501621553536964949570586567544203012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46065209692350812242421609971927315026496 rfl
  have hBridge19 : (rup (q11EdgeS000G010082P05LogArgument / pow2z q11EdgeS000G010082P05LogK)) = N3.frac (1289187406578) 1099511627776 := root129_rup_cert (1289187406578 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G010082P05LogUp = N3.frac (644593703289) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1289187406578 : Int) * 549755813888 = (644593703289 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G010082P05LogArgument / pow2z q11EdgeS000G010082P05LogK)) = q11EdgeS000G010082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G010082P05LogY_exact : logCoordinate q11EdgeS000G010082P05LogDown = q11EdgeS000G010082P05LogY := by
  have hBridge1 : q11EdgeS000G010082P05LogDown = N3.frac (1289187406577) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1289187406577 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (189675778801 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G010082P05LogDown - (1 : Rat)) = N3.frac (189675778801) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1289187406577 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2388699034353 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G010082P05LogDown + (1 : Rat)) = N3.frac (2388699034353) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2388699034353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2388699034353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (189675778801 : Int) * 1099511627776 * (2388699034353 : Int) = (189675778801 : Int) * 1099511627776 * (2388699034353 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G010082P05LogDown - (1 : Rat)) / (q11EdgeS000G010082P05LogDown + (1 : Rat))) = N3.frac (189675778801) (2388699034353) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G010082P05LogDown = ((q11EdgeS000G010082P05LogDown - (1 : Rat)) / (q11EdgeS000G010082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G010082P05LogDown = N3.frac (189675778801) (2388699034353) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G010082P05LogY = N3.frac (189675778801) (2388699034353) := rfl
  have hInt23 : (2388699034353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2388699034353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (189675778801 : Int) * 2388699034353 = (189675778801 : Int) * 2388699034353 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G010082P05LogDown = q11EdgeS000G010082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G010082P05LogH0 : Rat := ((2333406205215452251163032217972141589216468691390535005258654151998153900602113388802442982529972596120489274707175160427933068 : Rat) / 2328493711561889965203923298511105089830189432277951738780752609385147354806248231652840284844071429757434294036253772715088865)
def q11EdgeS000G010082P05LogH1 : Rat := ((136545769877603539181094028036833718256258402877099663055667629125724571806577134236246706591977211403 : Rat) / 408086475003767547681044850599483348534768972835671121326472081383610242195281362459802006451072201985)
def q11EdgeS000G010082P05LogH2 : Rat := ((14368799453611938339037726083987421691174164770201058464421262382267846336608 : Rat) / 71520300980024444685338543567093028100865013754116508116447001406943755653665)
def q11EdgeS000G010082P05LogH3 : Rat := ((359893463265803706761228489286569903035711710861175 : Rat) / 2506896829759457858150115850046033561670217365165837)
def q11EdgeS000G010082P05LogH4 : Rat := ((7009833994831377149377012 : Rat) / 62764713843908501415414699)
def q11EdgeS000G010082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G010082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G010082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G010082P05LogP1 : Rat := ((35976901063765880997601 : Rat) / 5705883076718954674128609)
def q11EdgeS000G010082P05LogP2 : Rat := ((1294337410151998579723032408402212302967755201 : Rat) / 32557101685187764391559946104493942359353472274881)
def q11EdgeS000G010082P05LogP3 : Rat := ((46566248948169413121331562276711213125416250158633018669277436272801 : Rat) / 185767015532531025156723489784657215846402633127575345757005198459594170529)
def q11EdgeS000G010082P05LogP4 : Rat := ((1675309331318982996027880137912582459805782885367474890789496673325733315269915533062550401 : Rat) / 1059964870139655968002713897660995710479919409962782133315511899697688940766964577817667549223564161)
def q11EdgeS000G010082P05LogP5 : Rat := ((60272438064066826123835212641450363159695567178170542025024505670643716894048121711282085122272928062851222588001 : Rat) / 6048035614446467442088112463665208025532959564358316204625331452948434687808436965332052687906679038330998166327931877182049)
def q11EdgeS000G010082P05LogP6 : Rat := ((2168415541102888973869995217259879328843753460028983063241265077899468129329255419802434020003894381250680470946474590729203710892385601 : Rat) / 34509384059863623160098152509828393909757156395443200590632415300966844941514651463116809961891240303835957858002465939301571343129621068239532139841)
theorem q11EdgeS000G010082P05LogH6_exact : hsum (q11EdgeS000G010082P05LogY ^ 2) 6 0 = q11EdgeS000G010082P05LogH6 := by
  have hBridge1 : q11EdgeS000G010082P05LogY = N3.frac (189675778801) (2388699034353) := rfl
  have hInt2 : (2388699034353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388699034353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5705883076718954674128609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189675778801 : Int) * (189675778801 : Int) * (5705883076718954674128609 : Int) = (35976901063765880997601 : Int) * 2388699034353 * 2388699034353 := rfl
  have hBridge6 : (q11EdgeS000G010082P05LogY * q11EdgeS000G010082P05LogY) = N3.frac (35976901063765880997601) (5705883076718954674128609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P05LogY ^ 2) = (q11EdgeS000G010082P05LogY * q11EdgeS000G010082P05LogY) := pow_two q11EdgeS000G010082P05LogY
  have hBridge8 : (q11EdgeS000G010082P05LogY ^ 2) = N3.frac (35976901063765880997601) (5705883076718954674128609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G010082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G010082P05LogH5_exact : hsum (q11EdgeS000G010082P05LogY ^ 2) 5 1 = q11EdgeS000G010082P05LogH5 := by
  have hBridge1 : q11EdgeS000G010082P05LogY = N3.frac (189675778801) (2388699034353) := rfl
  have hInt2 : (2388699034353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388699034353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5705883076718954674128609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189675778801 : Int) * (189675778801 : Int) * (5705883076718954674128609 : Int) = (35976901063765880997601 : Int) * 2388699034353 * 2388699034353 := rfl
  have hBridge6 : (q11EdgeS000G010082P05LogY * q11EdgeS000G010082P05LogY) = N3.frac (35976901063765880997601) (5705883076718954674128609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P05LogY ^ 2) = (q11EdgeS000G010082P05LogY * q11EdgeS000G010082P05LogY) := pow_two q11EdgeS000G010082P05LogY
  have hBridge8 : (q11EdgeS000G010082P05LogY ^ 2) = N3.frac (35976901063765880997601) (5705883076718954674128609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5705883076718954674128609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35976901063765880997601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5705883076718954674128609 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G010082P05LogY ^ 2) * q11EdgeS000G010082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G010082P05LogY ^ 2) * q11EdgeS000G010082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G010082P05LogY ^ 2) * q11EdgeS000G010082P05LogH6)) = q11EdgeS000G010082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082P05LogY ^ 2) 5 0 q11EdgeS000G010082P05LogH6 q11EdgeS000G010082P05LogH5 q11EdgeS000G010082P05LogH6_exact hBridge32
theorem q11EdgeS000G010082P05LogH4_exact : hsum (q11EdgeS000G010082P05LogY ^ 2) 4 2 = q11EdgeS000G010082P05LogH4 := by
  have hBridge1 : q11EdgeS000G010082P05LogY = N3.frac (189675778801) (2388699034353) := rfl
  have hInt2 : (2388699034353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388699034353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5705883076718954674128609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189675778801 : Int) * (189675778801 : Int) * (5705883076718954674128609 : Int) = (35976901063765880997601 : Int) * 2388699034353 * 2388699034353 := rfl
  have hBridge6 : (q11EdgeS000G010082P05LogY * q11EdgeS000G010082P05LogY) = N3.frac (35976901063765880997601) (5705883076718954674128609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P05LogY ^ 2) = (q11EdgeS000G010082P05LogY * q11EdgeS000G010082P05LogY) := pow_two q11EdgeS000G010082P05LogY
  have hBridge8 : (q11EdgeS000G010082P05LogY ^ 2) = N3.frac (35976901063765880997601) (5705883076718954674128609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P05LogH4 = N3.frac (7009833994831377149377012) (62764713843908501415414699) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5705883076718954674128609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62764713843908501415414699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35976901063765880997601 : Int) * (1 : Int) * (62764713843908501415414699 : Int) = (35976901063765880997601 : Int) * 5705883076718954674128609 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G010082P05LogY ^ 2) * q11EdgeS000G010082P05LogH5) = N3.frac (35976901063765880997601) (62764713843908501415414699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62764713843908501415414699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (62764713843908501415414699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62764713843908501415414699 + (35976901063765880997601 : Int) * 9) * (62764713843908501415414699 : Int) = (7009833994831377149377012 : Int) * 9 * 62764713843908501415414699 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G010082P05LogY ^ 2) * q11EdgeS000G010082P05LogH5)) = N3.frac (7009833994831377149377012) (62764713843908501415414699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (62764713843908501415414699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (62764713843908501415414699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7009833994831377149377012 : Int) * 62764713843908501415414699 = (7009833994831377149377012 : Int) * 62764713843908501415414699 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G010082P05LogY ^ 2) * q11EdgeS000G010082P05LogH5)) = q11EdgeS000G010082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082P05LogY ^ 2) 4 1 q11EdgeS000G010082P05LogH5 q11EdgeS000G010082P05LogH4 q11EdgeS000G010082P05LogH5_exact hBridge32
theorem q11EdgeS000G010082P05LogH3_exact : hsum (q11EdgeS000G010082P05LogY ^ 2) 3 3 = q11EdgeS000G010082P05LogH3 := by
  have hBridge1 : q11EdgeS000G010082P05LogY = N3.frac (189675778801) (2388699034353) := rfl
  have hInt2 : (2388699034353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388699034353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5705883076718954674128609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189675778801 : Int) * (189675778801 : Int) * (5705883076718954674128609 : Int) = (35976901063765880997601 : Int) * 2388699034353 * 2388699034353 := rfl
  have hBridge6 : (q11EdgeS000G010082P05LogY * q11EdgeS000G010082P05LogY) = N3.frac (35976901063765880997601) (5705883076718954674128609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P05LogY ^ 2) = (q11EdgeS000G010082P05LogY * q11EdgeS000G010082P05LogY) := pow_two q11EdgeS000G010082P05LogY
  have hBridge8 : (q11EdgeS000G010082P05LogY ^ 2) = N3.frac (35976901063765880997601) (5705883076718954674128609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P05LogH3 = N3.frac (359893463265803706761228489286569903035711710861175) (2506896829759457858150115850046033561670217365165837) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082P05LogH4 = N3.frac (7009833994831377149377012) (62764713843908501415414699) := rfl
  have hInt19 : (5705883076718954674128609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (62764713843908501415414699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (358128118537065408307159407149433365952888195023691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35976901063765880997601 : Int) * (7009833994831377149377012 : Int) * (358128118537065408307159407149433365952888195023691 : Int) = (252192104105471207724154591019505297546216548212 : Int) * 5705883076718954674128609 * 62764713843908501415414699 := rfl
  have hBridge23 : ((q11EdgeS000G010082P05LogY ^ 2) * q11EdgeS000G010082P05LogH4) = N3.frac (252192104105471207724154591019505297546216548212) (358128118537065408307159407149433365952888195023691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (358128118537065408307159407149433365952888195023691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2506896829759457858150115850046033561670217365165837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 358128118537065408307159407149433365952888195023691 + (252192104105471207724154591019505297546216548212 : Int) * 7) * (2506896829759457858150115850046033561670217365165837 : Int) = (359893463265803706761228489286569903035711710861175 : Int) * 7 * 358128118537065408307159407149433365952888195023691 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G010082P05LogY ^ 2) * q11EdgeS000G010082P05LogH4)) = N3.frac (359893463265803706761228489286569903035711710861175) (2506896829759457858150115850046033561670217365165837) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2506896829759457858150115850046033561670217365165837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2506896829759457858150115850046033561670217365165837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (359893463265803706761228489286569903035711710861175 : Int) * 2506896829759457858150115850046033561670217365165837 = (359893463265803706761228489286569903035711710861175 : Int) * 2506896829759457858150115850046033561670217365165837 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G010082P05LogY ^ 2) * q11EdgeS000G010082P05LogH4)) = q11EdgeS000G010082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082P05LogY ^ 2) 3 2 q11EdgeS000G010082P05LogH4 q11EdgeS000G010082P05LogH3 q11EdgeS000G010082P05LogH4_exact hBridge32
theorem q11EdgeS000G010082P05LogH2_exact : hsum (q11EdgeS000G010082P05LogY ^ 2) 2 4 = q11EdgeS000G010082P05LogH2 := by
  have hBridge1 : q11EdgeS000G010082P05LogY = N3.frac (189675778801) (2388699034353) := rfl
  have hInt2 : (2388699034353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388699034353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5705883076718954674128609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189675778801 : Int) * (189675778801 : Int) * (5705883076718954674128609 : Int) = (35976901063765880997601 : Int) * 2388699034353 * 2388699034353 := rfl
  have hBridge6 : (q11EdgeS000G010082P05LogY * q11EdgeS000G010082P05LogY) = N3.frac (35976901063765880997601) (5705883076718954674128609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P05LogY ^ 2) = (q11EdgeS000G010082P05LogY * q11EdgeS000G010082P05LogY) := pow_two q11EdgeS000G010082P05LogY
  have hBridge8 : (q11EdgeS000G010082P05LogY ^ 2) = N3.frac (35976901063765880997601) (5705883076718954674128609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P05LogH2 = N3.frac (14368799453611938339037726083987421691174164770201058464421262382267846336608) (71520300980024444685338543567093028100865013754116508116447001406943755653665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082P05LogH3 = N3.frac (359893463265803706761228489286569903035711710861175) (2506896829759457858150115850046033561670217365165837) := rfl
  have hInt19 : (5705883076718954674128609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2506896829759457858150115850046033561670217365165837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14304060196004888937067708713418605620173002750823301623289400281388751130733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35976901063765880997601 : Int) * (359893463265803706761228489286569903035711710861175 : Int) * (14304060196004888937067708713418605620173002750823301623289400281388751130733 : Int) = (12947851521409880394003474113763214200232403875551368226372420175819041175 : Int) * 5705883076718954674128609 * 2506896829759457858150115850046033561670217365165837 := rfl
  have hBridge23 : ((q11EdgeS000G010082P05LogY ^ 2) * q11EdgeS000G010082P05LogH3) = N3.frac (12947851521409880394003474113763214200232403875551368226372420175819041175) (14304060196004888937067708713418605620173002750823301623289400281388751130733) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14304060196004888937067708713418605620173002750823301623289400281388751130733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (71520300980024444685338543567093028100865013754116508116447001406943755653665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14304060196004888937067708713418605620173002750823301623289400281388751130733 + (12947851521409880394003474113763214200232403875551368226372420175819041175 : Int) * 5) * (71520300980024444685338543567093028100865013754116508116447001406943755653665 : Int) = (14368799453611938339037726083987421691174164770201058464421262382267846336608 : Int) * 5 * 14304060196004888937067708713418605620173002750823301623289400281388751130733 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G010082P05LogY ^ 2) * q11EdgeS000G010082P05LogH3)) = N3.frac (14368799453611938339037726083987421691174164770201058464421262382267846336608) (71520300980024444685338543567093028100865013754116508116447001406943755653665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (71520300980024444685338543567093028100865013754116508116447001406943755653665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (71520300980024444685338543567093028100865013754116508116447001406943755653665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14368799453611938339037726083987421691174164770201058464421262382267846336608 : Int) * 71520300980024444685338543567093028100865013754116508116447001406943755653665 = (14368799453611938339037726083987421691174164770201058464421262382267846336608 : Int) * 71520300980024444685338543567093028100865013754116508116447001406943755653665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G010082P05LogY ^ 2) * q11EdgeS000G010082P05LogH3)) = q11EdgeS000G010082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082P05LogY ^ 2) 2 3 q11EdgeS000G010082P05LogH3 q11EdgeS000G010082P05LogH2 q11EdgeS000G010082P05LogH3_exact hBridge32
theorem q11EdgeS000G010082P05LogH1_exact : hsum (q11EdgeS000G010082P05LogY ^ 2) 1 5 = q11EdgeS000G010082P05LogH1 := by
  have hBridge1 : q11EdgeS000G010082P05LogY = N3.frac (189675778801) (2388699034353) := rfl
  have hInt2 : (2388699034353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388699034353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5705883076718954674128609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189675778801 : Int) * (189675778801 : Int) * (5705883076718954674128609 : Int) = (35976901063765880997601 : Int) * 2388699034353 * 2388699034353 := rfl
  have hBridge6 : (q11EdgeS000G010082P05LogY * q11EdgeS000G010082P05LogY) = N3.frac (35976901063765880997601) (5705883076718954674128609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P05LogY ^ 2) = (q11EdgeS000G010082P05LogY * q11EdgeS000G010082P05LogY) := pow_two q11EdgeS000G010082P05LogY
  have hBridge8 : (q11EdgeS000G010082P05LogY ^ 2) = N3.frac (35976901063765880997601) (5705883076718954674128609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P05LogH1 = N3.frac (136545769877603539181094028036833718256258402877099663055667629125724571806577134236246706591977211403) (408086475003767547681044850599483348534768972835671121326472081383610242195281362459802006451072201985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082P05LogH2 = N3.frac (14368799453611938339037726083987421691174164770201058464421262382267846336608) (71520300980024444685338543567093028100865013754116508116447001406943755653665) := rfl
  have hInt19 : (5705883076718954674128609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (71520300980024444685338543567093028100865013754116508116447001406943755653665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (408086475003767547681044850599483348534768972835671121326472081383610242195281362459802006451072201985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35976901063765880997601 : Int) * (14368799453611938339037726083987421691174164770201058464421262382267846336608 : Int) * (408086475003767547681044850599483348534768972835671121326472081383610242195281362459802006451072201985 : Int) = (516944876347689954079077837005935411335411931875955946843601997854491074816680082979371108286477408 : Int) * 5705883076718954674128609 * 71520300980024444685338543567093028100865013754116508116447001406943755653665 := rfl
  have hBridge23 : ((q11EdgeS000G010082P05LogY ^ 2) * q11EdgeS000G010082P05LogH2) = N3.frac (516944876347689954079077837005935411335411931875955946843601997854491074816680082979371108286477408) (408086475003767547681044850599483348534768972835671121326472081383610242195281362459802006451072201985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (408086475003767547681044850599483348534768972835671121326472081383610242195281362459802006451072201985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (408086475003767547681044850599483348534768972835671121326472081383610242195281362459802006451072201985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 408086475003767547681044850599483348534768972835671121326472081383610242195281362459802006451072201985 + (516944876347689954079077837005935411335411931875955946843601997854491074816680082979371108286477408 : Int) * 3) * (408086475003767547681044850599483348534768972835671121326472081383610242195281362459802006451072201985 : Int) = (136545769877603539181094028036833718256258402877099663055667629125724571806577134236246706591977211403 : Int) * 3 * 408086475003767547681044850599483348534768972835671121326472081383610242195281362459802006451072201985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G010082P05LogY ^ 2) * q11EdgeS000G010082P05LogH2)) = N3.frac (136545769877603539181094028036833718256258402877099663055667629125724571806577134236246706591977211403) (408086475003767547681044850599483348534768972835671121326472081383610242195281362459802006451072201985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (408086475003767547681044850599483348534768972835671121326472081383610242195281362459802006451072201985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (408086475003767547681044850599483348534768972835671121326472081383610242195281362459802006451072201985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (136545769877603539181094028036833718256258402877099663055667629125724571806577134236246706591977211403 : Int) * 408086475003767547681044850599483348534768972835671121326472081383610242195281362459802006451072201985 = (136545769877603539181094028036833718256258402877099663055667629125724571806577134236246706591977211403 : Int) * 408086475003767547681044850599483348534768972835671121326472081383610242195281362459802006451072201985 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G010082P05LogY ^ 2) * q11EdgeS000G010082P05LogH2)) = q11EdgeS000G010082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082P05LogY ^ 2) 1 4 q11EdgeS000G010082P05LogH2 q11EdgeS000G010082P05LogH1 q11EdgeS000G010082P05LogH2_exact hBridge32
theorem q11EdgeS000G010082P05LogH0_exact : hsum (q11EdgeS000G010082P05LogY ^ 2) 0 6 = q11EdgeS000G010082P05LogH0 := by
  have hBridge1 : q11EdgeS000G010082P05LogY = N3.frac (189675778801) (2388699034353) := rfl
  have hInt2 : (2388699034353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388699034353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5705883076718954674128609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189675778801 : Int) * (189675778801 : Int) * (5705883076718954674128609 : Int) = (35976901063765880997601 : Int) * 2388699034353 * 2388699034353 := rfl
  have hBridge6 : (q11EdgeS000G010082P05LogY * q11EdgeS000G010082P05LogY) = N3.frac (35976901063765880997601) (5705883076718954674128609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P05LogY ^ 2) = (q11EdgeS000G010082P05LogY * q11EdgeS000G010082P05LogY) := pow_two q11EdgeS000G010082P05LogY
  have hBridge8 : (q11EdgeS000G010082P05LogY ^ 2) = N3.frac (35976901063765880997601) (5705883076718954674128609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082P05LogH0 = N3.frac (2333406205215452251163032217972141589216468691390535005258654151998153900602113388802442982529972596120489274707175160427933068) (2328493711561889965203923298511105089830189432277951738780752609385147354806248231652840284844071429757434294036253772715088865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082P05LogH1 = N3.frac (136545769877603539181094028036833718256258402877099663055667629125724571806577134236246706591977211403) (408086475003767547681044850599483348534768972835671121326472081383610242195281362459802006451072201985) := rfl
  have hInt19 : (5705883076718954674128609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (408086475003767547681044850599483348534768972835671121326472081383610242195281362459802006451072201985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2328493711561889965203923298511105089830189432277951738780752609385147354806248231652840284844071429757434294036253772715088865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35976901063765880997601 : Int) * (136545769877603539181094028036833718256258402877099663055667629125724571806577134236246706591977211403 : Int) * (2328493711561889965203923298511105089830189432277951738780752609385147354806248231652840284844071429757434294036253772715088865 : Int) = (4912493653562285959108919461036499386279259112583266477901542613006545795865157149602697685901166363054980670921387712844203 : Int) * 5705883076718954674128609 * 408086475003767547681044850599483348534768972835671121326472081383610242195281362459802006451072201985 := rfl
  have hBridge23 : ((q11EdgeS000G010082P05LogY ^ 2) * q11EdgeS000G010082P05LogH1) = N3.frac (4912493653562285959108919461036499386279259112583266477901542613006545795865157149602697685901166363054980670921387712844203) (2328493711561889965203923298511105089830189432277951738780752609385147354806248231652840284844071429757434294036253772715088865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2328493711561889965203923298511105089830189432277951738780752609385147354806248231652840284844071429757434294036253772715088865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2328493711561889965203923298511105089830189432277951738780752609385147354806248231652840284844071429757434294036253772715088865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2328493711561889965203923298511105089830189432277951738780752609385147354806248231652840284844071429757434294036253772715088865 + (4912493653562285959108919461036499386279259112583266477901542613006545795865157149602697685901166363054980670921387712844203 : Int) * 1) * (2328493711561889965203923298511105089830189432277951738780752609385147354806248231652840284844071429757434294036253772715088865 : Int) = (2333406205215452251163032217972141589216468691390535005258654151998153900602113388802442982529972596120489274707175160427933068 : Int) * 1 * 2328493711561889965203923298511105089830189432277951738780752609385147354806248231652840284844071429757434294036253772715088865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G010082P05LogY ^ 2) * q11EdgeS000G010082P05LogH1)) = N3.frac (2333406205215452251163032217972141589216468691390535005258654151998153900602113388802442982529972596120489274707175160427933068) (2328493711561889965203923298511105089830189432277951738780752609385147354806248231652840284844071429757434294036253772715088865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2328493711561889965203923298511105089830189432277951738780752609385147354806248231652840284844071429757434294036253772715088865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2328493711561889965203923298511105089830189432277951738780752609385147354806248231652840284844071429757434294036253772715088865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2333406205215452251163032217972141589216468691390535005258654151998153900602113388802442982529972596120489274707175160427933068 : Int) * 2328493711561889965203923298511105089830189432277951738780752609385147354806248231652840284844071429757434294036253772715088865 = (2333406205215452251163032217972141589216468691390535005258654151998153900602113388802442982529972596120489274707175160427933068 : Int) * 2328493711561889965203923298511105089830189432277951738780752609385147354806248231652840284844071429757434294036253772715088865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G010082P05LogY ^ 2) * q11EdgeS000G010082P05LogH1)) = q11EdgeS000G010082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082P05LogY ^ 2) 0 5 q11EdgeS000G010082P05LogH1 q11EdgeS000G010082P05LogH0 q11EdgeS000G010082P05LogH1_exact hBridge32
theorem q11EdgeS000G010082P05LogP0_exact : (q11EdgeS000G010082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G010082P05LogP0 := by
  have hBridge1 : q11EdgeS000G010082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G010082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G010082P05LogP1_exact : (q11EdgeS000G010082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G010082P05LogP1 := by
  have hBridge1 : q11EdgeS000G010082P05LogP1 = N3.frac (35976901063765880997601) (5705883076718954674128609) := rfl
  have hBridge2 : q11EdgeS000G010082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G010082P05LogY = N3.frac (189675778801) (2388699034353) := rfl
  have hInt4 : (2388699034353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388699034353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5705883076718954674128609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189675778801 : Int) * (189675778801 : Int) * (5705883076718954674128609 : Int) = (35976901063765880997601 : Int) * 2388699034353 * 2388699034353 := rfl
  have hBridge8 : (q11EdgeS000G010082P05LogY * q11EdgeS000G010082P05LogY) = N3.frac (35976901063765880997601) (5705883076718954674128609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P05LogY ^ 2) = (q11EdgeS000G010082P05LogY * q11EdgeS000G010082P05LogY) := pow_two q11EdgeS000G010082P05LogY
  have hBridge10 : (q11EdgeS000G010082P05LogY ^ 2) = N3.frac (35976901063765880997601) (5705883076718954674128609) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5705883076718954674128609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5705883076718954674128609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (35976901063765880997601 : Int) * (5705883076718954674128609 : Int) = (35976901063765880997601 : Int) * 1 * 5705883076718954674128609 := rfl
  have hBridge15 : (q11EdgeS000G010082P05LogP0 * (q11EdgeS000G010082P05LogY ^ 2)) = N3.frac (35976901063765880997601) (5705883076718954674128609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5705883076718954674128609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5705883076718954674128609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35976901063765880997601 : Int) * 5705883076718954674128609 = (35976901063765880997601 : Int) * 5705883076718954674128609 := rfl
  have hBridge19 : (q11EdgeS000G010082P05LogP0 * (q11EdgeS000G010082P05LogY ^ 2)) = q11EdgeS000G010082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P05LogY ^ 2) 0 q11EdgeS000G010082P05LogP0 q11EdgeS000G010082P05LogP1 q11EdgeS000G010082P05LogP0_exact hBridge19
theorem q11EdgeS000G010082P05LogP2_exact : (q11EdgeS000G010082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G010082P05LogP2 := by
  have hBridge1 : q11EdgeS000G010082P05LogP2 = N3.frac (1294337410151998579723032408402212302967755201) (32557101685187764391559946104493942359353472274881) := rfl
  have hBridge2 : q11EdgeS000G010082P05LogP1 = N3.frac (35976901063765880997601) (5705883076718954674128609) := rfl
  have hBridge3 : q11EdgeS000G010082P05LogY = N3.frac (189675778801) (2388699034353) := rfl
  have hInt4 : (2388699034353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388699034353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5705883076718954674128609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189675778801 : Int) * (189675778801 : Int) * (5705883076718954674128609 : Int) = (35976901063765880997601 : Int) * 2388699034353 * 2388699034353 := rfl
  have hBridge8 : (q11EdgeS000G010082P05LogY * q11EdgeS000G010082P05LogY) = N3.frac (35976901063765880997601) (5705883076718954674128609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P05LogY ^ 2) = (q11EdgeS000G010082P05LogY * q11EdgeS000G010082P05LogY) := pow_two q11EdgeS000G010082P05LogY
  have hBridge10 : (q11EdgeS000G010082P05LogY ^ 2) = N3.frac (35976901063765880997601) (5705883076718954674128609) := hBridge9.trans hBridge8
  have hInt11 : (5705883076718954674128609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5705883076718954674128609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32557101685187764391559946104493942359353472274881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35976901063765880997601 : Int) * (35976901063765880997601 : Int) * (32557101685187764391559946104493942359353472274881 : Int) = (1294337410151998579723032408402212302967755201 : Int) * 5705883076718954674128609 * 5705883076718954674128609 := rfl
  have hBridge15 : (q11EdgeS000G010082P05LogP1 * (q11EdgeS000G010082P05LogY ^ 2)) = N3.frac (1294337410151998579723032408402212302967755201) (32557101685187764391559946104493942359353472274881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32557101685187764391559946104493942359353472274881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32557101685187764391559946104493942359353472274881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1294337410151998579723032408402212302967755201 : Int) * 32557101685187764391559946104493942359353472274881 = (1294337410151998579723032408402212302967755201 : Int) * 32557101685187764391559946104493942359353472274881 := rfl
  have hBridge19 : (q11EdgeS000G010082P05LogP1 * (q11EdgeS000G010082P05LogY ^ 2)) = q11EdgeS000G010082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P05LogY ^ 2) 1 q11EdgeS000G010082P05LogP1 q11EdgeS000G010082P05LogP2 q11EdgeS000G010082P05LogP1_exact hBridge19
theorem q11EdgeS000G010082P05LogP3_exact : (q11EdgeS000G010082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G010082P05LogP3 := by
  have hBridge1 : q11EdgeS000G010082P05LogP3 = N3.frac (46566248948169413121331562276711213125416250158633018669277436272801) (185767015532531025156723489784657215846402633127575345757005198459594170529) := rfl
  have hBridge2 : q11EdgeS000G010082P05LogP2 = N3.frac (1294337410151998579723032408402212302967755201) (32557101685187764391559946104493942359353472274881) := rfl
  have hBridge3 : q11EdgeS000G010082P05LogY = N3.frac (189675778801) (2388699034353) := rfl
  have hInt4 : (2388699034353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388699034353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5705883076718954674128609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189675778801 : Int) * (189675778801 : Int) * (5705883076718954674128609 : Int) = (35976901063765880997601 : Int) * 2388699034353 * 2388699034353 := rfl
  have hBridge8 : (q11EdgeS000G010082P05LogY * q11EdgeS000G010082P05LogY) = N3.frac (35976901063765880997601) (5705883076718954674128609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P05LogY ^ 2) = (q11EdgeS000G010082P05LogY * q11EdgeS000G010082P05LogY) := pow_two q11EdgeS000G010082P05LogY
  have hBridge10 : (q11EdgeS000G010082P05LogY ^ 2) = N3.frac (35976901063765880997601) (5705883076718954674128609) := hBridge9.trans hBridge8
  have hInt11 : (32557101685187764391559946104493942359353472274881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5705883076718954674128609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (185767015532531025156723489784657215846402633127575345757005198459594170529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1294337410151998579723032408402212302967755201 : Int) * (35976901063765880997601 : Int) * (185767015532531025156723489784657215846402633127575345757005198459594170529 : Int) = (46566248948169413121331562276711213125416250158633018669277436272801 : Int) * 32557101685187764391559946104493942359353472274881 * 5705883076718954674128609 := rfl
  have hBridge15 : (q11EdgeS000G010082P05LogP2 * (q11EdgeS000G010082P05LogY ^ 2)) = N3.frac (46566248948169413121331562276711213125416250158633018669277436272801) (185767015532531025156723489784657215846402633127575345757005198459594170529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (185767015532531025156723489784657215846402633127575345757005198459594170529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (185767015532531025156723489784657215846402633127575345757005198459594170529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46566248948169413121331562276711213125416250158633018669277436272801 : Int) * 185767015532531025156723489784657215846402633127575345757005198459594170529 = (46566248948169413121331562276711213125416250158633018669277436272801 : Int) * 185767015532531025156723489784657215846402633127575345757005198459594170529 := rfl
  have hBridge19 : (q11EdgeS000G010082P05LogP2 * (q11EdgeS000G010082P05LogY ^ 2)) = q11EdgeS000G010082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P05LogY ^ 2) 2 q11EdgeS000G010082P05LogP2 q11EdgeS000G010082P05LogP3 q11EdgeS000G010082P05LogP2_exact hBridge19
theorem q11EdgeS000G010082P05LogP4_exact : (q11EdgeS000G010082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G010082P05LogP4 := by
  have hBridge1 : q11EdgeS000G010082P05LogP4 = N3.frac (1675309331318982996027880137912582459805782885367474890789496673325733315269915533062550401) (1059964870139655968002713897660995710479919409962782133315511899697688940766964577817667549223564161) := rfl
  have hBridge2 : q11EdgeS000G010082P05LogP3 = N3.frac (46566248948169413121331562276711213125416250158633018669277436272801) (185767015532531025156723489784657215846402633127575345757005198459594170529) := rfl
  have hBridge3 : q11EdgeS000G010082P05LogY = N3.frac (189675778801) (2388699034353) := rfl
  have hInt4 : (2388699034353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388699034353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5705883076718954674128609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189675778801 : Int) * (189675778801 : Int) * (5705883076718954674128609 : Int) = (35976901063765880997601 : Int) * 2388699034353 * 2388699034353 := rfl
  have hBridge8 : (q11EdgeS000G010082P05LogY * q11EdgeS000G010082P05LogY) = N3.frac (35976901063765880997601) (5705883076718954674128609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P05LogY ^ 2) = (q11EdgeS000G010082P05LogY * q11EdgeS000G010082P05LogY) := pow_two q11EdgeS000G010082P05LogY
  have hBridge10 : (q11EdgeS000G010082P05LogY ^ 2) = N3.frac (35976901063765880997601) (5705883076718954674128609) := hBridge9.trans hBridge8
  have hInt11 : (185767015532531025156723489784657215846402633127575345757005198459594170529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5705883076718954674128609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1059964870139655968002713897660995710479919409962782133315511899697688940766964577817667549223564161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46566248948169413121331562276711213125416250158633018669277436272801 : Int) * (35976901063765880997601 : Int) * (1059964870139655968002713897660995710479919409962782133315511899697688940766964577817667549223564161 : Int) = (1675309331318982996027880137912582459805782885367474890789496673325733315269915533062550401 : Int) * 185767015532531025156723489784657215846402633127575345757005198459594170529 * 5705883076718954674128609 := rfl
  have hBridge15 : (q11EdgeS000G010082P05LogP3 * (q11EdgeS000G010082P05LogY ^ 2)) = N3.frac (1675309331318982996027880137912582459805782885367474890789496673325733315269915533062550401) (1059964870139655968002713897660995710479919409962782133315511899697688940766964577817667549223564161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1059964870139655968002713897660995710479919409962782133315511899697688940766964577817667549223564161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1059964870139655968002713897660995710479919409962782133315511899697688940766964577817667549223564161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1675309331318982996027880137912582459805782885367474890789496673325733315269915533062550401 : Int) * 1059964870139655968002713897660995710479919409962782133315511899697688940766964577817667549223564161 = (1675309331318982996027880137912582459805782885367474890789496673325733315269915533062550401 : Int) * 1059964870139655968002713897660995710479919409962782133315511899697688940766964577817667549223564161 := rfl
  have hBridge19 : (q11EdgeS000G010082P05LogP3 * (q11EdgeS000G010082P05LogY ^ 2)) = q11EdgeS000G010082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P05LogY ^ 2) 3 q11EdgeS000G010082P05LogP3 q11EdgeS000G010082P05LogP4 q11EdgeS000G010082P05LogP3_exact hBridge19
theorem q11EdgeS000G010082P05LogP5_exact : (q11EdgeS000G010082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G010082P05LogP5 := by
  have hBridge1 : q11EdgeS000G010082P05LogP5 = N3.frac (60272438064066826123835212641450363159695567178170542025024505670643716894048121711282085122272928062851222588001) (6048035614446467442088112463665208025532959564358316204625331452948434687808436965332052687906679038330998166327931877182049) := rfl
  have hBridge2 : q11EdgeS000G010082P05LogP4 = N3.frac (1675309331318982996027880137912582459805782885367474890789496673325733315269915533062550401) (1059964870139655968002713897660995710479919409962782133315511899697688940766964577817667549223564161) := rfl
  have hBridge3 : q11EdgeS000G010082P05LogY = N3.frac (189675778801) (2388699034353) := rfl
  have hInt4 : (2388699034353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388699034353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5705883076718954674128609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189675778801 : Int) * (189675778801 : Int) * (5705883076718954674128609 : Int) = (35976901063765880997601 : Int) * 2388699034353 * 2388699034353 := rfl
  have hBridge8 : (q11EdgeS000G010082P05LogY * q11EdgeS000G010082P05LogY) = N3.frac (35976901063765880997601) (5705883076718954674128609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P05LogY ^ 2) = (q11EdgeS000G010082P05LogY * q11EdgeS000G010082P05LogY) := pow_two q11EdgeS000G010082P05LogY
  have hBridge10 : (q11EdgeS000G010082P05LogY ^ 2) = N3.frac (35976901063765880997601) (5705883076718954674128609) := hBridge9.trans hBridge8
  have hInt11 : (1059964870139655968002713897660995710479919409962782133315511899697688940766964577817667549223564161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5705883076718954674128609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6048035614446467442088112463665208025532959564358316204625331452948434687808436965332052687906679038330998166327931877182049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1675309331318982996027880137912582459805782885367474890789496673325733315269915533062550401 : Int) * (35976901063765880997601 : Int) * (6048035614446467442088112463665208025532959564358316204625331452948434687808436965332052687906679038330998166327931877182049 : Int) = (60272438064066826123835212641450363159695567178170542025024505670643716894048121711282085122272928062851222588001 : Int) * 1059964870139655968002713897660995710479919409962782133315511899697688940766964577817667549223564161 * 5705883076718954674128609 := rfl
  have hBridge15 : (q11EdgeS000G010082P05LogP4 * (q11EdgeS000G010082P05LogY ^ 2)) = N3.frac (60272438064066826123835212641450363159695567178170542025024505670643716894048121711282085122272928062851222588001) (6048035614446467442088112463665208025532959564358316204625331452948434687808436965332052687906679038330998166327931877182049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6048035614446467442088112463665208025532959564358316204625331452948434687808436965332052687906679038330998166327931877182049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6048035614446467442088112463665208025532959564358316204625331452948434687808436965332052687906679038330998166327931877182049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (60272438064066826123835212641450363159695567178170542025024505670643716894048121711282085122272928062851222588001 : Int) * 6048035614446467442088112463665208025532959564358316204625331452948434687808436965332052687906679038330998166327931877182049 = (60272438064066826123835212641450363159695567178170542025024505670643716894048121711282085122272928062851222588001 : Int) * 6048035614446467442088112463665208025532959564358316204625331452948434687808436965332052687906679038330998166327931877182049 := rfl
  have hBridge19 : (q11EdgeS000G010082P05LogP4 * (q11EdgeS000G010082P05LogY ^ 2)) = q11EdgeS000G010082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P05LogY ^ 2) 4 q11EdgeS000G010082P05LogP4 q11EdgeS000G010082P05LogP5 q11EdgeS000G010082P05LogP4_exact hBridge19
theorem q11EdgeS000G010082P05LogP6_exact : (q11EdgeS000G010082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G010082P05LogP6 := by
  have hBridge1 : q11EdgeS000G010082P05LogP6 = N3.frac (2168415541102888973869995217259879328843753460028983063241265077899468129329255419802434020003894381250680470946474590729203710892385601) (34509384059863623160098152509828393909757156395443200590632415300966844941514651463116809961891240303835957858002465939301571343129621068239532139841) := rfl
  have hBridge2 : q11EdgeS000G010082P05LogP5 = N3.frac (60272438064066826123835212641450363159695567178170542025024505670643716894048121711282085122272928062851222588001) (6048035614446467442088112463665208025532959564358316204625331452948434687808436965332052687906679038330998166327931877182049) := rfl
  have hBridge3 : q11EdgeS000G010082P05LogY = N3.frac (189675778801) (2388699034353) := rfl
  have hInt4 : (2388699034353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388699034353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5705883076718954674128609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189675778801 : Int) * (189675778801 : Int) * (5705883076718954674128609 : Int) = (35976901063765880997601 : Int) * 2388699034353 * 2388699034353 := rfl
  have hBridge8 : (q11EdgeS000G010082P05LogY * q11EdgeS000G010082P05LogY) = N3.frac (35976901063765880997601) (5705883076718954674128609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P05LogY ^ 2) = (q11EdgeS000G010082P05LogY * q11EdgeS000G010082P05LogY) := pow_two q11EdgeS000G010082P05LogY
  have hBridge10 : (q11EdgeS000G010082P05LogY ^ 2) = N3.frac (35976901063765880997601) (5705883076718954674128609) := hBridge9.trans hBridge8
  have hInt11 : (6048035614446467442088112463665208025532959564358316204625331452948434687808436965332052687906679038330998166327931877182049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5705883076718954674128609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (34509384059863623160098152509828393909757156395443200590632415300966844941514651463116809961891240303835957858002465939301571343129621068239532139841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (60272438064066826123835212641450363159695567178170542025024505670643716894048121711282085122272928062851222588001 : Int) * (35976901063765880997601 : Int) * (34509384059863623160098152509828393909757156395443200590632415300966844941514651463116809961891240303835957858002465939301571343129621068239532139841 : Int) = (2168415541102888973869995217259879328843753460028983063241265077899468129329255419802434020003894381250680470946474590729203710892385601 : Int) * 6048035614446467442088112463665208025532959564358316204625331452948434687808436965332052687906679038330998166327931877182049 * 5705883076718954674128609 := rfl
  have hBridge15 : (q11EdgeS000G010082P05LogP5 * (q11EdgeS000G010082P05LogY ^ 2)) = N3.frac (2168415541102888973869995217259879328843753460028983063241265077899468129329255419802434020003894381250680470946474590729203710892385601) (34509384059863623160098152509828393909757156395443200590632415300966844941514651463116809961891240303835957858002465939301571343129621068239532139841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34509384059863623160098152509828393909757156395443200590632415300966844941514651463116809961891240303835957858002465939301571343129621068239532139841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (34509384059863623160098152509828393909757156395443200590632415300966844941514651463116809961891240303835957858002465939301571343129621068239532139841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2168415541102888973869995217259879328843753460028983063241265077899468129329255419802434020003894381250680470946474590729203710892385601 : Int) * 34509384059863623160098152509828393909757156395443200590632415300966844941514651463116809961891240303835957858002465939301571343129621068239532139841 = (2168415541102888973869995217259879328843753460028983063241265077899468129329255419802434020003894381250680470946474590729203710892385601 : Int) * 34509384059863623160098152509828393909757156395443200590632415300966844941514651463116809961891240303835957858002465939301571343129621068239532139841 := rfl
  have hBridge19 : (q11EdgeS000G010082P05LogP5 * (q11EdgeS000G010082P05LogY ^ 2)) = q11EdgeS000G010082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P05LogY ^ 2) 5 q11EdgeS000G010082P05LogP5 q11EdgeS000G010082P05LogP6 q11EdgeS000G010082P05LogP5_exact hBridge19
def q11EdgeS000G010082P05LogPositive : QI := ⟨((468553128973 : Rat) / 549755813888), ((234276564487 : Rat) / 274877906944)⟩
theorem q11EdgeS000G010082P05LogPositive_exact : logPos q11EdgeS000G010082P05LogArgument q11EdgeS000G010082P05LogK = q11EdgeS000G010082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G010082P05LogArgument q11EdgeS000G010082P05LogK q11EdgeS000G010082P05LogDown q11EdgeS000G010082P05LogUp q11EdgeS000G010082P05LogY q11EdgeS000G010082P05LogH0 q11EdgeS000G010082P05LogP6 q11EdgeS000G010082P05LogPositive
    q11EdgeS000G010082P05LogDown_exact q11EdgeS000G010082P05LogUp_exact q11EdgeS000G010082P05LogY_exact q11EdgeS000G010082P05LogH0_exact q11EdgeS000G010082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P05LogDown = N3.frac (1289187406577) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G010082P05LogUp = N3.frac (644593703289) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G010082P05LogY = N3.frac (189675778801) (2388699034353) := rfl
  have hBridge7 : q11EdgeS000G010082P05LogH0 = N3.frac (2333406205215452251163032217972141589216468691390535005258654151998153900602113388802442982529972596120489274707175160427933068) (2328493711561889965203923298511105089830189432277951738780752609385147354806248231652840284844071429757434294036253772715088865) := rfl
  have hBridge8 : q11EdgeS000G010082P05LogP6 = N3.frac (2168415541102888973869995217259879328843753460028983063241265077899468129329255419802434020003894381250680470946474590729203710892385601) (34509384059863623160098152509828393909757156395443200590632415300966844941514651463116809961891240303835957858002465939301571343129621068239532139841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1289187406577 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1289187406576 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G010082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2388699034353 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2388699034352 rfl
  have hInt15 : (0 : Int) * 2388699034353 ≤ (189675778801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 189675778801 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G010082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2388699034353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2328493711561889965203923298511105089830189432277951738780752609385147354806248231652840284844071429757434294036253772715088865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5562070680304919471278252353880555290724276817629408607518321059620886491486297424359953437536770885438539367187245653658185910818082779345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (189675778801 : Int) * (2333406205215452251163032217972141589216468691390535005258654151998153900602113388802442982529972596120489274707175160427933068 : Int) * (5562070680304919471278252353880555290724276817629408607518321059620886491486297424359953437536770885438539367187245653658185910818082779345 : Int) = (442590639233326933738776793964520344856475522414533050762487856725362071410961799847612685442769789494341634413251079776890321107601291468 : Int) * 2388699034353 * 2328493711561889965203923298511105089830189432277951738780752609385147354806248231652840284844071429757434294036253772715088865 := rfl
  have hBridge21 : (q11EdgeS000G010082P05LogY * q11EdgeS000G010082P05LogH0) = N3.frac (442590639233326933738776793964520344856475522414533050762487856725362071410961799847612685442769789494341634413251079776890321107601291468) (5562070680304919471278252353880555290724276817629408607518321059620886491486297424359953437536770885438539367187245653658185910818082779345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5562070680304919471278252353880555290724276817629408607518321059620886491486297424359953437536770885438539367187245653658185910818082779345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5562070680304919471278252353880555290724276817629408607518321059620886491486297424359953437536770885438539367187245653658185910818082779345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (442590639233326933738776793964520344856475522414533050762487856725362071410961799847612685442769789494341634413251079776890321107601291468 : Int) * (5562070680304919471278252353880555290724276817629408607518321059620886491486297424359953437536770885438539367187245653658185910818082779345 : Int) = (885181278466653867477553587929040689712951044829066101524975713450724142821923599695225370885539578988683268826502159553780642215202582936 : Int) * 1 * 5562070680304919471278252353880555290724276817629408607518321059620886491486297424359953437536770885438539367187245653658185910818082779345 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G010082P05LogY * q11EdgeS000G010082P05LogH0)) = N3.frac (885181278466653867477553587929040689712951044829066101524975713450724142821923599695225370885539578988683268826502159553780642215202582936) (5562070680304919471278252353880555290724276817629408607518321059620886491486297424359953437536770885438539367187245653658185910818082779345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2388699034353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34509384059863623160098152509828393909757156395443200590632415300966844941514651463116809961891240303835957858002465939301571343129621068239532139841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (82432532379913047387398343220926407873977825706526371460303329686999564379065130711148482551611416443382426857129292682702436578589263066614574740138704458957873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (189675778801 : Int) * (2168415541102888973869995217259879328843753460028983063241265077899468129329255419802434020003894381250680470946474590729203710892385601 : Int) * (82432532379913047387398343220926407873977825706526371460303329686999564379065130711148482551611416443382426857129292682702436578589263066614574740138704458957873 : Int) = (411295906522882292589827081759912808909720120375035786552325589011065550614205111504476870299655879816670830737974021581919448358092485570473444401 : Int) * 2388699034353 * 34509384059863623160098152509828393909757156395443200590632415300966844941514651463116809961891240303835957858002465939301571343129621068239532139841 := rfl
  have hBridge31 : (q11EdgeS000G010082P05LogY * q11EdgeS000G010082P05LogP6) = N3.frac (411295906522882292589827081759912808909720120375035786552325589011065550614205111504476870299655879816670830737974021581919448358092485570473444401) (82432532379913047387398343220926407873977825706526371460303329686999564379065130711148482551611416443382426857129292682702436578589263066614574740138704458957873) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2388699034353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2388699034353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5705883076718954674128609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (189675778801 : Int) * (189675778801 : Int) * (5705883076718954674128609 : Int) = (35976901063765880997601 : Int) * 2388699034353 * 2388699034353 := rfl
  have hBridge36 : (q11EdgeS000G010082P05LogY * q11EdgeS000G010082P05LogY) = N3.frac (35976901063765880997601) (5705883076718954674128609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G010082P05LogY ^ 2) = (q11EdgeS000G010082P05LogY * q11EdgeS000G010082P05LogY) := pow_two q11EdgeS000G010082P05LogY
  have hBridge38 : (q11EdgeS000G010082P05LogY ^ 2) = N3.frac (35976901063765880997601) (5705883076718954674128609) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5705883076718954674128609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5705883076718954674128609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5705883076718954674128609 - (35976901063765880997601 : Int) * 1) * (5705883076718954674128609 : Int) = (5669906175655188793131008 : Int) * 1 * 5705883076718954674128609 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G010082P05LogY ^ 2)) = N3.frac (5669906175655188793131008) (5705883076718954674128609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (82432532379913047387398343220926407873977825706526371460303329686999564379065130711148482551611416443382426857129292682702436578589263066614574740138704458957873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5705883076718954674128609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (81912776362835117323160111637688386681267866291332258537231115339648676728170110539196936366712357340661450728541277082463343078640821798291778893383353946341376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5669906175655188793131008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (411295906522882292589827081759912808909720120375035786552325589011065550614205111504476870299655879816670830737974021581919448358092485570473444401 : Int) * 5705883076718954674128609 * (81912776362835117323160111637688386681267866291332258537231115339648676728170110539196936366712357340661450728541277082463343078640821798291778893383353946341376 : Int) = (411295906522882292589827081759912808909720120375035786552325589011065550614205111504476870299655879816670830737974021581919448358092485570473444401 : Int) * 82432532379913047387398343220926407873977825706526371460303329686999564379065130711148482551611416443382426857129292682702436578589263066614574740138704458957873 * (5669906175655188793131008 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G010082P05LogY * q11EdgeS000G010082P05LogP6) / ((1 : Rat) - (q11EdgeS000G010082P05LogY ^ 2))) = N3.frac (411295906522882292589827081759912808909720120375035786552325589011065550614205111504476870299655879816670830737974021581919448358092485570473444401) (81912776362835117323160111637688386681267866291332258537231115339648676728170110539196936366712357340661450728541277082463343078640821798291778893383353946341376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (81912776362835117323160111637688386681267866291332258537231115339648676728170110539196936366712357340661450728541277082463343078640821798291778893383353946341376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (40956388181417558661580055818844193340633933145666129268615557669824338364085055269598468183356178670330725364270638541231671539320410899145889446691676973170688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (411295906522882292589827081759912808909720120375035786552325589011065550614205111504476870299655879816670830737974021581919448358092485570473444401 : Int) * (40956388181417558661580055818844193340633933145666129268615557669824338364085055269598468183356178670330725364270638541231671539320410899145889446691676973170688 : Int) = (411295906522882292589827081759912808909720120375035786552325589011065550614205111504476870299655879816670830737974021581919448358092485570473444401 : Int) * 1 * 81912776362835117323160111637688386681267866291332258537231115339648676728170110539196936366712357340661450728541277082463343078640821798291778893383353946341376 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G010082P05LogY * q11EdgeS000G010082P05LogP6) / ((1 : Rat) - (q11EdgeS000G010082P05LogY ^ 2)))) = N3.frac (411295906522882292589827081759912808909720120375035786552325589011065550614205111504476870299655879816670830737974021581919448358092485570473444401) (40956388181417558661580055818844193340633933145666129268615557669824338364085055269598468183356178670330725364270638541231671539320410899145889446691676973170688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS000G010082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G010082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS000G010082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G010082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((644593703289 : Int) * 1099511627776 - (1289187406577 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G010082P05LogUp - q11EdgeS000G010082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1289187406577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1289187406577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1289187406577 : Int) = (1 : Int) * 1099511627776 * (1289187406577 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G010082P05LogUp - q11EdgeS000G010082P05LogDown) / q11EdgeS000G010082P05LogDown) = N3.frac (1) (1289187406577) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5562070680304919471278252353880555290724276817629408607518321059620886491486297424359953437536770885438539367187245653658185910818082779345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (40956388181417558661580055818844193340633933145666129268615557669824338364085055269598468183356178670330725364270638541231671539320410899145889446691676973170688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (750867116659321908795634356678810211244955441003879036591285223946779536674892679942638583361529942289396631678295039922580644887540866484341306522680744508129280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((885181278466653867477553587929040689712951044829066101524975713450724142821923599695225370885539578988683268826502159553780642215202582936 : Int) * 40956388181417558661580055818844193340633933145666129268615557669824338364085055269598468183356178670330725364270638541231671539320410899145889446691676973170688 - (411295906522882292589827081759912808909720120375035786552325589011065550614205111504476870299655879816670830737974021581919448358092485570473444401 : Int) * 5562070680304919471278252353880555290724276817629408607518321059620886491486297424359953437536770885438539367187245653658185910818082779345) * (750867116659321908795634356678810211244955441003879036591285223946779536674892679942638583361529942289396631678295039922580644887540866484341306522680744508129280 : Int) = (119497495175050463106936185948517590031316948887487783291297784231428016042446329933224326575954097035405973555033501959310184807313859008764414750613338849549779 : Int) * 5562070680304919471278252353880555290724276817629408607518321059620886491486297424359953437536770885438539367187245653658185910818082779345 * 40956388181417558661580055818844193340633933145666129268615557669824338364085055269598468183356178670330725364270638541231671539320410899145889446691676973170688 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G010082P05LogY * q11EdgeS000G010082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G010082P05LogY * q11EdgeS000G010082P05LogP6) / ((1 : Rat) - (q11EdgeS000G010082P05LogY ^ 2))))) = N3.frac (119497495175050463106936185948517590031316948887487783291297784231428016042446329933224326575954097035405973555033501959310184807313859008764414750613338849549779) (750867116659321908795634356678810211244955441003879036591285223946779536674892679942638583361529942289396631678295039922580644887540866484341306522680744508129280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G010082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (750867116659321908795634356678810211244955441003879036591285223946779536674892679942638583361529942289396631678295039922580644887540866484341306522680744508129280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (71608268419201079253734050433999081730361503696811584147575876612356141726960437769187792144921297291698134582356933586366714943651281975206499721782755328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((119497495175050463106936185948517590031316948887487783291297784231428016042446329933224326575954097035405973555033501959310184807313859008764414750613338849549779 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 750867116659321908795634356678810211244955441003879036591285223946779536674892679942638583361529942289396631678295039922580644887540866484341306522680744508129280) * (71608268419201079253734050433999081730361503696811584147575876612356141726960437769187792144921297291698134582356933586366714943651281975206499721782755328000000000000000000000 : Int) = (61031238561881540762872884577706106889750883700176106811424130060878161588567197174283361758989582861961214467438576352403152205101014582999379651654422837442072517332341495651 : Int) * 750867116659321908795634356678810211244955441003879036591285223946779536674892679942638583361529942289396631678295039922580644887540866484341306522680744508129280 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G010082P05LogY * q11EdgeS000G010082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G010082P05LogY * q11EdgeS000G010082P05LogP6) / ((1 : Rat) - (q11EdgeS000G010082P05LogY ^ 2))))) + ((q11EdgeS000G010082P05LogK : Rat) * L2.lo)) = N3.frac (61031238561881540762872884577706106889750883700176106811424130060878161588567197174283361758989582861961214467438576352403152205101014582999379651654422837442072517332341495651) (71608268419201079253734050433999081730361503696811584147575876612356141726960437769187792144921297291698134582356933586366714943651281975206499721782755328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5562070680304919471278252353880555290724276817629408607518321059620886491486297424359953437536770885438539367187245653658185910818082779345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (40956388181417558661580055818844193340633933145666129268615557669824338364085055269598468183356178670330725364270638541231671539320410899145889446691676973170688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2252601349977965726386903070036430633734866323011637109773855671840338610024678039827915750084589826868189895034885119767741934662622599453023919568042233524387840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((885181278466653867477553587929040689712951044829066101524975713450724142821923599695225370885539578988683268826502159553780642215202582936 : Int) * 40956388181417558661580055818844193340633933145666129268615557669824338364085055269598468183356178670330725364270638541231671539320410899145889446691676973170688 + (411295906522882292589827081759912808909720120375035786552325589011065550614205111504476870299655879816670830737974021581919448358092485570473444401 : Int) * 5562070680304919471278252353880555290724276817629408607518321059620886491486297424359953437536770885438539367187245653658185910818082779345) * (2252601349977965726386903070036430633734866323011637109773855671840338610024678039827915750084589826868189895034885119767741934662622599453023919568042233524387840 : Int) = (358492485525196631870526074897737651072944437071443419087134606630804803942130207010240542290127783561950882811880339669311731564315588165612634425252768627533447 : Int) * 5562070680304919471278252353880555290724276817629408607518321059620886491486297424359953437536770885438539367187245653658185910818082779345 * 40956388181417558661580055818844193340633933145666129268615557669824338364085055269598468183356178670330725364270638541231671539320410899145889446691676973170688 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G010082P05LogY * q11EdgeS000G010082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G010082P05LogY * q11EdgeS000G010082P05LogP6) / ((1 : Rat) - (q11EdgeS000G010082P05LogY ^ 2))))) = N3.frac (358492485525196631870526074897737651072944437071443419087134606630804803942130207010240542290127783561950882811880339669311731564315588165612634425252768627533447) (2252601349977965726386903070036430633734866323011637109773855671840338610024678039827915750084589826868189895034885119767741934662622599453023919568042233524387840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2252601349977965726386903070036430633734866323011637109773855671840338610024678039827915750084589826868189895034885119767741934662622599453023919568042233524387840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1289187406577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (45971456121999300538508225919110829259895231081870145097425625955925277755605674282202362246624282180983467245609900403423304789033114274551508562613106806620160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((358492485525196631870526074897737651072944437071443419087134606630804803942130207010240542290127783561950882811880339669311731564315588165612634425252768627533447 : Int) * 1289187406577 + (1 : Int) * 2252601349977965726386903070036430633734866323011637109773855671840338610024678039827915750084589826868189895034885119767741934662622599453023919568042233524387840) * (45971456121999300538508225919110829259895231081870145097425625955925277755605674282202362246624282180983467245609900403423304789033114274551508562613106806620160 : Int) = (7316173174019263982124480978740335436037021823253824987304508777605816376078496015087720854006440414611555169315944501911434203535534995332682448121969827273783 : Int) * 2252601349977965726386903070036430633734866323011637109773855671840338610024678039827915750084589826868189895034885119767741934662622599453023919568042233524387840 * 1289187406577 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G010082P05LogY * q11EdgeS000G010082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G010082P05LogY * q11EdgeS000G010082P05LogP6) / ((1 : Rat) - (q11EdgeS000G010082P05LogY ^ 2))))) + ((q11EdgeS000G010082P05LogUp - q11EdgeS000G010082P05LogDown) / q11EdgeS000G010082P05LogDown)) = N3.frac (7316173174019263982124480978740335436037021823253824987304508777605816376078496015087720854006440414611555169315944501911434203535534995332682448121969827273783) (45971456121999300538508225919110829259895231081870145097425625955925277755605674282202362246624282180983467245609900403423304789033114274551508562613106806620160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G010082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (45971456121999300538508225919110829259895231081870145097425625955925277755605674282202362246624282180983467245609900403423304789033114274551508562613106806620160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (4384179699134759954310247985755045820226214512049688825361788364021804595528190067501293396627834528063151096878995933859186629203139712767744880925474816000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((7316173174019263982124480978740335436037021823253824987304508777605816376078496015087720854006440414611555169315944501911434203535534995332682448121969827273783 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 45971456121999300538508225919110829259895231081870145097425625955925277755605674282202362246624282180983467245609900403423304789033114274551508562613106806620160) * (4384179699134759954310247985755045820226214512049688825361788364021804595528190067501293396627834528063151096878995933859186629203139712767744880925474816000000000000000000000 : Int) = (3736606442567664750575337207621524565831150920149523572366361232315518839285489084162237577871022501617531817346167162800852217469535685337359882216929941806070781002426851463 : Int) * 45971456121999300538508225919110829259895231081870145097425625955925277755605674282202362246624282180983467245609900403423304789033114274551508562613106806620160 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G010082P05LogY * q11EdgeS000G010082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G010082P05LogY * q11EdgeS000G010082P05LogP6) / ((1 : Rat) - (q11EdgeS000G010082P05LogY ^ 2))))) + ((q11EdgeS000G010082P05LogUp - q11EdgeS000G010082P05LogDown) / q11EdgeS000G010082P05LogDown)) + ((q11EdgeS000G010082P05LogK : Rat) * L2.hi)) = N3.frac (3736606442567664750575337207621524565831150920149523572366361232315518839285489084162237577871022501617531817346167162800852217469535685337359882216929941806070781002426851463) (4384179699134759954310247985755045820226214512049688825361788364021804595528190067501293396627834528063151096878995933859186629203139712767744880925474816000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (71608268419201079253734050433999081730361503696811584147575876612356141726960437769187792144921297291698134582356933586366714943651281975206499721782755328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (937106257946 : Int) * 71608268419201079253734050433999081730361503696811584147575876612356141726960437769187792144921297291698134582356933586366714943651281975206499721782755328000000000000000000000 ≤ (61031238561881540762872884577706106889750883700176106811424130060878161588567197174283361758989582861961214467438576352403152205101014582999379651654422837442072517332341495651 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49501955081971898519691214146559405182348186132262356655198224253555057984670697227257019879184320570030448499492847490169252931319272292038356050347957351116771052741434802176 rfl
  have hInt114 : (61031238561881540762872884577706106889750883700176106811424130060878161588567197174283361758989582861961214467438576352403152205101014582999379651654422837442072517332341495651 : Int) * 1099511627776 < ((937106257946 : Int)+1) * 71608268419201079253734050433999081730361503696811584147575876612356141726960437769187792144921297291698134582356933586366714943651281975206499721782755328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22106313337229180734042836287439676548013317564549227492377652358801083742289740541930772265736976721667686082864086096197462012332009683168143671434797976883228947258565197823 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G010082P05LogY * q11EdgeS000G010082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G010082P05LogY * q11EdgeS000G010082P05LogP6) / ((1 : Rat) - (q11EdgeS000G010082P05LogY ^ 2))))) + ((q11EdgeS000G010082P05LogK : Rat) * L2.lo))) = N3.frac (937106257946) 1099511627776 := root129_rdn_cert (937106257946 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (4384179699134759954310247985755045820226214512049688825361788364021804595528190067501293396627834528063151096878995933859186629203139712767744880925474816000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((937106257948 : Int)-1) * 4384179699134759954310247985755045820226214512049688825361788364021804595528190067501293396627834528063151096878995933859186629203139712767744880925474816000000000000000000000 < (3736606442567664750575337207621524565831150920149523572366361232315518839285489084162237577871022501617531817346167162800852217469535685337359882216929941806070781002426851463 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2482512470360862267535798746069252160932424302852888517017060979312155597590909018952224119835719372231419404353520428297438340990476116619472854597474986649964458453697036287 rfl
  have hInt118 : (3736606442567664750575337207621524565831150920149523572366361232315518839285489084162237577871022501617531817346167162800852217469535685337359882216929941806070781002426851463 : Int) * 1099511627776 ≤ (937106257948 : Int) * 4384179699134759954310247985755045820226214512049688825361788364021804595528190067501293396627834528063151096878995933859186629203139712767744880925474816000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1901667228773897686774449239685793659293790209196800308344727384709648997937281048549069276792115155831731692525475505561748288212663596148272026327999829350035541546302963712 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G010082P05LogY * q11EdgeS000G010082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G010082P05LogY * q11EdgeS000G010082P05LogP6) / ((1 : Rat) - (q11EdgeS000G010082P05LogY ^ 2))))) + ((q11EdgeS000G010082P05LogUp - q11EdgeS000G010082P05LogDown) / q11EdgeS000G010082P05LogDown)) + ((q11EdgeS000G010082P05LogK : Rat) * L2.hi))) = N3.frac (937106257948) 1099511627776 := root129_rup_cert (937106257948 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G010082P05LogPositive.lo = N3.frac (468553128973) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G010082P05LogPositive.hi = N3.frac (234276564487) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (937106257946 : Int) * 549755813888 = (468553128973 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G010082P05LogY * q11EdgeS000G010082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G010082P05LogY * q11EdgeS000G010082P05LogP6) / ((1 : Rat) - (q11EdgeS000G010082P05LogY ^ 2))))) + ((q11EdgeS000G010082P05LogK : Rat) * L2.lo))) = q11EdgeS000G010082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (937106257948 : Int) * 274877906944 = (234276564487 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G010082P05LogY * q11EdgeS000G010082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G010082P05LogY * q11EdgeS000G010082P05LogP6) / ((1 : Rat) - (q11EdgeS000G010082P05LogY ^ 2))))) + ((q11EdgeS000G010082P05LogUp - q11EdgeS000G010082P05LogDown) / q11EdgeS000G010082P05LogDown)) + ((q11EdgeS000G010082P05LogK : Rat) * L2.hi))) = q11EdgeS000G010082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G010082P05LogValue : QI := ⟨((468553128973 : Rat) / 549755813888), ((234276564487 : Rat) / 274877906944)⟩
theorem q11EdgeS000G010082P05LogValue_exact : logI q11EdgeS000G010082P05LogArgument = q11EdgeS000G010082P05LogValue := by
  refine q11LogI082_exact q11EdgeS000G010082P05LogArgument q11EdgeS000G010082P05LogK q11EdgeS000G010082P05LogPositive q11EdgeS000G010082P05LogValue q11EdgeS000G010082P05LogK_exact q11EdgeS000G010082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P05LogArgument = N3.frac (14658265234742340145371143717921142057505529) (6250810776768482474785293283772101506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6250810776768482474785293283772101506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6250810776768482474785293283772101506249999 rfl
  have hInt7 : (0 : Int) * 6250810776768482474785293283772101506250000 < (14658265234742340145371143717921142057505529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14658265234742340145371143717921142057505528 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G010082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G010082P05LogPositive.lo = N3.frac (468553128973) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G010082P05LogPositive.hi = N3.frac (234276564487) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G010082P05LogValue.lo = N3.frac (468553128973) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G010082P05LogValue.hi = N3.frac (234276564487) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (468553128973 : Int) * 549755813888 = (468553128973 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G010082P05LogPositive.lo = q11EdgeS000G010082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (234276564487 : Int) * 274877906944 = (234276564487 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G010082P05LogPositive.hi = q11EdgeS000G010082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G010082P05AtanMagnitude : Rat := ((3828333763722435998773 : Rat) / 46106705425000000000)
def q11EdgeS000G010082P05AtanReduced : Rat := ((46106705425000000000 : Rat) / 3828333763722435998773)
def q11EdgeS000G010082P05AtanRatio : Rat := ((46106705425000000000 : Rat) / 3828333763722435998773)
def q11EdgeS000G010082P05AtanDown : Rat := ((13242016465 : Rat) / 1099511627776)
def q11EdgeS000G010082P05AtanUp : Rat := ((6621008233 : Rat) / 549755813888)
def q11EdgeS000G010082P05AtanIndex : Nat := 0
theorem q11EdgeS000G010082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G010082P05AtanArgument = q11EdgeS000G010082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS000G010082P05AtanArgument = N3.frac (3828333763722435998773) (46106705425000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (46106705425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46106705424999999999 rfl
  have hInt5 : (0 : Int) * 46106705425000000000 ≤ (3828333763722435998773 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3828333763722435998773 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G010082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G010082P05AtanMagnitude = N3.frac (3828333763722435998773) (46106705425000000000) := rfl
  have hInt8 : (46106705425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (46106705425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3828333763722435998773 : Int) * 46106705425000000000 = (3828333763722435998773 : Int) * 46106705425000000000 := rfl
  have hBridge11 : q11EdgeS000G010082P05AtanArgument = q11EdgeS000G010082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G010082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS000G010082P05AtanMagnitude = q11EdgeS000G010082P05AtanReduced := by
  have hBridge1 : q11EdgeS000G010082P05AtanMagnitude = N3.frac (3828333763722435998773) (46106705425000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (46106705425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46106705424999999999 rfl
  have hInt5 : (1 : Int) * 46106705425000000000 < (3828333763722435998773 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3782227058297435998772 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G010082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (46106705425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3828333763722435998773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3828333763722435998773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 46106705425000000000 * (3828333763722435998773 : Int) = (46106705425000000000 : Int) * 1 * (3828333763722435998773 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G010082P05AtanMagnitude) = N3.frac (46106705425000000000) (3828333763722435998773) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G010082P05AtanReduced = N3.frac (46106705425000000000) (3828333763722435998773) := rfl
  have hInt14 : (3828333763722435998773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3828333763722435998773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (46106705425000000000 : Int) * 3828333763722435998773 = (46106705425000000000 : Int) * 3828333763722435998773 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G010082P05AtanMagnitude) = q11EdgeS000G010082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G010082P05AtanIndex_exact : atIdx q11EdgeS000G010082P05AtanReduced = q11EdgeS000G010082P05AtanIndex := by
  have hBridge1 : q11EdgeS000G010082P05AtanReduced = N3.frac (46106705425000000000) (3828333763722435998773) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3828333763722435998773 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3828333763722435998772 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (46106705425000000000 : Int) * 8 < (1 : Int) * 3828333763722435998773 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3459480120322435998772 rfl
  have hBridge13 : q11EdgeS000G010082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G010082P05AtanIndex]
theorem q11EdgeS000G010082P05AtanRatio_exact : (q11EdgeS000G010082P05AtanReduced - (q11EdgeS000G010082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS000G010082P05AtanReduced * ((q11EdgeS000G010082P05AtanIndex : Rat) / 4)) = q11EdgeS000G010082P05AtanRatio := by
  have hBridge1 : q11EdgeS000G010082P05AtanReduced = N3.frac (46106705425000000000) (3828333763722435998773) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G010082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G010082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G010082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G010082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3828333763722435998773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3828333763722435998773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((46106705425000000000 : Int) * 1 - (0 : Int) * 3828333763722435998773) * (3828333763722435998773 : Int) = (46106705425000000000 : Int) * 3828333763722435998773 * 1 := rfl
  have hBridge16 : (q11EdgeS000G010082P05AtanReduced - ((q11EdgeS000G010082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (46106705425000000000) (3828333763722435998773) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3828333763722435998773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (46106705425000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3828333763722435998773 * 1 := rfl
  have hBridge22 : (q11EdgeS000G010082P05AtanReduced * ((q11EdgeS000G010082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G010082P05AtanReduced * ((q11EdgeS000G010082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3828333763722435998773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3828333763722435998773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (46106705425000000000 : Int) * 1 * (3828333763722435998773 : Int) = (46106705425000000000 : Int) * 3828333763722435998773 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G010082P05AtanReduced - ((q11EdgeS000G010082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G010082P05AtanReduced * ((q11EdgeS000G010082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (46106705425000000000) (3828333763722435998773) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G010082P05AtanRatio = N3.frac (46106705425000000000) (3828333763722435998773) := rfl
  have hInt35 : (3828333763722435998773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3828333763722435998773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (46106705425000000000 : Int) * 3828333763722435998773 = (46106705425000000000 : Int) * 3828333763722435998773 := rfl
  have hBridge38 : ((q11EdgeS000G010082P05AtanReduced - ((q11EdgeS000G010082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G010082P05AtanReduced * ((q11EdgeS000G010082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G010082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G010082P05AtanDown_exact : rdn q11EdgeS000G010082P05AtanRatio = q11EdgeS000G010082P05AtanDown := by
  have hBridge1 : q11EdgeS000G010082P05AtanRatio = N3.frac (46106705425000000000) (3828333763722435998773) := rfl
  have hInt2 : 0 < (3828333763722435998773 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (13242016465 : Int) * 3828333763722435998773 ≤ (46106705425000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 502362699139214202555 rfl
  have hInt4 : (46106705425000000000 : Int) * 1099511627776 < ((13242016465 : Int)+1) * 3828333763722435998773 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3325971064583221796217 rfl
  have hBridge5 : (rdn q11EdgeS000G010082P05AtanRatio) = N3.frac (13242016465) 1099511627776 := root129_rdn_cert (13242016465 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G010082P05AtanDown = N3.frac (13242016465) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13242016465 : Int) * 1099511627776 = (13242016465 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G010082P05AtanRatio) = q11EdgeS000G010082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G010082P05AtanUp_exact : rup q11EdgeS000G010082P05AtanRatio = q11EdgeS000G010082P05AtanUp := by
  have hBridge1 : q11EdgeS000G010082P05AtanRatio = N3.frac (46106705425000000000) (3828333763722435998773) := rfl
  have hInt2 : 0 < (3828333763722435998773 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((13242016466 : Int)-1) * 3828333763722435998773 < (46106705425000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 502362699139214202554 rfl
  have hInt4 : (46106705425000000000 : Int) * 1099511627776 ≤ (13242016466 : Int) * 3828333763722435998773 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3325971064583221796218 rfl
  have hBridge5 : (rup q11EdgeS000G010082P05AtanRatio) = N3.frac (13242016466) 1099511627776 := root129_rup_cert (13242016466 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G010082P05AtanUp = N3.frac (6621008233) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13242016466 : Int) * 549755813888 = (6621008233 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G010082P05AtanRatio) = q11EdgeS000G010082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G010082P05AtanH0 : Rat := ((1789412652579243907647529891549096217769885377046413309229320459995782160801669851400211314128336673448521390420786884282593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS000G010082P05AtanH1 : Rat := ((493370068915904654029405184628928079178359755315050845140371882697277336294061077197969057100238271 : Rat) / (693 * 2 ^ 320))
def q11EdgeS000G010082P05AtanH2 : Rat := ((1224298173692970479054456981103228040695451506630150599163670909158662585893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G010082P05AtanH3 : Rat := ((144672341083818745052479378901350764435574955052799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G010082P05AtanH4 : Rat := ((13296605856760386941901911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G010082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G010082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G010082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G010082P05AtanP1 : Rat := ((175351000059331096225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G010082P05AtanP2 : Rat := ((30747973221807534111820128979260209250625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G010082P05AtanP3 : Rat := ((5391687854241483871988557511460626934666742879362467016390625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G010082P05AtanP4 : Rat := ((945437857248993189332230802187871081432165027598627263873900581577860824062890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G010082P05AtanP5 : Rat := ((165783473762562069225793832095085611218729089414793483410086275751070335031931456866508159123525390625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G010082P05AtanP6 : Rat := ((29070297917575136635133507183476042116860382306804807235717779641932704280322851087521585925420533340189871612402587890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G010082P05AtanH6_exact : hsum (-q11EdgeS000G010082P05AtanDown ^ 2) 6 0 = q11EdgeS000G010082P05AtanH6 := by
  have hBridge1 : q11EdgeS000G010082P05AtanDown = N3.frac (13242016465) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13242016465 : Int) * (13242016465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (175351000059331096225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082P05AtanDown * q11EdgeS000G010082P05AtanDown) = N3.frac (175351000059331096225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P05AtanDown ^ 2) = (q11EdgeS000G010082P05AtanDown * q11EdgeS000G010082P05AtanDown) := pow_two q11EdgeS000G010082P05AtanDown
  have hBridge8 : (q11EdgeS000G010082P05AtanDown ^ 2) = N3.frac (175351000059331096225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P05AtanDown ^ 2)) = N3.frac (-175351000059331096225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (175351000059331096225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G010082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G010082P05AtanH5_exact : hsum (-q11EdgeS000G010082P05AtanDown ^ 2) 5 1 = q11EdgeS000G010082P05AtanH5 := by
  have hBridge1 : q11EdgeS000G010082P05AtanDown = N3.frac (13242016465) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13242016465 : Int) * (13242016465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (175351000059331096225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082P05AtanDown * q11EdgeS000G010082P05AtanDown) = N3.frac (175351000059331096225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P05AtanDown ^ 2) = (q11EdgeS000G010082P05AtanDown * q11EdgeS000G010082P05AtanDown) := pow_two q11EdgeS000G010082P05AtanDown
  have hBridge8 : (q11EdgeS000G010082P05AtanDown ^ 2) = N3.frac (175351000059331096225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P05AtanDown ^ 2)) = N3.frac (-175351000059331096225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (175351000059331096225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-175351000059331096225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G010082P05AtanDown ^ 2)) * q11EdgeS000G010082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G010082P05AtanDown ^ 2)) * q11EdgeS000G010082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G010082P05AtanDown ^ 2)) * q11EdgeS000G010082P05AtanH6)) = q11EdgeS000G010082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082P05AtanDown ^ 2) 5 0 q11EdgeS000G010082P05AtanH6 q11EdgeS000G010082P05AtanH5 q11EdgeS000G010082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5f2249e6de8d55b6 : q11EdgeS000G010082P05AtanH4 = N3.frac (13296605856760386941901911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G010082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P05AtanH4_exact : hsum (-q11EdgeS000G010082P05AtanDown ^ 2) 4 2 = q11EdgeS000G010082P05AtanH4 := by
  have hBridge1 : q11EdgeS000G010082P05AtanDown = N3.frac (13242016465) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13242016465 : Int) * (13242016465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (175351000059331096225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082P05AtanDown * q11EdgeS000G010082P05AtanDown) = N3.frac (175351000059331096225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P05AtanDown ^ 2) = (q11EdgeS000G010082P05AtanDown * q11EdgeS000G010082P05AtanDown) := pow_two q11EdgeS000G010082P05AtanDown
  have hBridge8 : (q11EdgeS000G010082P05AtanDown ^ 2) = N3.frac (175351000059331096225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P05AtanDown ^ 2)) = N3.frac (-175351000059331096225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (175351000059331096225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P05AtanH4 = N3.frac (13296605856760386941901911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5f2249e6de8d55b6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-175351000059331096225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-175351000059331096225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G010082P05AtanDown ^ 2)) * q11EdgeS000G010082P05AtanH5) = N3.frac (-175351000059331096225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-175351000059331096225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296605856760386941901911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G010082P05AtanDown ^ 2)) * q11EdgeS000G010082P05AtanH5)) = N3.frac (13296605856760386941901911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296605856760386941901911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296605856760386941901911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G010082P05AtanDown ^ 2)) * q11EdgeS000G010082P05AtanH5)) = q11EdgeS000G010082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082P05AtanDown ^ 2) 4 1 q11EdgeS000G010082P05AtanH5 q11EdgeS000G010082P05AtanH4 q11EdgeS000G010082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_19310bc7736ce3e8 : q11EdgeS000G010082P05AtanH3 = N3.frac (144672341083818745052479378901350764435574955052799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G010082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P05AtanH3_exact : hsum (-q11EdgeS000G010082P05AtanDown ^ 2) 3 3 = q11EdgeS000G010082P05AtanH3 := by
  have hBridge1 : q11EdgeS000G010082P05AtanDown = N3.frac (13242016465) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13242016465 : Int) * (13242016465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (175351000059331096225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082P05AtanDown * q11EdgeS000G010082P05AtanDown) = N3.frac (175351000059331096225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P05AtanDown ^ 2) = (q11EdgeS000G010082P05AtanDown * q11EdgeS000G010082P05AtanDown) := pow_two q11EdgeS000G010082P05AtanDown
  have hBridge8 : (q11EdgeS000G010082P05AtanDown ^ 2) = N3.frac (175351000059331096225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P05AtanDown ^ 2)) = N3.frac (-175351000059331096225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (175351000059331096225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P05AtanH3 = N3.frac (144672341083818745052479378901350764435574955052799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_19310bc7736ce3e8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082P05AtanH4 = N3.frac (13296605856760386941901911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5f2249e6de8d55b6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-175351000059331096225 : Int) * (13296605856760386941901911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-2331573134377692812202791080179215766052385975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082P05AtanDown ^ 2)) * q11EdgeS000G010082P05AtanH4) = N3.frac (-2331573134377692812202791080179215766052385975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-2331573134377692812202791080179215766052385975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144672341083818745052479378901350764435574955052799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G010082P05AtanDown ^ 2)) * q11EdgeS000G010082P05AtanH4)) = N3.frac (144672341083818745052479378901350764435574955052799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144672341083818745052479378901350764435574955052799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144672341083818745052479378901350764435574955052799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G010082P05AtanDown ^ 2)) * q11EdgeS000G010082P05AtanH4)) = q11EdgeS000G010082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082P05AtanDown ^ 2) 3 2 q11EdgeS000G010082P05AtanH4 q11EdgeS000G010082P05AtanH3 q11EdgeS000G010082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b2d402eebdb94c78 : q11EdgeS000G010082P05AtanH2 = N3.frac (1224298173692970479054456981103228040695451506630150599163670909158662585893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G010082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P05AtanH2_exact : hsum (-q11EdgeS000G010082P05AtanDown ^ 2) 2 4 = q11EdgeS000G010082P05AtanH2 := by
  have hBridge1 : q11EdgeS000G010082P05AtanDown = N3.frac (13242016465) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13242016465 : Int) * (13242016465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (175351000059331096225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082P05AtanDown * q11EdgeS000G010082P05AtanDown) = N3.frac (175351000059331096225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P05AtanDown ^ 2) = (q11EdgeS000G010082P05AtanDown * q11EdgeS000G010082P05AtanDown) := pow_two q11EdgeS000G010082P05AtanDown
  have hBridge8 : (q11EdgeS000G010082P05AtanDown ^ 2) = N3.frac (175351000059331096225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P05AtanDown ^ 2)) = N3.frac (-175351000059331096225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (175351000059331096225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P05AtanH2 = N3.frac (1224298173692970479054456981103228040695451506630150599163670909158662585893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b2d402eebdb94c78
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082P05AtanH3 = N3.frac (144672341083818745052479378901350764435574955052799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_19310bc7736ce3e8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-175351000059331096225 : Int) * (144672341083818745052479378901350764435574955052799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-25368439689972269353637382322898154598966780930667762920437667424583775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082P05AtanDown ^ 2)) * q11EdgeS000G010082P05AtanH3) = N3.frac (-25368439689972269353637382322898154598966780930667762920437667424583775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-25368439689972269353637382322898154598966780930667762920437667424583775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224298173692970479054456981103228040695451506630150599163670909158662585893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G010082P05AtanDown ^ 2)) * q11EdgeS000G010082P05AtanH3)) = N3.frac (1224298173692970479054456981103228040695451506630150599163670909158662585893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224298173692970479054456981103228040695451506630150599163670909158662585893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224298173692970479054456981103228040695451506630150599163670909158662585893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G010082P05AtanDown ^ 2)) * q11EdgeS000G010082P05AtanH3)) = q11EdgeS000G010082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082P05AtanDown ^ 2) 2 3 q11EdgeS000G010082P05AtanH3 q11EdgeS000G010082P05AtanH2 q11EdgeS000G010082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8978b5e9ca2efc34 : q11EdgeS000G010082P05AtanH1 = N3.frac (493370068915904654029405184628928079178359755315050845140371882697277336294061077197969057100238271) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G010082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P05AtanH1_exact : hsum (-q11EdgeS000G010082P05AtanDown ^ 2) 1 5 = q11EdgeS000G010082P05AtanH1 := by
  have hBridge1 : q11EdgeS000G010082P05AtanDown = N3.frac (13242016465) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13242016465 : Int) * (13242016465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (175351000059331096225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082P05AtanDown * q11EdgeS000G010082P05AtanDown) = N3.frac (175351000059331096225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P05AtanDown ^ 2) = (q11EdgeS000G010082P05AtanDown * q11EdgeS000G010082P05AtanDown) := pow_two q11EdgeS000G010082P05AtanDown
  have hBridge8 : (q11EdgeS000G010082P05AtanDown ^ 2) = N3.frac (175351000059331096225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P05AtanDown ^ 2)) = N3.frac (-175351000059331096225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (175351000059331096225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P05AtanH1 = N3.frac (493370068915904654029405184628928079178359755315050845140371882697277336294061077197969057100238271) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8978b5e9ca2efc34
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082P05AtanH2 = N3.frac (1224298173692970479054456981103228040695451506630150599163670909158662585893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b2d402eebdb94c78
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-175351000059331096225 : Int) * (1224298173692970479054456981103228040695451506630150599163670909158662585893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-42936381825575003844829496238459294864989349335944717394728709655420361266889857335184982110785 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082P05AtanDown ^ 2)) * q11EdgeS000G010082P05AtanH2) = N3.frac (-42936381825575003844829496238459294864989349335944717394728709655420361266889857335184982110785) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-42936381825575003844829496238459294864989349335944717394728709655420361266889857335184982110785 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493370068915904654029405184628928079178359755315050845140371882697277336294061077197969057100238271 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G010082P05AtanDown ^ 2)) * q11EdgeS000G010082P05AtanH2)) = N3.frac (493370068915904654029405184628928079178359755315050845140371882697277336294061077197969057100238271) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493370068915904654029405184628928079178359755315050845140371882697277336294061077197969057100238271 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493370068915904654029405184628928079178359755315050845140371882697277336294061077197969057100238271 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G010082P05AtanDown ^ 2)) * q11EdgeS000G010082P05AtanH2)) = q11EdgeS000G010082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082P05AtanDown ^ 2) 1 4 q11EdgeS000G010082P05AtanH2 q11EdgeS000G010082P05AtanH1 q11EdgeS000G010082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_43f15fc95c414487 : q11EdgeS000G010082P05AtanH0 = N3.frac (1789412652579243907647529891549096217769885377046413309229320459995782160801669851400211314128336673448521390420786884282593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G010082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P05AtanH0_exact : hsum (-q11EdgeS000G010082P05AtanDown ^ 2) 0 6 = q11EdgeS000G010082P05AtanH0 := by
  have hBridge1 : q11EdgeS000G010082P05AtanDown = N3.frac (13242016465) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13242016465 : Int) * (13242016465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (175351000059331096225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082P05AtanDown * q11EdgeS000G010082P05AtanDown) = N3.frac (175351000059331096225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082P05AtanDown ^ 2) = (q11EdgeS000G010082P05AtanDown * q11EdgeS000G010082P05AtanDown) := pow_two q11EdgeS000G010082P05AtanDown
  have hBridge8 : (q11EdgeS000G010082P05AtanDown ^ 2) = N3.frac (175351000059331096225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082P05AtanDown ^ 2)) = N3.frac (-175351000059331096225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (175351000059331096225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082P05AtanH0 = N3.frac (1789412652579243907647529891549096217769885377046413309229320459995782160801669851400211314128336673448521390420786884282593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_43f15fc95c414487
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082P05AtanH1 = N3.frac (493370068915904654029405184628928079178359755315050845140371882697277336294061077197969057100238271) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8978b5e9ca2efc34
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-175351000059331096225 : Int) * (493370068915904654029405184628928079178359755315050845140371882697277336294061077197969057100238271 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-86512934983744984022094648991011140600737384238585162326474086886641256001096478132915694798843736559507756327128626975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082P05AtanDown ^ 2)) * q11EdgeS000G010082P05AtanH1) = N3.frac (-86512934983744984022094648991011140600737384238585162326474086886641256001096478132915694798843736559507756327128626975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-86512934983744984022094648991011140600737384238585162326474086886641256001096478132915694798843736559507756327128626975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1789412652579243907647529891549096217769885377046413309229320459995782160801669851400211314128336673448521390420786884282593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G010082P05AtanDown ^ 2)) * q11EdgeS000G010082P05AtanH1)) = N3.frac (1789412652579243907647529891549096217769885377046413309229320459995782160801669851400211314128336673448521390420786884282593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1789412652579243907647529891549096217769885377046413309229320459995782160801669851400211314128336673448521390420786884282593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1789412652579243907647529891549096217769885377046413309229320459995782160801669851400211314128336673448521390420786884282593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G010082P05AtanDown ^ 2)) * q11EdgeS000G010082P05AtanH1)) = q11EdgeS000G010082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082P05AtanDown ^ 2) 0 5 q11EdgeS000G010082P05AtanH1 q11EdgeS000G010082P05AtanH0 q11EdgeS000G010082P05AtanH1_exact hBridge33
theorem q11EdgeS000G010082P05AtanP0_exact : (q11EdgeS000G010082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G010082P05AtanP0 := by
  have hBridge1 : q11EdgeS000G010082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G010082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d5ce6fc556ffdcfa : q11EdgeS000G010082P05AtanP1 = N3.frac (175351000059331096225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G010082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P05AtanP1_exact : (q11EdgeS000G010082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G010082P05AtanP1 := by
  have hBridge1 : q11EdgeS000G010082P05AtanP1 = N3.frac (175351000059331096225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d5ce6fc556ffdcfa
  have hBridge2 : q11EdgeS000G010082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G010082P05AtanDown = N3.frac (13242016465) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13242016465 : Int) * (13242016465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (175351000059331096225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082P05AtanDown * q11EdgeS000G010082P05AtanDown) = N3.frac (175351000059331096225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P05AtanDown ^ 2) = (q11EdgeS000G010082P05AtanDown * q11EdgeS000G010082P05AtanDown) := pow_two q11EdgeS000G010082P05AtanDown
  have hBridge10 : (q11EdgeS000G010082P05AtanDown ^ 2) = N3.frac (175351000059331096225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (175351000059331096225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (175351000059331096225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P05AtanP0 * (q11EdgeS000G010082P05AtanDown ^ 2)) = N3.frac (175351000059331096225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (175351000059331096225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (175351000059331096225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082P05AtanP0 * (q11EdgeS000G010082P05AtanDown ^ 2)) = q11EdgeS000G010082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P05AtanDown ^ 2) 0 q11EdgeS000G010082P05AtanP0 q11EdgeS000G010082P05AtanP1 q11EdgeS000G010082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d8ecc0ca219a394e : q11EdgeS000G010082P05AtanP2 = N3.frac (30747973221807534111820128979260209250625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G010082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P05AtanP2_exact : (q11EdgeS000G010082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G010082P05AtanP2 := by
  have hBridge1 : q11EdgeS000G010082P05AtanP2 = N3.frac (30747973221807534111820128979260209250625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d8ecc0ca219a394e
  have hBridge2 : q11EdgeS000G010082P05AtanP1 = N3.frac (175351000059331096225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d5ce6fc556ffdcfa
  have hBridge3 : q11EdgeS000G010082P05AtanDown = N3.frac (13242016465) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13242016465 : Int) * (13242016465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (175351000059331096225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082P05AtanDown * q11EdgeS000G010082P05AtanDown) = N3.frac (175351000059331096225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P05AtanDown ^ 2) = (q11EdgeS000G010082P05AtanDown * q11EdgeS000G010082P05AtanDown) := pow_two q11EdgeS000G010082P05AtanDown
  have hBridge10 : (q11EdgeS000G010082P05AtanDown ^ 2) = N3.frac (175351000059331096225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (175351000059331096225 : Int) * (175351000059331096225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (30747973221807534111820128979260209250625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P05AtanP1 * (q11EdgeS000G010082P05AtanDown ^ 2)) = N3.frac (30747973221807534111820128979260209250625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30747973221807534111820128979260209250625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (30747973221807534111820128979260209250625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082P05AtanP1 * (q11EdgeS000G010082P05AtanDown ^ 2)) = q11EdgeS000G010082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P05AtanDown ^ 2) 1 q11EdgeS000G010082P05AtanP1 q11EdgeS000G010082P05AtanP2 q11EdgeS000G010082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2680facdd44aec1c : q11EdgeS000G010082P05AtanP3 = N3.frac (5391687854241483871988557511460626934666742879362467016390625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G010082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P05AtanP3_exact : (q11EdgeS000G010082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G010082P05AtanP3 := by
  have hBridge1 : q11EdgeS000G010082P05AtanP3 = N3.frac (5391687854241483871988557511460626934666742879362467016390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2680facdd44aec1c
  have hBridge2 : q11EdgeS000G010082P05AtanP2 = N3.frac (30747973221807534111820128979260209250625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d8ecc0ca219a394e
  have hBridge3 : q11EdgeS000G010082P05AtanDown = N3.frac (13242016465) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13242016465 : Int) * (13242016465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (175351000059331096225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082P05AtanDown * q11EdgeS000G010082P05AtanDown) = N3.frac (175351000059331096225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P05AtanDown ^ 2) = (q11EdgeS000G010082P05AtanDown * q11EdgeS000G010082P05AtanDown) := pow_two q11EdgeS000G010082P05AtanDown
  have hBridge10 : (q11EdgeS000G010082P05AtanDown ^ 2) = N3.frac (175351000059331096225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30747973221807534111820128979260209250625 : Int) * (175351000059331096225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5391687854241483871988557511460626934666742879362467016390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P05AtanP2 * (q11EdgeS000G010082P05AtanDown ^ 2)) = N3.frac (5391687854241483871988557511460626934666742879362467016390625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5391687854241483871988557511460626934666742879362467016390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5391687854241483871988557511460626934666742879362467016390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082P05AtanP2 * (q11EdgeS000G010082P05AtanDown ^ 2)) = q11EdgeS000G010082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P05AtanDown ^ 2) 2 q11EdgeS000G010082P05AtanP2 q11EdgeS000G010082P05AtanP3 q11EdgeS000G010082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f47cb4fed04fddda : q11EdgeS000G010082P05AtanP4 = N3.frac (945437857248993189332230802187871081432165027598627263873900581577860824062890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G010082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P05AtanP4_exact : (q11EdgeS000G010082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G010082P05AtanP4 := by
  have hBridge1 : q11EdgeS000G010082P05AtanP4 = N3.frac (945437857248993189332230802187871081432165027598627263873900581577860824062890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f47cb4fed04fddda
  have hBridge2 : q11EdgeS000G010082P05AtanP3 = N3.frac (5391687854241483871988557511460626934666742879362467016390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2680facdd44aec1c
  have hBridge3 : q11EdgeS000G010082P05AtanDown = N3.frac (13242016465) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13242016465 : Int) * (13242016465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (175351000059331096225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082P05AtanDown * q11EdgeS000G010082P05AtanDown) = N3.frac (175351000059331096225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P05AtanDown ^ 2) = (q11EdgeS000G010082P05AtanDown * q11EdgeS000G010082P05AtanDown) := pow_two q11EdgeS000G010082P05AtanDown
  have hBridge10 : (q11EdgeS000G010082P05AtanDown ^ 2) = N3.frac (175351000059331096225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5391687854241483871988557511460626934666742879362467016390625 : Int) * (175351000059331096225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (945437857248993189332230802187871081432165027598627263873900581577860824062890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P05AtanP3 * (q11EdgeS000G010082P05AtanDown ^ 2)) = N3.frac (945437857248993189332230802187871081432165027598627263873900581577860824062890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (945437857248993189332230802187871081432165027598627263873900581577860824062890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (945437857248993189332230802187871081432165027598627263873900581577860824062890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082P05AtanP3 * (q11EdgeS000G010082P05AtanDown ^ 2)) = q11EdgeS000G010082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P05AtanDown ^ 2) 3 q11EdgeS000G010082P05AtanP3 q11EdgeS000G010082P05AtanP4 q11EdgeS000G010082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_fed296d73e2b5d18 : q11EdgeS000G010082P05AtanP5 = N3.frac (165783473762562069225793832095085611218729089414793483410086275751070335031931456866508159123525390625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G010082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P05AtanP5_exact : (q11EdgeS000G010082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G010082P05AtanP5 := by
  have hBridge1 : q11EdgeS000G010082P05AtanP5 = N3.frac (165783473762562069225793832095085611218729089414793483410086275751070335031931456866508159123525390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fed296d73e2b5d18
  have hBridge2 : q11EdgeS000G010082P05AtanP4 = N3.frac (945437857248993189332230802187871081432165027598627263873900581577860824062890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f47cb4fed04fddda
  have hBridge3 : q11EdgeS000G010082P05AtanDown = N3.frac (13242016465) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13242016465 : Int) * (13242016465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (175351000059331096225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082P05AtanDown * q11EdgeS000G010082P05AtanDown) = N3.frac (175351000059331096225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P05AtanDown ^ 2) = (q11EdgeS000G010082P05AtanDown * q11EdgeS000G010082P05AtanDown) := pow_two q11EdgeS000G010082P05AtanDown
  have hBridge10 : (q11EdgeS000G010082P05AtanDown ^ 2) = N3.frac (175351000059331096225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (945437857248993189332230802187871081432165027598627263873900581577860824062890625 : Int) * (175351000059331096225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (165783473762562069225793832095085611218729089414793483410086275751070335031931456866508159123525390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P05AtanP4 * (q11EdgeS000G010082P05AtanDown ^ 2)) = N3.frac (165783473762562069225793832095085611218729089414793483410086275751070335031931456866508159123525390625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (165783473762562069225793832095085611218729089414793483410086275751070335031931456866508159123525390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (165783473762562069225793832095085611218729089414793483410086275751070335031931456866508159123525390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082P05AtanP4 * (q11EdgeS000G010082P05AtanDown ^ 2)) = q11EdgeS000G010082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P05AtanDown ^ 2) 4 q11EdgeS000G010082P05AtanP4 q11EdgeS000G010082P05AtanP5 q11EdgeS000G010082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a65e458a037e08ab : q11EdgeS000G010082P05AtanP6 = N3.frac (29070297917575136635133507183476042116860382306804807235717779641932704280322851087521585925420533340189871612402587890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G010082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P05AtanP6_exact : (q11EdgeS000G010082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G010082P05AtanP6 := by
  have hBridge1 : q11EdgeS000G010082P05AtanP6 = N3.frac (29070297917575136635133507183476042116860382306804807235717779641932704280322851087521585925420533340189871612402587890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a65e458a037e08ab
  have hBridge2 : q11EdgeS000G010082P05AtanP5 = N3.frac (165783473762562069225793832095085611218729089414793483410086275751070335031931456866508159123525390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fed296d73e2b5d18
  have hBridge3 : q11EdgeS000G010082P05AtanDown = N3.frac (13242016465) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13242016465 : Int) * (13242016465 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (175351000059331096225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082P05AtanDown * q11EdgeS000G010082P05AtanDown) = N3.frac (175351000059331096225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082P05AtanDown ^ 2) = (q11EdgeS000G010082P05AtanDown * q11EdgeS000G010082P05AtanDown) := pow_two q11EdgeS000G010082P05AtanDown
  have hBridge10 : (q11EdgeS000G010082P05AtanDown ^ 2) = N3.frac (175351000059331096225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (165783473762562069225793832095085611218729089414793483410086275751070335031931456866508159123525390625 : Int) * (175351000059331096225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (29070297917575136635133507183476042116860382306804807235717779641932704280322851087521585925420533340189871612402587890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082P05AtanP5 * (q11EdgeS000G010082P05AtanDown ^ 2)) = N3.frac (29070297917575136635133507183476042116860382306804807235717779641932704280322851087521585925420533340189871612402587890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29070297917575136635133507183476042116860382306804807235717779641932704280322851087521585925420533340189871612402587890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (29070297917575136635133507183476042116860382306804807235717779641932704280322851087521585925420533340189871612402587890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082P05AtanP5 * (q11EdgeS000G010082P05AtanDown ^ 2)) = q11EdgeS000G010082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082P05AtanDown ^ 2) 5 q11EdgeS000G010082P05AtanP5 q11EdgeS000G010082P05AtanP6 q11EdgeS000G010082P05AtanP5_exact hBridge19
def q11EdgeS000G010082P05AtanSeries : QI := ⟨((372398251157017210271134308108224114601565175197767817209829892351631861879601210697587686655579428366046289645780599821163564634528764349237359907824496045435 : Rat) / (9009 * 2 ^ 520)), ((372398251185141042960931615660558966486220475575019979021837160724832352413725578437615073963782125836026377565699138764353169167950254254369608054643493147269 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G010082P05AtanShifted : QI := ⟨((372398251157017210271134308108224114601565175197767817209829892351631861879601210697587686655579428366046289645780599821163564634528764349237359907824496045435 : Rat) / (9009 * 2 ^ 520)), ((372398251185141042960931615660558966486220475575019979021837160724832352413725578437615073963782125836026377565699138764353169167950254254369608054643493147269 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G010082P05AtanPositive : QI := ⟨((4596759930929112149689268063374005998445535031225962416239322788354997640392210947202093897482579425154586877959189460171150956200776846799166572719369201106369846953020999307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4596759930931794247395529670816158642525729043021441507935867256750295462068199256203972043049164623166358121762854254059020386810168642675695630042972126904032839292363749749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G010082P05AtanValue : QI := ⟨((1713867449895 : Rat) / 1099511627776), ((1713867449897 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_253a8ccab9a32e63 : q11EdgeS000G010082P05AtanSeries.lo = N3.frac (372398251157017210271134308108224114601565175197767817209829892351631861879601210697587686655579428366046289645780599821163564634528764349237359907824496045435) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_89e4ccf03d56ca40 : q11EdgeS000G010082P05AtanSeries.hi = N3.frac (372398251185141042960931615660558966486220475575019979021837160724832352413725578437615073963782125836026377565699138764353169167950254254369608054643493147269) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P05AtanSeries_exact : atser q11EdgeS000G010082P05AtanRatio = q11EdgeS000G010082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G010082P05AtanRatio q11EdgeS000G010082P05AtanDown q11EdgeS000G010082P05AtanUp q11EdgeS000G010082P05AtanH0 q11EdgeS000G010082P05AtanP6 q11EdgeS000G010082P05AtanSeries
    q11EdgeS000G010082P05AtanDown_exact q11EdgeS000G010082P05AtanUp_exact q11EdgeS000G010082P05AtanH0_exact q11EdgeS000G010082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P05AtanDown = N3.frac (13242016465) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G010082P05AtanUp = N3.frac (6621008233) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G010082P05AtanH0 = N3.frac (1789412652579243907647529891549096217769885377046413309229320459995782160801669851400211314128336673448521390420786884282593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_43f15fc95c414487
  have hBridge7 : q11EdgeS000G010082P05AtanP6 = N3.frac (29070297917575136635133507183476042116860382306804807235717779641932704280322851087521585925420533340189871612402587890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a65e458a037e08ab
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (13242016465 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13242016465 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G010082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (13242016465 : Int) * (1789412652579243907647529891549096217769885377046413309229320459995782160801669851400211314128336673448521390420786884282593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (23695431808133672542319530240472796471578047744011338110009797992025521203888989771735701526166721352868648581856753199926146218893745 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G010082P05AtanDown * q11EdgeS000G010082P05AtanH0) = N3.frac (23695431808133672542319530240472796471578047744011338110009797992025521203888989771735701526166721352868648581856753199926146218893745) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (13242016465 : Int) * (29070297917575136635133507183476042116860382306804807235717779641932704280322851087521585925420533340189871612402587890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (384949363666985172197062599596785525644498636612903938956525974111714674502011169616703996867330964539875726117671167056265869140625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G010082P05AtanDown * q11EdgeS000G010082P05AtanP6) = N3.frac (384949363666985172197062599596785525644498636612903938956525974111714674502011169616703996867330964539875726117671167056265869140625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (384949363666985172197062599596785525644498636612903938956525974111714674502011169616703996867330964539875726117671167056265869140625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (384949363666985172197062599596785525644498636612903938956525974111714674502011169616703996867330964539875726117671167056265869140625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G010082P05AtanDown * q11EdgeS000G010082P05AtanP6) / (13 : Rat)) = N3.frac (384949363666985172197062599596785525644498636612903938956525974111714674502011169616703996867330964539875726117671167056265869140625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((23695431808133672542319530240472796471578047744011338110009797992025521203888989771735701526166721352868648581856753199926146218893745 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (384949363666985172197062599596785525644498636612903938956525974111714674502011169616703996867330964539875726117671167056265869140625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (372398251157017210271134308108224114601565175197767817209829892351631861879601210697587686655579428366046289645780599821163564634528764349237359907824496045435 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G010082P05AtanDown * q11EdgeS000G010082P05AtanH0) - ((q11EdgeS000G010082P05AtanDown * q11EdgeS000G010082P05AtanP6) / (13 : Rat))) = N3.frac (372398251157017210271134308108224114601565175197767817209829892351631861879601210697587686655579428366046289645780599821163564634528764349237359907824496045435) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((23695431808133672542319530240472796471578047744011338110009797992025521203888989771735701526166721352868648581856753199926146218893745 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (384949363666985172197062599596785525644498636612903938956525974111714674502011169616703996867330964539875726117671167056265869140625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (372398251157017210271134841648042157043013840326530858354568435626742207364460604442587805492118288153527378397520257941880416902285163441474899892319124951685 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G010082P05AtanDown * q11EdgeS000G010082P05AtanH0) + ((q11EdgeS000G010082P05AtanDown * q11EdgeS000G010082P05AtanP6) / (13 : Rat))) = N3.frac (372398251157017210271134841648042157043013840326530858354568435626742207364460604442587805492118288153527378397520257941880416902285163441474899892319124951685) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6621008233 : Int) * 1099511627776 - (13242016465 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G010082P05AtanUp - q11EdgeS000G010082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((372398251157017210271134841648042157043013840326530858354568435626742207364460604442587805492118288153527378397520257941880416902285163441474899892319124951685 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (372398251185141042960931615660558966486220475575019979021837160724832352413725578437615073963782125836026377565699138764353169167950254254369608054643493147269 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G010082P05AtanDown * q11EdgeS000G010082P05AtanH0) + ((q11EdgeS000G010082P05AtanDown * q11EdgeS000G010082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G010082P05AtanUp - q11EdgeS000G010082P05AtanDown)) = N3.frac (372398251185141042960931615660558966486220475575019979021837160724832352413725578437615073963782125836026377565699138764353169167950254254369608054643493147269) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G010082P05AtanSeries.lo = N3.frac (372398251157017210271134308108224114601565175197767817209829892351631861879601210697587686655579428366046289645780599821163564634528764349237359907824496045435) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_253a8ccab9a32e63
  have hBridge52 : q11EdgeS000G010082P05AtanSeries.hi = N3.frac (372398251185141042960931615660558966486220475575019979021837160724832352413725578437615073963782125836026377565699138764353169167950254254369608054643493147269) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_89e4ccf03d56ca40
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (372398251157017210271134308108224114601565175197767817209829892351631861879601210697587686655579428366046289645780599821163564634528764349237359907824496045435 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (372398251157017210271134308108224114601565175197767817209829892351631861879601210697587686655579428366046289645780599821163564634528764349237359907824496045435 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G010082P05AtanDown * q11EdgeS000G010082P05AtanH0) - ((q11EdgeS000G010082P05AtanDown * q11EdgeS000G010082P05AtanP6) / (13 : Rat))) = q11EdgeS000G010082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (372398251185141042960931615660558966486220475575019979021837160724832352413725578437615073963782125836026377565699138764353169167950254254369608054643493147269 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (372398251185141042960931615660558966486220475575019979021837160724832352413725578437615073963782125836026377565699138764353169167950254254369608054643493147269 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G010082P05AtanDown * q11EdgeS000G010082P05AtanH0) + ((q11EdgeS000G010082P05AtanDown * q11EdgeS000G010082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G010082P05AtanUp - q11EdgeS000G010082P05AtanDown)) = q11EdgeS000G010082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_33c8797daedb73db : q11EdgeS000G010082P05AtanShifted.lo = N3.frac (372398251157017210271134308108224114601565175197767817209829892351631861879601210697587686655579428366046289645780599821163564634528764349237359907824496045435) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_53f4165b6cbd7d2c : q11EdgeS000G010082P05AtanShifted.hi = N3.frac (372398251185141042960931615660558966486220475575019979021837160724832352413725578437615073963782125836026377565699138764353169167950254254369608054643493147269) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P05AtanShifted_exact : atanS q11EdgeS000G010082P05AtanReduced = q11EdgeS000G010082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G010082P05AtanReduced q11EdgeS000G010082P05AtanRatio q11EdgeS000G010082P05AtanIndex q11EdgeS000G010082P05AtanSeries q11EdgeS000G010082P05AtanShifted
    q11EdgeS000G010082P05AtanIndex_exact q11EdgeS000G010082P05AtanRatio_exact q11EdgeS000G010082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P05AtanSeries.lo = N3.frac (372398251157017210271134308108224114601565175197767817209829892351631861879601210697587686655579428366046289645780599821163564634528764349237359907824496045435) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_253a8ccab9a32e63
  have hBridge5 : q11EdgeS000G010082P05AtanSeries.hi = N3.frac (372398251185141042960931615660558966486220475575019979021837160724832352413725578437615073963782125836026377565699138764353169167950254254369608054643493147269) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_89e4ccf03d56ca40
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (372398251157017210271134308108224114601565175197767817209829892351631861879601210697587686655579428366046289645780599821163564634528764349237359907824496045435 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (372398251157017210271134308108224114601565175197767817209829892351631861879601210697587686655579428366046289645780599821163564634528764349237359907824496045435 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G010082P05AtanSeries.lo) = N3.frac (372398251157017210271134308108224114601565175197767817209829892351631861879601210697587686655579428366046289645780599821163564634528764349237359907824496045435) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (372398251185141042960931615660558966486220475575019979021837160724832352413725578437615073963782125836026377565699138764353169167950254254369608054643493147269 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (372398251185141042960931615660558966486220475575019979021837160724832352413725578437615073963782125836026377565699138764353169167950254254369608054643493147269 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G010082P05AtanSeries.hi) = N3.frac (372398251185141042960931615660558966486220475575019979021837160724832352413725578437615073963782125836026377565699138764353169167950254254369608054643493147269) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G010082P05AtanShifted.lo = N3.frac (372398251157017210271134308108224114601565175197767817209829892351631861879601210697587686655579428366046289645780599821163564634528764349237359907824496045435) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_33c8797daedb73db
  have hBridge17 : q11EdgeS000G010082P05AtanShifted.hi = N3.frac (372398251185141042960931615660558966486220475575019979021837160724832352413725578437615073963782125836026377565699138764353169167950254254369608054643493147269) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_53f4165b6cbd7d2c
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (372398251157017210271134308108224114601565175197767817209829892351631861879601210697587686655579428366046289645780599821163564634528764349237359907824496045435 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (372398251157017210271134308108224114601565175197767817209829892351631861879601210697587686655579428366046289645780599821163564634528764349237359907824496045435 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G010082P05AtanSeries.lo) = q11EdgeS000G010082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (372398251185141042960931615660558966486220475575019979021837160724832352413725578437615073963782125836026377565699138764353169167950254254369608054643493147269 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (372398251185141042960931615660558966486220475575019979021837160724832352413725578437615073963782125836026377565699138764353169167950254254369608054643493147269 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G010082P05AtanSeries.hi) = q11EdgeS000G010082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G010082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9f1126b2a8a2db43 : q11EdgeS000G010082P05AtanPositive.lo = N3.frac (4596759930929112149689268063374005998445535031225962416239322788354997640392210947202093897482579425154586877959189460171150956200776846799166572719369201106369846953020999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_62e0b5e73eb76df3 : q11EdgeS000G010082P05AtanPositive.hi = N3.frac (4596759930931794247395529670816158642525729043021441507935867256750295462068199256203972043049164623166358121762854254059020386810168642675695630042972126904032839292363749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082P05AtanPositive_exact : atanP q11EdgeS000G010082P05AtanMagnitude = q11EdgeS000G010082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G010082P05AtanMagnitude q11EdgeS000G010082P05AtanReduced q11EdgeS000G010082P05AtanShifted q11EdgeS000G010082P05AtanPositive
    q11EdgeS000G010082P05AtanReduced_exact q11EdgeS000G010082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P05AtanMagnitude = N3.frac (3828333763722435998773) (46106705425000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (46106705425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46106705424999999999 rfl
  have hInt7 : (1 : Int) * 46106705425000000000 < (3828333763722435998773 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3782227058297435998772 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G010082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G010082P05AtanShifted.lo = N3.frac (372398251157017210271134308108224114601565175197767817209829892351631861879601210697587686655579428366046289645780599821163564634528764349237359907824496045435) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_33c8797daedb73db
  have hBridge24 : q11EdgeS000G010082P05AtanShifted.hi = N3.frac (372398251185141042960931615660558966486220475575019979021837160724832352413725578437615073963782125836026377565699138764353169167950254254369608054643493147269) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_53f4165b6cbd7d2c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (372398251185141042960931615660558966486220475575019979021837160724832352413725578437615073963782125836026377565699138764353169167950254254369608054643493147269 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4596759930929112149689268063374005998445535031225962416239322788354997640392210947202093897482579425154586877959189460171150956200776846799166572719369201106369846953020999307 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G010082P05AtanShifted.hi) = N3.frac (4596759930929112149689268063374005998445535031225962416239322788354997640392210947202093897482579425154586877959189460171150956200776846799166572719369201106369846953020999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (372398251157017210271134308108224114601565175197767817209829892351631861879601210697587686655579428366046289645780599821163564634528764349237359907824496045435 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4596759930931794247395529670816158642525729043021441507935867256750295462068199256203972043049164623166358121762854254059020386810168642675695630042972126904032839292363749749 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G010082P05AtanShifted.lo) = N3.frac (4596759930931794247395529670816158642525729043021441507935867256750295462068199256203972043049164623166358121762854254059020386810168642675695630042972126904032839292363749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G010082P05AtanPositive.lo = N3.frac (4596759930929112149689268063374005998445535031225962416239322788354997640392210947202093897482579425154586877959189460171150956200776846799166572719369201106369846953020999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f1126b2a8a2db43
  have hBridge46 : q11EdgeS000G010082P05AtanPositive.hi = N3.frac (4596759930931794247395529670816158642525729043021441507935867256750295462068199256203972043049164623166358121762854254059020386810168642675695630042972126904032839292363749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_62e0b5e73eb76df3
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4596759930929112149689268063374005998445535031225962416239322788354997640392210947202093897482579425154586877959189460171150956200776846799166572719369201106369846953020999307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4596759930929112149689268063374005998445535031225962416239322788354997640392210947202093897482579425154586877959189460171150956200776846799166572719369201106369846953020999307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G010082P05AtanShifted.hi) = q11EdgeS000G010082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4596759930931794247395529670816158642525729043021441507935867256750295462068199256203972043049164623166358121762854254059020386810168642675695630042972126904032839292363749749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4596759930931794247395529670816158642525729043021441507935867256750295462068199256203972043049164623166358121762854254059020386810168642675695630042972126904032839292363749749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G010082P05AtanShifted.lo) = q11EdgeS000G010082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G010082P05AtanValue_exact : atanI q11EdgeS000G010082P05AtanArgument = q11EdgeS000G010082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G010082P05AtanArgument q11EdgeS000G010082P05AtanMagnitude q11EdgeS000G010082P05AtanPositive q11EdgeS000G010082P05AtanValue
    q11EdgeS000G010082P05AtanMagnitude_exact q11EdgeS000G010082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P05AtanArgument = N3.frac (3828333763722435998773) (46106705425000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (46106705425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46106705424999999999 rfl
  have hInt7 : (0 : Int) * 46106705425000000000 ≤ (3828333763722435998773 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3828333763722435998773 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G010082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G010082P05AtanPositive.lo = N3.frac (4596759930929112149689268063374005998445535031225962416239322788354997640392210947202093897482579425154586877959189460171150956200776846799166572719369201106369846953020999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f1126b2a8a2db43
  have hBridge10 : q11EdgeS000G010082P05AtanPositive.hi = N3.frac (4596759930931794247395529670816158642525729043021441507935867256750295462068199256203972043049164623166358121762854254059020386810168642675695630042972126904032839292363749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_62e0b5e73eb76df3
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1713867449895 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4596759930929112149689268063374005998445535031225962416239322788354997640392210947202093897482579425154586877959189460171150956200776846799166572719369201106369846953020999307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 378677713536127017094359641099811617783885296209828596351493232987192449123488877580455284833905019228451263661745674378204182187579421518474922368558577600112748749737951232 rfl
  have hInt13 : (4596759930929112149689268063374005998445535031225962416239322788354997640392210947202093897482579425154586877959189460171150956200776846799166572719369201106369846953020999307 : Int) * 1099511627776 < ((1713867449895 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2570319885117507193600522956772172458448087523070368472494003960530614488057482428913882741342502035948782550068773193593999644234608729083268748136710260799887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G010082P05AtanPositive.lo) = N3.frac (1713867449895) 1099511627776 := root129_rdn_cert (1713867449895 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1713867449897 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4596759930931794247395529670816158642525729043021441507935867256750295462068199256203972043049164623166358121762854254059020386810168642675695630042972126904032839292363749749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 378677729748468712815046493304315732686872985971205407188490574742267596143231244202486118367377047566848731846080076288653473307779801754198180727869662905878453218101428223 rfl
  have hInt17 : (4596759930931794247395529670816158642525729043021441507935867256750295462068199256203972043049164623166358121762854254059020386810168642675695630042972126904032839292363749749 : Int) * 1099511627776 ≤ (1713867449897 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2570319868905165497879836104567668343545099833308991661657006618775539341037740062291851907809030007610385081884438791683550353114408348847545489777399175494121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G010082P05AtanPositive.hi) = N3.frac (1713867449897) 1099511627776 := root129_rup_cert (1713867449897 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G010082P05AtanValue.lo = N3.frac (1713867449895) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G010082P05AtanValue.hi = N3.frac (1713867449897) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1713867449895 : Int) * 1099511627776 = (1713867449895 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G010082P05AtanPositive.lo) = q11EdgeS000G010082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1713867449897 : Int) * 1099511627776 = (1713867449897 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G010082P05AtanPositive.hi) = q11EdgeS000G010082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G010082P05 : EV := ⟨⟨((-467269481449 : Rat) / 549755813888), ((-934538962895 : Rat) / 1099511627776)⟩, ⟨((468553128973 : Rat) / 1099511627776), ((234276564487 : Rat) / 549755813888)⟩, ⟨((1713867449895 : Rat) / 1099511627776), ((1713867449897 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G010082P05AtU_exact : edge q11EdgeS000G010082P05U q11EdgeS000G010082Y = q11EdgeS000G010082P05 := by
  refine q11Edge082_exact q11EdgeS000G010082P05U q11EdgeS000G010082Y q11EdgeS000G010082P05LogArgument q11EdgeS000G010082P05AtanArgument q11EdgeS000G010082P05LogValue q11EdgeS000G010082P05AtanValue q11EdgeS000G010082P05
    q11EdgeS000G010082P05LogArgument_exact q11EdgeS000G010082P05AtanArgument_exact q11EdgeS000G010082P05LogValue_exact q11EdgeS000G010082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082P05U = N3.frac (3828333763722435998773) (2500162150095165822500) := rfl
  have hBridge5 : q11EdgeS000G010082Y = N3.frac (18442682170000000) (1000064860038066329) := rfl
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
  have hInt17 : 0 < (2500162150095165822500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500162150095165822499 rfl
  have hInt18 : (0 : Int) * 2500162150095165822500 ≤ (3828333763722435998773 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3828333763722435998773 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G010082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000064860038066329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000064860038066328 rfl
  have hInt22 : (0 : Int) * 1000064860038066329 ≤ (18442682170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18442682170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G010082P05LogValue.lo = N3.frac (468553128973) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G010082P05LogValue.hi = N3.frac (234276564487) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (468553128973 : Int) * (1099511627776 : Int) = (468553128973 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P05LogValue.lo) = N3.frac (468553128973) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (234276564487 : Int) * (549755813888 : Int) = (234276564487 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P05LogValue.hi) = N3.frac (234276564487) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G010082P05AtanValue.lo = N3.frac (1713867449895) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G010082P05AtanValue.hi = N3.frac (1713867449897) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((468553128973 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-630958498803 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P05LogValue.lo) - (1 : Rat)) = N3.frac (-630958498803) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2500162150095165822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2748957355355079806805616885760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3828333763722435998773 : Int) * (-630958498803 : Int) * (2748957355355079806805616885760000 : Int) = (-2415519724475147118956058029968719 : Int) * 2500162150095165822500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G010082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P05LogValue.lo) - (1 : Rat))) = N3.frac (-2415519724475147118956058029968719) (2748957355355079806805616885760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8590491735484624396267552768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (18442682170000000 : Int) * (1713867449895 : Int) * (8590491735484624396267552768 : Int) = (246939942655639725563671875 : Int) * 1000064860038066329 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G010082Y * q11EdgeS000G010082P05AtanValue.lo) = N3.frac (246939942655639725563671875) (8590491735484624396267552768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2748957355355079806805616885760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8590491735484624396267552768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2748957355355079806805616885760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2415519724475147118956058029968719 : Int) * 8590491735484624396267552768 + (246939942655639725563671875 : Int) * 2748957355355079806805616885760000) * (2748957355355079806805616885760000 : Int) = (-2336498942825342406775683029968719 : Int) * 2748957355355079806805616885760000 * 8590491735484624396267552768 := rfl
  have hBridge57 : ((q11EdgeS000G010082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082P05AtanValue.lo)) = N3.frac (-2336498942825342406775683029968719) (2748957355355079806805616885760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((234276564487 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-315479249401 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P05LogValue.hi) - (1 : Rat)) = N3.frac (-315479249401) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2500162150095165822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1374478677677539903402808442880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3828333763722435998773 : Int) * (-315479249401 : Int) * (1374478677677539903402808442880000 : Int) = (-1207759862235659392596167796984973 : Int) * 2500162150095165822500 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G010082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P05LogValue.hi) - (1 : Rat))) = N3.frac (-1207759862235659392596167796984973) (1374478677677539903402808442880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8590491735484624396267552768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (18442682170000000 : Int) * (1713867449897 : Int) * (8590491735484624396267552768 : Int) = (246939942655927892472578125 : Int) * 1000064860038066329 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G010082Y * q11EdgeS000G010082P05AtanValue.hi) = N3.frac (246939942655927892472578125) (8590491735484624396267552768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1374478677677539903402808442880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8590491735484624396267552768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1374478677677539903402808442880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1207759862235659392596167796984973 : Int) * 8590491735484624396267552768 + (246939942655927892472578125 : Int) * 1374478677677539903402808442880000) * (1374478677677539903402808442880000 : Int) = (-1168249471410710929800555296984973 : Int) * 1374478677677539903402808442880000 * 8590491735484624396267552768 := rfl
  have hBridge77 : ((q11EdgeS000G010082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082P05AtanValue.hi)) = N3.frac (-1168249471410710929800555296984973) (1374478677677539903402808442880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2748957355355079806805616885760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-934538962898 : Int) * 2748957355355079806805616885760000 ≤ (-2336498942825342406775683029968719 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1569743049650626724140926480941056 rfl
  have hInt80 : (-2336498942825342406775683029968719 : Int) * 1099511627776 < ((-934538962898 : Int)+1) * 2748957355355079806805616885760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1179214305704453082664690404818943 rfl
  have hBridge81 : (rdn ((q11EdgeS000G010082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082P05AtanValue.lo))) = N3.frac (-934538962898) 1099511627776 := root129_rdn_cert (-934538962898 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1374478677677539903402808442880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-934538962895 : Int)-1) * 1374478677677539903402808442880000 < (-1168249471410710929800555296984973 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 191257772313601926181087139069951 rfl
  have hInt84 : (-1168249471410710929800555296984973 : Int) * 1099511627776 ≤ (-934538962895 : Int) * 1374478677677539903402808442880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1183220905363937977221721303810048 rfl
  have hBridge85 : (rup ((q11EdgeS000G010082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082P05AtanValue.hi))) = N3.frac (-934538962895) 1099511627776 := root129_rup_cert (-934538962895 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G010082P05.g.lo = N3.frac (-467269481449) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-934538962898 : Int) * 549755813888 = (-467269481449 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G010082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082P05AtanValue.lo))) = q11EdgeS000G010082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G010082P05.g.hi = N3.frac (-934538962895) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-934538962895 : Int) * 1099511627776 = (-934538962895 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G010082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082P05AtanValue.hi))) = q11EdgeS000G010082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G010082P05.l.lo = N3.frac (468553128973) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (468553128973 : Int) * 1099511627776 = (468553128973 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P05LogValue.lo) = q11EdgeS000G010082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G010082P05.l.hi = N3.frac (234276564487) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (234276564487 : Int) * 549755813888 = (234276564487 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082P05LogValue.hi) = q11EdgeS000G010082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G010082P05.a.lo = N3.frac (1713867449895) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1713867449895 : Int) * 1099511627776 = (1713867449895 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G010082P05AtanValue.lo = q11EdgeS000G010082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G010082P05.a.hi = N3.frac (1713867449897) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1713867449897 : Int) * 1099511627776 = (1713867449897 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G010082P05AtanValue.hi = q11EdgeS000G010082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G010082P05_exact : edge (q11EdgeS000G010082X - pinnedEdge 5) q11EdgeS000G010082Y = q11EdgeS000G010082P05 := by
  rw [q11EdgeS000G010082P05U_exact]
  exact q11EdgeS000G010082P05AtU_exact

end Li2Lean.P0.Q11Data
end
