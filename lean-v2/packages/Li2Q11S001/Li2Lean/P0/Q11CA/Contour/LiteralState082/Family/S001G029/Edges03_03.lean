/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G029.Coordinates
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
def q11EdgeS001G029082P03U : Rat := ((5559978376787958591 : Rat) / 3133896572770951250)
def q11EdgeS001G029082P03LogArgument : Rat := ((31059154916812617362548360173130705281 : Rat) / 9821307728825514143702595829876562500)
def q11EdgeS001G029082P03AtanArgument : Rat := ((1853326125595986197 : Rat) / 127277198125000000)
theorem q11EdgeS001G029082P03U_exact : q11EdgeS001G029082X - pinnedEdge 3 = q11EdgeS001G029082P03U := by
  have hBridge1 : q11EdgeS001G029082X = N3.frac (30074654939079212489) (12535586291083805000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3133896572770951250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((30074654939079212489 : Int) * 32 - (20 : Int) * 12535586291083805000) * (3133896572770951250 : Int) = (5559978376787958591 : Int) * 12535586291083805000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G029082X - pinnedEdge 3) = N3.frac (5559978376787958591) (3133896572770951250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G029082P03U = N3.frac (5559978376787958591) (3133896572770951250) := rfl
  have hInt9 : (3133896572770951250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3133896572770951250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5559978376787958591 : Int) * 3133896572770951250 = (5559978376787958591 : Int) * 3133896572770951250 := rfl
  have hBridge12 : (q11EdgeS001G029082X - pinnedEdge 3) = q11EdgeS001G029082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G029082P03LogArgument_exact : q11EdgeS001G029082P03U ^ 2 + q11EdgeS001G029082Y ^ 2 = q11EdgeS001G029082P03LogArgument := by
  have hBridge1 : q11EdgeS001G029082P03U = N3.frac (5559978376787958591) (3133896572770951250) := rfl
  have hInt2 : (3133896572770951250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (3133896572770951250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (9821307728825514143702595829876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5559978376787958591 : Int) * (5559978376787958591 : Int) * (9821307728825514143702595829876562500 : Int) = (30913359550349662830907735173130705281 : Int) * 3133896572770951250 * 3133896572770951250 := rfl
  have hBridge6 : (q11EdgeS001G029082P03U * q11EdgeS001G029082P03U) = N3.frac (30913359550349662830907735173130705281) (9821307728825514143702595829876562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P03U ^ 2) = (q11EdgeS001G029082P03U * q11EdgeS001G029082P03U) := pow_two q11EdgeS001G029082P03U
  have hBridge8 : (q11EdgeS001G029082P03U ^ 2) = N3.frac (30913359550349662830907735173130705281) (9821307728825514143702595829876562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082Y = N3.frac (305465275500000) (2507117258216761) := rfl
  have hInt10 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6285636946448329051969661331121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (305465275500000 : Int) * (305465275500000 : Int) * (6285636946448329051969661331121 : Int) = (93309034536290900250000000000 : Int) * 2507117258216761 * 2507117258216761 := rfl
  have hBridge14 : (q11EdgeS001G029082Y * q11EdgeS001G029082Y) = N3.frac (93309034536290900250000000000) (6285636946448329051969661331121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G029082Y ^ 2) = (q11EdgeS001G029082Y * q11EdgeS001G029082Y) := pow_two q11EdgeS001G029082Y
  have hBridge16 : (q11EdgeS001G029082Y ^ 2) = N3.frac (93309034536290900250000000000) (6285636946448329051969661331121) := hBridge15.trans hBridge14
  have hInt17 : (9821307728825514143702595829876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6285636946448329051969661331121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9821307728825514143702595829876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((30913359550349662830907735173130705281 : Int) * 6285636946448329051969661331121 + (93309034536290900250000000000 : Int) * 9821307728825514143702595829876562500) * (9821307728825514143702595829876562500 : Int) = (31059154916812617362548360173130705281 : Int) * 9821307728825514143702595829876562500 * 6285636946448329051969661331121 := rfl
  have hBridge21 : ((q11EdgeS001G029082P03U ^ 2) + (q11EdgeS001G029082Y ^ 2)) = N3.frac (31059154916812617362548360173130705281) (9821307728825514143702595829876562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G029082P03LogArgument = N3.frac (31059154916812617362548360173130705281) (9821307728825514143702595829876562500) := rfl
  have hInt23 : (9821307728825514143702595829876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9821307728825514143702595829876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31059154916812617362548360173130705281 : Int) * 9821307728825514143702595829876562500 = (31059154916812617362548360173130705281 : Int) * 9821307728825514143702595829876562500 := rfl
  have hBridge26 : ((q11EdgeS001G029082P03U ^ 2) + (q11EdgeS001G029082Y ^ 2)) = q11EdgeS001G029082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G029082P03AtanArgument_exact : q11EdgeS001G029082P03U / q11EdgeS001G029082Y = q11EdgeS001G029082P03AtanArgument := by
  have hBridge1 : q11EdgeS001G029082P03U = N3.frac (5559978376787958591) (3133896572770951250) := rfl
  have hBridge2 : q11EdgeS001G029082Y = N3.frac (305465275500000) (2507117258216761) := rfl
  have hInt3 : (3133896572770951250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (127277198125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (305465275500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5559978376787958591 : Int) * 2507117258216761 * (127277198125000000 : Int) = (1853326125595986197 : Int) * 3133896572770951250 * (305465275500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G029082P03U / q11EdgeS001G029082Y) = N3.frac (1853326125595986197) (127277198125000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G029082P03AtanArgument = N3.frac (1853326125595986197) (127277198125000000) := rfl
  have hInt10 : (127277198125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (127277198125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1853326125595986197 : Int) * 127277198125000000 = (1853326125595986197 : Int) * 127277198125000000 := rfl
  have hBridge13 : (q11EdgeS001G029082P03U / q11EdgeS001G029082Y) = q11EdgeS001G029082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G029082P03LogK : Int := 2
def q11EdgeS001G029082P03LogDown : Rat := ((434640463913 : Rat) / 549755813888)
def q11EdgeS001G029082P03LogUp : Rat := ((869280927827 : Rat) / 1099511627776)
def q11EdgeS001G029082P03LogY : Rat := ((-115115349975 : Rat) / 984396277801)
theorem q11EdgeS001G029082P03LogK_exact : logRed q11EdgeS001G029082P03LogArgument = q11EdgeS001G029082P03LogK := by
  have hBridge1 : q11EdgeS001G029082P03LogArgument = N3.frac (31059154916812617362548360173130705281) (9821307728825514143702595829876562500) := rfl
  have hInt2 : (9821307728825514143702595829876562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1575084287837725157243890468169706379 : Int) * 31059154916812617362548360173130705281 + (4981086862740996431126042900600941651 : Int) * 9821307728825514143702595829876562500 = 1 := rfl
  have hBridge4 : q11EdgeS001G029082P03LogArgument.num = (31059154916812617362548360173130705281 : Int) ∧ q11EdgeS001G029082P03LogArgument.den = (9821307728825514143702595829876562500 : Nat) := N3.canonical hInt2 (-1575084287837725157243890468169706379) (4981086862740996431126042900600941651) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 124 ≤ 31059154916812617362548360173130705281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (31059154916812617362548360173130705281 : Nat) < 2 ^ (124 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 31059154916812617362548360173130705281 = 124 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 122 ≤ 9821307728825514143702595829876562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (9821307728825514143702595829876562500 : Nat) < 2 ^ (122 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 9821307728825514143702595829876562500 = 122 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (9821307728825514143702595829876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (39285230915302056574810383319506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31059154916812617362548360173130705281 : Int) * 1 * (39285230915302056574810383319506250000 : Int) = (31059154916812617362548360173130705281 : Int) * 9821307728825514143702595829876562500 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G029082P03LogArgument / pow2z (2 : Int)) = N3.frac (31059154916812617362548360173130705281) (39285230915302056574810383319506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (39285230915302056574810383319506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39285230915302056574810383319506249999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (31059154916812617362548360173130705281 : Int) * 3 ≤ (4 : Int) * 39285230915302056574810383319506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63963458910770374211596452758632884157 rfl
  have hBridge42 : (q11EdgeS001G029082P03LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (39285230915302056574810383319506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39285230915302056574810383319506249999 rfl
  have hInt45 : (2 : Int) * 39285230915302056574810383319506250000 ≤ (31059154916812617362548360173130705281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14607002919833738938024313880379615843 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G029082P03LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (124 : Int) - 122 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G029082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G029082P03LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 31059154916812617362548360173130705281 : Int) - (Nat.log2 9821307728825514143702595829876562500 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G029082P03LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G029082P03LogDown_exact : rdn (q11EdgeS001G029082P03LogArgument / pow2z q11EdgeS001G029082P03LogK) = q11EdgeS001G029082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G029082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G029082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G029082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P03LogArgument = N3.frac (31059154916812617362548360173130705281) (9821307728825514143702595829876562500) := rfl
  have hInt10 : (9821307728825514143702595829876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (39285230915302056574810383319506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31059154916812617362548360173130705281 : Int) * 1 * (39285230915302056574810383319506250000 : Int) = (31059154916812617362548360173130705281 : Int) * 9821307728825514143702595829876562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P03LogArgument / pow2z q11EdgeS001G029082P03LogK) = N3.frac (31059154916812617362548360173130705281) (39285230915302056574810383319506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (39285230915302056574810383319506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (869280927826 : Int) * 39285230915302056574810383319506250000 ≤ (31059154916812617362548360173130705281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19163825473473841479364137313316985056 rfl
  have hInt18 : (31059154916812617362548360173130705281 : Int) * 1099511627776 < ((869280927826 : Int)+1) * 39285230915302056574810383319506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20121405441828215095446246006189264943 rfl
  have hBridge19 : (rdn (q11EdgeS001G029082P03LogArgument / pow2z q11EdgeS001G029082P03LogK)) = N3.frac (869280927826) 1099511627776 := root129_rdn_cert (869280927826 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G029082P03LogDown = N3.frac (434640463913) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (869280927826 : Int) * 549755813888 = (434640463913 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G029082P03LogArgument / pow2z q11EdgeS001G029082P03LogK)) = q11EdgeS001G029082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G029082P03LogUp_exact : rup (q11EdgeS001G029082P03LogArgument / pow2z q11EdgeS001G029082P03LogK) = q11EdgeS001G029082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G029082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G029082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G029082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P03LogArgument = N3.frac (31059154916812617362548360173130705281) (9821307728825514143702595829876562500) := rfl
  have hInt10 : (9821307728825514143702595829876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (39285230915302056574810383319506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31059154916812617362548360173130705281 : Int) * 1 * (39285230915302056574810383319506250000 : Int) = (31059154916812617362548360173130705281 : Int) * 9821307728825514143702595829876562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P03LogArgument / pow2z q11EdgeS001G029082P03LogK) = N3.frac (31059154916812617362548360173130705281) (39285230915302056574810383319506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (39285230915302056574810383319506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((869280927827 : Int)-1) * 39285230915302056574810383319506250000 < (31059154916812617362548360173130705281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19163825473473841479364137313316985055 rfl
  have hInt18 : (31059154916812617362548360173130705281 : Int) * 1099511627776 ≤ (869280927827 : Int) * 39285230915302056574810383319506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20121405441828215095446246006189264944 rfl
  have hBridge19 : (rup (q11EdgeS001G029082P03LogArgument / pow2z q11EdgeS001G029082P03LogK)) = N3.frac (869280927827) 1099511627776 := root129_rup_cert (869280927827 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G029082P03LogUp = N3.frac (869280927827) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (869280927827 : Int) * 1099511627776 = (869280927827 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G029082P03LogArgument / pow2z q11EdgeS001G029082P03LogK)) = q11EdgeS001G029082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G029082P03LogY_exact : logCoordinate q11EdgeS001G029082P03LogDown = q11EdgeS001G029082P03LogY := by
  have hBridge1 : q11EdgeS001G029082P03LogDown = N3.frac (434640463913) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((434640463913 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-115115349975 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G029082P03LogDown - (1 : Rat)) = N3.frac (-115115349975) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((434640463913 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (984396277801 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G029082P03LogDown + (1 : Rat)) = N3.frac (984396277801) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (984396277801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (984396277801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-115115349975 : Int) * 549755813888 * (984396277801 : Int) = (-115115349975 : Int) * 549755813888 * (984396277801 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G029082P03LogDown - (1 : Rat)) / (q11EdgeS001G029082P03LogDown + (1 : Rat))) = N3.frac (-115115349975) (984396277801) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G029082P03LogDown = ((q11EdgeS001G029082P03LogDown - (1 : Rat)) / (q11EdgeS001G029082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G029082P03LogDown = N3.frac (-115115349975) (984396277801) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G029082P03LogY = N3.frac (-115115349975) (984396277801) := rfl
  have hInt23 : (984396277801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (984396277801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-115115349975 : Int) * 984396277801 = (-115115349975 : Int) * 984396277801 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G029082P03LogDown = q11EdgeS001G029082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G029082P03LogH0 : Rat := ((66097013931792170398998811858031384472464333545922250130090027455727929172237957287932820573441335721486319066995783855452 : Rat) / 65794615605204322812610677657392082755368807676212503491448065644402323869518785192001534836496067414616687004801504506077)
def q11EdgeS001G029082P03LogH1 : Rat := ((68459569199225390988774692120172882287173104023120514165059278382633246413614979333286274621496877 : Rat) / 203690926187199463984666356231228172767420477184782789456108674241305074823228571345748726122494631)
def q11EdgeS001G029082P03LogH2 : Rat := ((70758271890038728165917434825162410639036049822702890297111816675986515552 : Rat) / 350332563347641522186517376209659807577231529944612516157380960038952718385)
def q11EdgeS001G029082P03LogH3 : Rat := ((10440432163343573298199039737431787527637538930711 : Rat) / 72305373973664315105030792808344696292795521642477)
def q11EdgeS001G029082P03LogH4 : Rat := ((10778660243431899811857236 : Rat) / 95934567143097892974164499)
def q11EdgeS001G029082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G029082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G029082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G029082P03LogP1 : Rat := ((13251543799866732500625 : Rat) / 969036031748463565395601)
def q11EdgeS001G029082P03LogP2 : Rat := ((175603413079786439789849189976389665625390625 : Rat) / 939030830826809287078321984523957094711630151201)
def q11EdgeS001G029082P03LogP3 : Rat := ((2327016319832880673778391030176821417845695493268386795898681640625 : Rat) / 909954709993874083601343834310804695005796181674318223785405091010266801)
def q11EdgeS001G029082P03LogP4 : Rat := ((30836558685270111282798917004618059457857740316066394943197455068968361066894683837890625 : Rat) / 881778901243287722877343533468520228430391676124600820156314607105216774126530611886358121742401)
def q11EdgeS001G029082P03LogP5 : Rat := ((408632008055017783429567649902174432056642485856465907051469297304415187488264301224582555185318088531494140625 : Rat) / 854475527340315880683255553992104970848945554236526019369455397979250959344399807688331621253195680709307623438980578001)
def q11EdgeS001G029082P03LogP6 : Rat := ((5415004952768563601017752850322916409498863732332588898050799230976989297714598533470616596170877899699577002562999784946441650390625 : Rat) / 828017574240035487039990695572875996747990349163111993625591009363384339064659445676033360886318990967599008701027886997274722547473189202773601)
theorem q11EdgeS001G029082P03LogH6_exact : hsum (q11EdgeS001G029082P03LogY ^ 2) 6 0 = q11EdgeS001G029082P03LogH6 := by
  have hBridge1 : q11EdgeS001G029082P03LogY = N3.frac (-115115349975) (984396277801) := rfl
  have hInt2 : (984396277801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984396277801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (969036031748463565395601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115115349975 : Int) * (-115115349975 : Int) * (969036031748463565395601 : Int) = (13251543799866732500625 : Int) * 984396277801 * 984396277801 := rfl
  have hBridge6 : (q11EdgeS001G029082P03LogY * q11EdgeS001G029082P03LogY) = N3.frac (13251543799866732500625) (969036031748463565395601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P03LogY ^ 2) = (q11EdgeS001G029082P03LogY * q11EdgeS001G029082P03LogY) := pow_two q11EdgeS001G029082P03LogY
  have hBridge8 : (q11EdgeS001G029082P03LogY ^ 2) = N3.frac (13251543799866732500625) (969036031748463565395601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G029082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G029082P03LogH5_exact : hsum (q11EdgeS001G029082P03LogY ^ 2) 5 1 = q11EdgeS001G029082P03LogH5 := by
  have hBridge1 : q11EdgeS001G029082P03LogY = N3.frac (-115115349975) (984396277801) := rfl
  have hInt2 : (984396277801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984396277801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (969036031748463565395601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115115349975 : Int) * (-115115349975 : Int) * (969036031748463565395601 : Int) = (13251543799866732500625 : Int) * 984396277801 * 984396277801 := rfl
  have hBridge6 : (q11EdgeS001G029082P03LogY * q11EdgeS001G029082P03LogY) = N3.frac (13251543799866732500625) (969036031748463565395601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P03LogY ^ 2) = (q11EdgeS001G029082P03LogY * q11EdgeS001G029082P03LogY) := pow_two q11EdgeS001G029082P03LogY
  have hBridge8 : (q11EdgeS001G029082P03LogY ^ 2) = N3.frac (13251543799866732500625) (969036031748463565395601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (969036031748463565395601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13251543799866732500625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 969036031748463565395601 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G029082P03LogY ^ 2) * q11EdgeS001G029082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G029082P03LogY ^ 2) * q11EdgeS001G029082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G029082P03LogY ^ 2) * q11EdgeS001G029082P03LogH6)) = q11EdgeS001G029082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082P03LogY ^ 2) 5 0 q11EdgeS001G029082P03LogH6 q11EdgeS001G029082P03LogH5 q11EdgeS001G029082P03LogH6_exact hBridge32
theorem q11EdgeS001G029082P03LogH4_exact : hsum (q11EdgeS001G029082P03LogY ^ 2) 4 2 = q11EdgeS001G029082P03LogH4 := by
  have hBridge1 : q11EdgeS001G029082P03LogY = N3.frac (-115115349975) (984396277801) := rfl
  have hInt2 : (984396277801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984396277801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (969036031748463565395601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115115349975 : Int) * (-115115349975 : Int) * (969036031748463565395601 : Int) = (13251543799866732500625 : Int) * 984396277801 * 984396277801 := rfl
  have hBridge6 : (q11EdgeS001G029082P03LogY * q11EdgeS001G029082P03LogY) = N3.frac (13251543799866732500625) (969036031748463565395601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P03LogY ^ 2) = (q11EdgeS001G029082P03LogY * q11EdgeS001G029082P03LogY) := pow_two q11EdgeS001G029082P03LogY
  have hBridge8 : (q11EdgeS001G029082P03LogY ^ 2) = N3.frac (13251543799866732500625) (969036031748463565395601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P03LogH4 = N3.frac (10778660243431899811857236) (95934567143097892974164499) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (969036031748463565395601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10659396349233099219351611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13251543799866732500625 : Int) * (1 : Int) * (10659396349233099219351611 : Int) = (13251543799866732500625 : Int) * 969036031748463565395601 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G029082P03LogY ^ 2) * q11EdgeS001G029082P03LogH5) = N3.frac (13251543799866732500625) (10659396349233099219351611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10659396349233099219351611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (95934567143097892974164499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10659396349233099219351611 + (13251543799866732500625 : Int) * 9) * (95934567143097892974164499 : Int) = (10778660243431899811857236 : Int) * 9 * 10659396349233099219351611 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G029082P03LogY ^ 2) * q11EdgeS001G029082P03LogH5)) = N3.frac (10778660243431899811857236) (95934567143097892974164499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (95934567143097892974164499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (95934567143097892974164499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10778660243431899811857236 : Int) * 95934567143097892974164499 = (10778660243431899811857236 : Int) * 95934567143097892974164499 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G029082P03LogY ^ 2) * q11EdgeS001G029082P03LogH5)) = q11EdgeS001G029082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082P03LogY ^ 2) 4 1 q11EdgeS001G029082P03LogH5 q11EdgeS001G029082P03LogH4 q11EdgeS001G029082P03LogH5_exact hBridge32
theorem q11EdgeS001G029082P03LogH3_exact : hsum (q11EdgeS001G029082P03LogY ^ 2) 3 3 = q11EdgeS001G029082P03LogH3 := by
  have hBridge1 : q11EdgeS001G029082P03LogY = N3.frac (-115115349975) (984396277801) := rfl
  have hInt2 : (984396277801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984396277801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (969036031748463565395601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115115349975 : Int) * (-115115349975 : Int) * (969036031748463565395601 : Int) = (13251543799866732500625 : Int) * 984396277801 * 984396277801 := rfl
  have hBridge6 : (q11EdgeS001G029082P03LogY * q11EdgeS001G029082P03LogY) = N3.frac (13251543799866732500625) (969036031748463565395601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P03LogY ^ 2) = (q11EdgeS001G029082P03LogY * q11EdgeS001G029082P03LogY) := pow_two q11EdgeS001G029082P03LogY
  have hBridge8 : (q11EdgeS001G029082P03LogY ^ 2) = N3.frac (13251543799866732500625) (969036031748463565395601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P03LogH3 = N3.frac (10440432163343573298199039737431787527637538930711) (72305373973664315105030792808344696292795521642477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082P03LogH4 = N3.frac (10778660243431899811857236) (95934567143097892974164499) := rfl
  have hInt19 : (969036031748463565395601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (95934567143097892974164499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10329339139094902157861541829763528041827931663211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13251543799866732500625 : Int) * (10778660243431899811857236 : Int) * (10329339139094902157861541829763528041827931663211 : Int) = (15870432035524448619642558238322783687086752500 : Int) * 969036031748463565395601 * 95934567143097892974164499 := rfl
  have hBridge23 : ((q11EdgeS001G029082P03LogY ^ 2) * q11EdgeS001G029082P03LogH4) = N3.frac (15870432035524448619642558238322783687086752500) (10329339139094902157861541829763528041827931663211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10329339139094902157861541829763528041827931663211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (72305373973664315105030792808344696292795521642477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10329339139094902157861541829763528041827931663211 + (15870432035524448619642558238322783687086752500 : Int) * 7) * (72305373973664315105030792808344696292795521642477 : Int) = (10440432163343573298199039737431787527637538930711 : Int) * 7 * 10329339139094902157861541829763528041827931663211 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G029082P03LogY ^ 2) * q11EdgeS001G029082P03LogH4)) = N3.frac (10440432163343573298199039737431787527637538930711) (72305373973664315105030792808344696292795521642477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (72305373973664315105030792808344696292795521642477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (72305373973664315105030792808344696292795521642477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10440432163343573298199039737431787527637538930711 : Int) * 72305373973664315105030792808344696292795521642477 = (10440432163343573298199039737431787527637538930711 : Int) * 72305373973664315105030792808344696292795521642477 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G029082P03LogY ^ 2) * q11EdgeS001G029082P03LogH4)) = q11EdgeS001G029082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082P03LogY ^ 2) 3 2 q11EdgeS001G029082P03LogH4 q11EdgeS001G029082P03LogH3 q11EdgeS001G029082P03LogH4_exact hBridge32
theorem q11EdgeS001G029082P03LogH2_exact : hsum (q11EdgeS001G029082P03LogY ^ 2) 2 4 = q11EdgeS001G029082P03LogH2 := by
  have hBridge1 : q11EdgeS001G029082P03LogY = N3.frac (-115115349975) (984396277801) := rfl
  have hInt2 : (984396277801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984396277801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (969036031748463565395601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115115349975 : Int) * (-115115349975 : Int) * (969036031748463565395601 : Int) = (13251543799866732500625 : Int) * 984396277801 * 984396277801 := rfl
  have hBridge6 : (q11EdgeS001G029082P03LogY * q11EdgeS001G029082P03LogY) = N3.frac (13251543799866732500625) (969036031748463565395601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P03LogY ^ 2) = (q11EdgeS001G029082P03LogY * q11EdgeS001G029082P03LogY) := pow_two q11EdgeS001G029082P03LogY
  have hBridge8 : (q11EdgeS001G029082P03LogY ^ 2) = N3.frac (13251543799866732500625) (969036031748463565395601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P03LogH2 = N3.frac (70758271890038728165917434825162410639036049822702890297111816675986515552) (350332563347641522186517376209659807577231529944612516157380960038952718385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082P03LogH3 = N3.frac (10440432163343573298199039737431787527637538930711) (72305373973664315105030792808344696292795521642477) := rfl
  have hInt19 : (969036031748463565395601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (72305373973664315105030792808344696292795521642477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70066512669528304437303475241931961515446305988922503231476192007790543677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13251543799866732500625 : Int) * (10440432163343573298199039737431787527637538930711 : Int) * (70066512669528304437303475241931961515446305988922503231476192007790543677 : Int) = (138351844102084745722791916646089824717948766756077413127124933639194375 : Int) * 969036031748463565395601 * 72305373973664315105030792808344696292795521642477 := rfl
  have hBridge23 : ((q11EdgeS001G029082P03LogY ^ 2) * q11EdgeS001G029082P03LogH3) = N3.frac (138351844102084745722791916646089824717948766756077413127124933639194375) (70066512669528304437303475241931961515446305988922503231476192007790543677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70066512669528304437303475241931961515446305988922503231476192007790543677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (350332563347641522186517376209659807577231529944612516157380960038952718385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 70066512669528304437303475241931961515446305988922503231476192007790543677 + (138351844102084745722791916646089824717948766756077413127124933639194375 : Int) * 5) * (350332563347641522186517376209659807577231529944612516157380960038952718385 : Int) = (70758271890038728165917434825162410639036049822702890297111816675986515552 : Int) * 5 * 70066512669528304437303475241931961515446305988922503231476192007790543677 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G029082P03LogY ^ 2) * q11EdgeS001G029082P03LogH3)) = N3.frac (70758271890038728165917434825162410639036049822702890297111816675986515552) (350332563347641522186517376209659807577231529944612516157380960038952718385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (350332563347641522186517376209659807577231529944612516157380960038952718385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (350332563347641522186517376209659807577231529944612516157380960038952718385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (70758271890038728165917434825162410639036049822702890297111816675986515552 : Int) * 350332563347641522186517376209659807577231529944612516157380960038952718385 = (70758271890038728165917434825162410639036049822702890297111816675986515552 : Int) * 350332563347641522186517376209659807577231529944612516157380960038952718385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G029082P03LogY ^ 2) * q11EdgeS001G029082P03LogH3)) = q11EdgeS001G029082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082P03LogY ^ 2) 2 3 q11EdgeS001G029082P03LogH3 q11EdgeS001G029082P03LogH2 q11EdgeS001G029082P03LogH3_exact hBridge32
theorem q11EdgeS001G029082P03LogH1_exact : hsum (q11EdgeS001G029082P03LogY ^ 2) 1 5 = q11EdgeS001G029082P03LogH1 := by
  have hBridge1 : q11EdgeS001G029082P03LogY = N3.frac (-115115349975) (984396277801) := rfl
  have hInt2 : (984396277801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984396277801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (969036031748463565395601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115115349975 : Int) * (-115115349975 : Int) * (969036031748463565395601 : Int) = (13251543799866732500625 : Int) * 984396277801 * 984396277801 := rfl
  have hBridge6 : (q11EdgeS001G029082P03LogY * q11EdgeS001G029082P03LogY) = N3.frac (13251543799866732500625) (969036031748463565395601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P03LogY ^ 2) = (q11EdgeS001G029082P03LogY * q11EdgeS001G029082P03LogY) := pow_two q11EdgeS001G029082P03LogY
  have hBridge8 : (q11EdgeS001G029082P03LogY ^ 2) = N3.frac (13251543799866732500625) (969036031748463565395601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P03LogH1 = N3.frac (68459569199225390988774692120172882287173104023120514165059278382633246413614979333286274621496877) (203690926187199463984666356231228172767420477184782789456108674241305074823228571345748726122494631) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082P03LogH2 = N3.frac (70758271890038728165917434825162410639036049822702890297111816675986515552) (350332563347641522186517376209659807577231529944612516157380960038952718385) := rfl
  have hInt19 : (969036031748463565395601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (350332563347641522186517376209659807577231529944612516157380960038952718385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67896975395733154661555452077076057589140159061594263152036224747101691607742857115249575374164877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13251543799866732500625 : Int) * (70758271890038728165917434825162410639036049822702890297111816675986515552 : Int) * (67896975395733154661555452077076057589140159061594263152036224747101691607742857115249575374164877 : Int) = (187531267830745442406413347698941566010981653842083671007684545177184935290707406012233082444000 : Int) * 969036031748463565395601 * 350332563347641522186517376209659807577231529944612516157380960038952718385 := rfl
  have hBridge23 : ((q11EdgeS001G029082P03LogY ^ 2) * q11EdgeS001G029082P03LogH2) = N3.frac (187531267830745442406413347698941566010981653842083671007684545177184935290707406012233082444000) (67896975395733154661555452077076057589140159061594263152036224747101691607742857115249575374164877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67896975395733154661555452077076057589140159061594263152036224747101691607742857115249575374164877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (203690926187199463984666356231228172767420477184782789456108674241305074823228571345748726122494631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 67896975395733154661555452077076057589140159061594263152036224747101691607742857115249575374164877 + (187531267830745442406413347698941566010981653842083671007684545177184935290707406012233082444000 : Int) * 3) * (203690926187199463984666356231228172767420477184782789456108674241305074823228571345748726122494631 : Int) = (68459569199225390988774692120172882287173104023120514165059278382633246413614979333286274621496877 : Int) * 3 * 67896975395733154661555452077076057589140159061594263152036224747101691607742857115249575374164877 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G029082P03LogY ^ 2) * q11EdgeS001G029082P03LogH2)) = N3.frac (68459569199225390988774692120172882287173104023120514165059278382633246413614979333286274621496877) (203690926187199463984666356231228172767420477184782789456108674241305074823228571345748726122494631) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (203690926187199463984666356231228172767420477184782789456108674241305074823228571345748726122494631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (203690926187199463984666356231228172767420477184782789456108674241305074823228571345748726122494631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (68459569199225390988774692120172882287173104023120514165059278382633246413614979333286274621496877 : Int) * 203690926187199463984666356231228172767420477184782789456108674241305074823228571345748726122494631 = (68459569199225390988774692120172882287173104023120514165059278382633246413614979333286274621496877 : Int) * 203690926187199463984666356231228172767420477184782789456108674241305074823228571345748726122494631 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G029082P03LogY ^ 2) * q11EdgeS001G029082P03LogH2)) = q11EdgeS001G029082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082P03LogY ^ 2) 1 4 q11EdgeS001G029082P03LogH2 q11EdgeS001G029082P03LogH1 q11EdgeS001G029082P03LogH2_exact hBridge32
theorem q11EdgeS001G029082P03LogH0_exact : hsum (q11EdgeS001G029082P03LogY ^ 2) 0 6 = q11EdgeS001G029082P03LogH0 := by
  have hBridge1 : q11EdgeS001G029082P03LogY = N3.frac (-115115349975) (984396277801) := rfl
  have hInt2 : (984396277801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984396277801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (969036031748463565395601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115115349975 : Int) * (-115115349975 : Int) * (969036031748463565395601 : Int) = (13251543799866732500625 : Int) * 984396277801 * 984396277801 := rfl
  have hBridge6 : (q11EdgeS001G029082P03LogY * q11EdgeS001G029082P03LogY) = N3.frac (13251543799866732500625) (969036031748463565395601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P03LogY ^ 2) = (q11EdgeS001G029082P03LogY * q11EdgeS001G029082P03LogY) := pow_two q11EdgeS001G029082P03LogY
  have hBridge8 : (q11EdgeS001G029082P03LogY ^ 2) = N3.frac (13251543799866732500625) (969036031748463565395601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P03LogH0 = N3.frac (66097013931792170398998811858031384472464333545922250130090027455727929172237957287932820573441335721486319066995783855452) (65794615605204322812610677657392082755368807676212503491448065644402323869518785192001534836496067414616687004801504506077) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082P03LogH1 = N3.frac (68459569199225390988774692120172882287173104023120514165059278382633246413614979333286274621496877) (203690926187199463984666356231228172767420477184782789456108674241305074823228571345748726122494631) := rfl
  have hInt19 : (969036031748463565395601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (203690926187199463984666356231228172767420477184782789456108674241305074823228571345748726122494631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (65794615605204322812610677657392082755368807676212503491448065644402323869518785192001534836496067414616687004801504506077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13251543799866732500625 : Int) * (68459569199225390988774692120172882287173104023120514165059278382633246413614979333286274621496877 : Int) * (65794615605204322812610677657392082755368807676212503491448065644402323869518785192001534836496067414616687004801504506077 : Int) = (302398326587847586388134200639301717095525869709746638641961811325605302719172095931285736945268306869632062194279349375 : Int) * 969036031748463565395601 * 203690926187199463984666356231228172767420477184782789456108674241305074823228571345748726122494631 := rfl
  have hBridge23 : ((q11EdgeS001G029082P03LogY ^ 2) * q11EdgeS001G029082P03LogH1) = N3.frac (302398326587847586388134200639301717095525869709746638641961811325605302719172095931285736945268306869632062194279349375) (65794615605204322812610677657392082755368807676212503491448065644402323869518785192001534836496067414616687004801504506077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (65794615605204322812610677657392082755368807676212503491448065644402323869518785192001534836496067414616687004801504506077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (65794615605204322812610677657392082755368807676212503491448065644402323869518785192001534836496067414616687004801504506077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 65794615605204322812610677657392082755368807676212503491448065644402323869518785192001534836496067414616687004801504506077 + (302398326587847586388134200639301717095525869709746638641961811325605302719172095931285736945268306869632062194279349375 : Int) * 1) * (65794615605204322812610677657392082755368807676212503491448065644402323869518785192001534836496067414616687004801504506077 : Int) = (66097013931792170398998811858031384472464333545922250130090027455727929172237957287932820573441335721486319066995783855452 : Int) * 1 * 65794615605204322812610677657392082755368807676212503491448065644402323869518785192001534836496067414616687004801504506077 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G029082P03LogY ^ 2) * q11EdgeS001G029082P03LogH1)) = N3.frac (66097013931792170398998811858031384472464333545922250130090027455727929172237957287932820573441335721486319066995783855452) (65794615605204322812610677657392082755368807676212503491448065644402323869518785192001534836496067414616687004801504506077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (65794615605204322812610677657392082755368807676212503491448065644402323869518785192001534836496067414616687004801504506077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (65794615605204322812610677657392082755368807676212503491448065644402323869518785192001534836496067414616687004801504506077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (66097013931792170398998811858031384472464333545922250130090027455727929172237957287932820573441335721486319066995783855452 : Int) * 65794615605204322812610677657392082755368807676212503491448065644402323869518785192001534836496067414616687004801504506077 = (66097013931792170398998811858031384472464333545922250130090027455727929172237957287932820573441335721486319066995783855452 : Int) * 65794615605204322812610677657392082755368807676212503491448065644402323869518785192001534836496067414616687004801504506077 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G029082P03LogY ^ 2) * q11EdgeS001G029082P03LogH1)) = q11EdgeS001G029082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082P03LogY ^ 2) 0 5 q11EdgeS001G029082P03LogH1 q11EdgeS001G029082P03LogH0 q11EdgeS001G029082P03LogH1_exact hBridge32
theorem q11EdgeS001G029082P03LogP0_exact : (q11EdgeS001G029082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G029082P03LogP0 := by
  have hBridge1 : q11EdgeS001G029082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G029082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G029082P03LogP1_exact : (q11EdgeS001G029082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G029082P03LogP1 := by
  have hBridge1 : q11EdgeS001G029082P03LogP1 = N3.frac (13251543799866732500625) (969036031748463565395601) := rfl
  have hBridge2 : q11EdgeS001G029082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G029082P03LogY = N3.frac (-115115349975) (984396277801) := rfl
  have hInt4 : (984396277801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984396277801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (969036031748463565395601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115115349975 : Int) * (-115115349975 : Int) * (969036031748463565395601 : Int) = (13251543799866732500625 : Int) * 984396277801 * 984396277801 := rfl
  have hBridge8 : (q11EdgeS001G029082P03LogY * q11EdgeS001G029082P03LogY) = N3.frac (13251543799866732500625) (969036031748463565395601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P03LogY ^ 2) = (q11EdgeS001G029082P03LogY * q11EdgeS001G029082P03LogY) := pow_two q11EdgeS001G029082P03LogY
  have hBridge10 : (q11EdgeS001G029082P03LogY ^ 2) = N3.frac (13251543799866732500625) (969036031748463565395601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (969036031748463565395601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (969036031748463565395601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (13251543799866732500625 : Int) * (969036031748463565395601 : Int) = (13251543799866732500625 : Int) * 1 * 969036031748463565395601 := rfl
  have hBridge15 : (q11EdgeS001G029082P03LogP0 * (q11EdgeS001G029082P03LogY ^ 2)) = N3.frac (13251543799866732500625) (969036031748463565395601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (969036031748463565395601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (969036031748463565395601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13251543799866732500625 : Int) * 969036031748463565395601 = (13251543799866732500625 : Int) * 969036031748463565395601 := rfl
  have hBridge19 : (q11EdgeS001G029082P03LogP0 * (q11EdgeS001G029082P03LogY ^ 2)) = q11EdgeS001G029082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P03LogY ^ 2) 0 q11EdgeS001G029082P03LogP0 q11EdgeS001G029082P03LogP1 q11EdgeS001G029082P03LogP0_exact hBridge19
theorem q11EdgeS001G029082P03LogP2_exact : (q11EdgeS001G029082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G029082P03LogP2 := by
  have hBridge1 : q11EdgeS001G029082P03LogP2 = N3.frac (175603413079786439789849189976389665625390625) (939030830826809287078321984523957094711630151201) := rfl
  have hBridge2 : q11EdgeS001G029082P03LogP1 = N3.frac (13251543799866732500625) (969036031748463565395601) := rfl
  have hBridge3 : q11EdgeS001G029082P03LogY = N3.frac (-115115349975) (984396277801) := rfl
  have hInt4 : (984396277801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984396277801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (969036031748463565395601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115115349975 : Int) * (-115115349975 : Int) * (969036031748463565395601 : Int) = (13251543799866732500625 : Int) * 984396277801 * 984396277801 := rfl
  have hBridge8 : (q11EdgeS001G029082P03LogY * q11EdgeS001G029082P03LogY) = N3.frac (13251543799866732500625) (969036031748463565395601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P03LogY ^ 2) = (q11EdgeS001G029082P03LogY * q11EdgeS001G029082P03LogY) := pow_two q11EdgeS001G029082P03LogY
  have hBridge10 : (q11EdgeS001G029082P03LogY ^ 2) = N3.frac (13251543799866732500625) (969036031748463565395601) := hBridge9.trans hBridge8
  have hInt11 : (969036031748463565395601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (969036031748463565395601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (939030830826809287078321984523957094711630151201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13251543799866732500625 : Int) * (13251543799866732500625 : Int) * (939030830826809287078321984523957094711630151201 : Int) = (175603413079786439789849189976389665625390625 : Int) * 969036031748463565395601 * 969036031748463565395601 := rfl
  have hBridge15 : (q11EdgeS001G029082P03LogP1 * (q11EdgeS001G029082P03LogY ^ 2)) = N3.frac (175603413079786439789849189976389665625390625) (939030830826809287078321984523957094711630151201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (939030830826809287078321984523957094711630151201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (939030830826809287078321984523957094711630151201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (175603413079786439789849189976389665625390625 : Int) * 939030830826809287078321984523957094711630151201 = (175603413079786439789849189976389665625390625 : Int) * 939030830826809287078321984523957094711630151201 := rfl
  have hBridge19 : (q11EdgeS001G029082P03LogP1 * (q11EdgeS001G029082P03LogY ^ 2)) = q11EdgeS001G029082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P03LogY ^ 2) 1 q11EdgeS001G029082P03LogP1 q11EdgeS001G029082P03LogP2 q11EdgeS001G029082P03LogP1_exact hBridge19
theorem q11EdgeS001G029082P03LogP3_exact : (q11EdgeS001G029082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G029082P03LogP3 := by
  have hBridge1 : q11EdgeS001G029082P03LogP3 = N3.frac (2327016319832880673778391030176821417845695493268386795898681640625) (909954709993874083601343834310804695005796181674318223785405091010266801) := rfl
  have hBridge2 : q11EdgeS001G029082P03LogP2 = N3.frac (175603413079786439789849189976389665625390625) (939030830826809287078321984523957094711630151201) := rfl
  have hBridge3 : q11EdgeS001G029082P03LogY = N3.frac (-115115349975) (984396277801) := rfl
  have hInt4 : (984396277801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984396277801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (969036031748463565395601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115115349975 : Int) * (-115115349975 : Int) * (969036031748463565395601 : Int) = (13251543799866732500625 : Int) * 984396277801 * 984396277801 := rfl
  have hBridge8 : (q11EdgeS001G029082P03LogY * q11EdgeS001G029082P03LogY) = N3.frac (13251543799866732500625) (969036031748463565395601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P03LogY ^ 2) = (q11EdgeS001G029082P03LogY * q11EdgeS001G029082P03LogY) := pow_two q11EdgeS001G029082P03LogY
  have hBridge10 : (q11EdgeS001G029082P03LogY ^ 2) = N3.frac (13251543799866732500625) (969036031748463565395601) := hBridge9.trans hBridge8
  have hInt11 : (939030830826809287078321984523957094711630151201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (969036031748463565395601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (909954709993874083601343834310804695005796181674318223785405091010266801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (175603413079786439789849189976389665625390625 : Int) * (13251543799866732500625 : Int) * (909954709993874083601343834310804695005796181674318223785405091010266801 : Int) = (2327016319832880673778391030176821417845695493268386795898681640625 : Int) * 939030830826809287078321984523957094711630151201 * 969036031748463565395601 := rfl
  have hBridge15 : (q11EdgeS001G029082P03LogP2 * (q11EdgeS001G029082P03LogY ^ 2)) = N3.frac (2327016319832880673778391030176821417845695493268386795898681640625) (909954709993874083601343834310804695005796181674318223785405091010266801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (909954709993874083601343834310804695005796181674318223785405091010266801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (909954709993874083601343834310804695005796181674318223785405091010266801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2327016319832880673778391030176821417845695493268386795898681640625 : Int) * 909954709993874083601343834310804695005796181674318223785405091010266801 = (2327016319832880673778391030176821417845695493268386795898681640625 : Int) * 909954709993874083601343834310804695005796181674318223785405091010266801 := rfl
  have hBridge19 : (q11EdgeS001G029082P03LogP2 * (q11EdgeS001G029082P03LogY ^ 2)) = q11EdgeS001G029082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P03LogY ^ 2) 2 q11EdgeS001G029082P03LogP2 q11EdgeS001G029082P03LogP3 q11EdgeS001G029082P03LogP2_exact hBridge19
theorem q11EdgeS001G029082P03LogP4_exact : (q11EdgeS001G029082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G029082P03LogP4 := by
  have hBridge1 : q11EdgeS001G029082P03LogP4 = N3.frac (30836558685270111282798917004618059457857740316066394943197455068968361066894683837890625) (881778901243287722877343533468520228430391676124600820156314607105216774126530611886358121742401) := rfl
  have hBridge2 : q11EdgeS001G029082P03LogP3 = N3.frac (2327016319832880673778391030176821417845695493268386795898681640625) (909954709993874083601343834310804695005796181674318223785405091010266801) := rfl
  have hBridge3 : q11EdgeS001G029082P03LogY = N3.frac (-115115349975) (984396277801) := rfl
  have hInt4 : (984396277801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984396277801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (969036031748463565395601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115115349975 : Int) * (-115115349975 : Int) * (969036031748463565395601 : Int) = (13251543799866732500625 : Int) * 984396277801 * 984396277801 := rfl
  have hBridge8 : (q11EdgeS001G029082P03LogY * q11EdgeS001G029082P03LogY) = N3.frac (13251543799866732500625) (969036031748463565395601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P03LogY ^ 2) = (q11EdgeS001G029082P03LogY * q11EdgeS001G029082P03LogY) := pow_two q11EdgeS001G029082P03LogY
  have hBridge10 : (q11EdgeS001G029082P03LogY ^ 2) = N3.frac (13251543799866732500625) (969036031748463565395601) := hBridge9.trans hBridge8
  have hInt11 : (909954709993874083601343834310804695005796181674318223785405091010266801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (969036031748463565395601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (881778901243287722877343533468520228430391676124600820156314607105216774126530611886358121742401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2327016319832880673778391030176821417845695493268386795898681640625 : Int) * (13251543799866732500625 : Int) * (881778901243287722877343533468520228430391676124600820156314607105216774126530611886358121742401 : Int) = (30836558685270111282798917004618059457857740316066394943197455068968361066894683837890625 : Int) * 909954709993874083601343834310804695005796181674318223785405091010266801 * 969036031748463565395601 := rfl
  have hBridge15 : (q11EdgeS001G029082P03LogP3 * (q11EdgeS001G029082P03LogY ^ 2)) = N3.frac (30836558685270111282798917004618059457857740316066394943197455068968361066894683837890625) (881778901243287722877343533468520228430391676124600820156314607105216774126530611886358121742401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (881778901243287722877343533468520228430391676124600820156314607105216774126530611886358121742401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (881778901243287722877343533468520228430391676124600820156314607105216774126530611886358121742401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30836558685270111282798917004618059457857740316066394943197455068968361066894683837890625 : Int) * 881778901243287722877343533468520228430391676124600820156314607105216774126530611886358121742401 = (30836558685270111282798917004618059457857740316066394943197455068968361066894683837890625 : Int) * 881778901243287722877343533468520228430391676124600820156314607105216774126530611886358121742401 := rfl
  have hBridge19 : (q11EdgeS001G029082P03LogP3 * (q11EdgeS001G029082P03LogY ^ 2)) = q11EdgeS001G029082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P03LogY ^ 2) 3 q11EdgeS001G029082P03LogP3 q11EdgeS001G029082P03LogP4 q11EdgeS001G029082P03LogP3_exact hBridge19
theorem q11EdgeS001G029082P03LogP5_exact : (q11EdgeS001G029082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G029082P03LogP5 := by
  have hBridge1 : q11EdgeS001G029082P03LogP5 = N3.frac (408632008055017783429567649902174432056642485856465907051469297304415187488264301224582555185318088531494140625) (854475527340315880683255553992104970848945554236526019369455397979250959344399807688331621253195680709307623438980578001) := rfl
  have hBridge2 : q11EdgeS001G029082P03LogP4 = N3.frac (30836558685270111282798917004618059457857740316066394943197455068968361066894683837890625) (881778901243287722877343533468520228430391676124600820156314607105216774126530611886358121742401) := rfl
  have hBridge3 : q11EdgeS001G029082P03LogY = N3.frac (-115115349975) (984396277801) := rfl
  have hInt4 : (984396277801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984396277801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (969036031748463565395601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115115349975 : Int) * (-115115349975 : Int) * (969036031748463565395601 : Int) = (13251543799866732500625 : Int) * 984396277801 * 984396277801 := rfl
  have hBridge8 : (q11EdgeS001G029082P03LogY * q11EdgeS001G029082P03LogY) = N3.frac (13251543799866732500625) (969036031748463565395601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P03LogY ^ 2) = (q11EdgeS001G029082P03LogY * q11EdgeS001G029082P03LogY) := pow_two q11EdgeS001G029082P03LogY
  have hBridge10 : (q11EdgeS001G029082P03LogY ^ 2) = N3.frac (13251543799866732500625) (969036031748463565395601) := hBridge9.trans hBridge8
  have hInt11 : (881778901243287722877343533468520228430391676124600820156314607105216774126530611886358121742401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (969036031748463565395601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (854475527340315880683255553992104970848945554236526019369455397979250959344399807688331621253195680709307623438980578001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30836558685270111282798917004618059457857740316066394943197455068968361066894683837890625 : Int) * (13251543799866732500625 : Int) * (854475527340315880683255553992104970848945554236526019369455397979250959344399807688331621253195680709307623438980578001 : Int) = (408632008055017783429567649902174432056642485856465907051469297304415187488264301224582555185318088531494140625 : Int) * 881778901243287722877343533468520228430391676124600820156314607105216774126530611886358121742401 * 969036031748463565395601 := rfl
  have hBridge15 : (q11EdgeS001G029082P03LogP4 * (q11EdgeS001G029082P03LogY ^ 2)) = N3.frac (408632008055017783429567649902174432056642485856465907051469297304415187488264301224582555185318088531494140625) (854475527340315880683255553992104970848945554236526019369455397979250959344399807688331621253195680709307623438980578001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (854475527340315880683255553992104970848945554236526019369455397979250959344399807688331621253195680709307623438980578001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (854475527340315880683255553992104970848945554236526019369455397979250959344399807688331621253195680709307623438980578001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (408632008055017783429567649902174432056642485856465907051469297304415187488264301224582555185318088531494140625 : Int) * 854475527340315880683255553992104970848945554236526019369455397979250959344399807688331621253195680709307623438980578001 = (408632008055017783429567649902174432056642485856465907051469297304415187488264301224582555185318088531494140625 : Int) * 854475527340315880683255553992104970848945554236526019369455397979250959344399807688331621253195680709307623438980578001 := rfl
  have hBridge19 : (q11EdgeS001G029082P03LogP4 * (q11EdgeS001G029082P03LogY ^ 2)) = q11EdgeS001G029082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P03LogY ^ 2) 4 q11EdgeS001G029082P03LogP4 q11EdgeS001G029082P03LogP5 q11EdgeS001G029082P03LogP4_exact hBridge19
theorem q11EdgeS001G029082P03LogP6_exact : (q11EdgeS001G029082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G029082P03LogP6 := by
  have hBridge1 : q11EdgeS001G029082P03LogP6 = N3.frac (5415004952768563601017752850322916409498863732332588898050799230976989297714598533470616596170877899699577002562999784946441650390625) (828017574240035487039990695572875996747990349163111993625591009363384339064659445676033360886318990967599008701027886997274722547473189202773601) := rfl
  have hBridge2 : q11EdgeS001G029082P03LogP5 = N3.frac (408632008055017783429567649902174432056642485856465907051469297304415187488264301224582555185318088531494140625) (854475527340315880683255553992104970848945554236526019369455397979250959344399807688331621253195680709307623438980578001) := rfl
  have hBridge3 : q11EdgeS001G029082P03LogY = N3.frac (-115115349975) (984396277801) := rfl
  have hInt4 : (984396277801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984396277801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (969036031748463565395601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115115349975 : Int) * (-115115349975 : Int) * (969036031748463565395601 : Int) = (13251543799866732500625 : Int) * 984396277801 * 984396277801 := rfl
  have hBridge8 : (q11EdgeS001G029082P03LogY * q11EdgeS001G029082P03LogY) = N3.frac (13251543799866732500625) (969036031748463565395601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P03LogY ^ 2) = (q11EdgeS001G029082P03LogY * q11EdgeS001G029082P03LogY) := pow_two q11EdgeS001G029082P03LogY
  have hBridge10 : (q11EdgeS001G029082P03LogY ^ 2) = N3.frac (13251543799866732500625) (969036031748463565395601) := hBridge9.trans hBridge8
  have hInt11 : (854475527340315880683255553992104970848945554236526019369455397979250959344399807688331621253195680709307623438980578001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (969036031748463565395601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (828017574240035487039990695572875996747990349163111993625591009363384339064659445676033360886318990967599008701027886997274722547473189202773601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (408632008055017783429567649902174432056642485856465907051469297304415187488264301224582555185318088531494140625 : Int) * (13251543799866732500625 : Int) * (828017574240035487039990695572875996747990349163111993625591009363384339064659445676033360886318990967599008701027886997274722547473189202773601 : Int) = (5415004952768563601017752850322916409498863732332588898050799230976989297714598533470616596170877899699577002562999784946441650390625 : Int) * 854475527340315880683255553992104970848945554236526019369455397979250959344399807688331621253195680709307623438980578001 * 969036031748463565395601 := rfl
  have hBridge15 : (q11EdgeS001G029082P03LogP5 * (q11EdgeS001G029082P03LogY ^ 2)) = N3.frac (5415004952768563601017752850322916409498863732332588898050799230976989297714598533470616596170877899699577002562999784946441650390625) (828017574240035487039990695572875996747990349163111993625591009363384339064659445676033360886318990967599008701027886997274722547473189202773601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (828017574240035487039990695572875996747990349163111993625591009363384339064659445676033360886318990967599008701027886997274722547473189202773601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (828017574240035487039990695572875996747990349163111993625591009363384339064659445676033360886318990967599008701027886997274722547473189202773601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5415004952768563601017752850322916409498863732332588898050799230976989297714598533470616596170877899699577002562999784946441650390625 : Int) * 828017574240035487039990695572875996747990349163111993625591009363384339064659445676033360886318990967599008701027886997274722547473189202773601 = (5415004952768563601017752850322916409498863732332588898050799230976989297714598533470616596170877899699577002562999784946441650390625 : Int) * 828017574240035487039990695572875996747990349163111993625591009363384339064659445676033360886318990967599008701027886997274722547473189202773601 := rfl
  have hBridge19 : (q11EdgeS001G029082P03LogP5 * (q11EdgeS001G029082P03LogY ^ 2)) = q11EdgeS001G029082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P03LogY ^ 2) 5 q11EdgeS001G029082P03LogP5 q11EdgeS001G029082P03LogP6 q11EdgeS001G029082P03LogP5_exact hBridge19
def q11EdgeS001G029082P03LogPositive : QI := ⟨((632955488127 : Rat) / 549755813888), ((316477744065 : Rat) / 274877906944)⟩
theorem q11EdgeS001G029082P03LogPositive_exact : logPos q11EdgeS001G029082P03LogArgument q11EdgeS001G029082P03LogK = q11EdgeS001G029082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G029082P03LogArgument q11EdgeS001G029082P03LogK q11EdgeS001G029082P03LogDown q11EdgeS001G029082P03LogUp q11EdgeS001G029082P03LogY q11EdgeS001G029082P03LogH0 q11EdgeS001G029082P03LogP6 q11EdgeS001G029082P03LogPositive
    q11EdgeS001G029082P03LogDown_exact q11EdgeS001G029082P03LogUp_exact q11EdgeS001G029082P03LogY_exact q11EdgeS001G029082P03LogH0_exact q11EdgeS001G029082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P03LogDown = N3.frac (434640463913) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G029082P03LogUp = N3.frac (869280927827) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G029082P03LogY = N3.frac (-115115349975) (984396277801) := rfl
  have hBridge7 : q11EdgeS001G029082P03LogH0 = N3.frac (66097013931792170398998811858031384472464333545922250130090027455727929172237957287932820573441335721486319066995783855452) (65794615605204322812610677657392082755368807676212503491448065644402323869518785192001534836496067414616687004801504506077) := rfl
  have hBridge8 : q11EdgeS001G029082P03LogP6 = N3.frac (5415004952768563601017752850322916409498863732332588898050799230976989297714598533470616596170877899699577002562999784946441650390625) (828017574240035487039990695572875996747990349163111993625591009363384339064659445676033360886318990967599008701027886997274722547473189202773601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (434640463913 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434640463912 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G029082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (984396277801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 984396277800 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-115115349975 : Int) * 1 < (0 : Int) * 984396277801 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115115349974 rfl
  have hBridge16 : q11EdgeS001G029082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G029082P03LogY) = N3.frac (115115349975) (984396277801) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-115115349975) (984396277801))
  have hInt18 : (984396277801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (65794615605204322812610677657392082755368807676212503491448065644402323869518785192001534836496067414616687004801504506077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64767974701110724300808782309285000597232014325443024846477192455851154088468787344053588010125761892123032068708848450626927784696677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-115115349975 : Int) * (66097013931792170398998811858031384472464333545922250130090027455727929172237957287932820573441335721486319066995783855452 : Int) * (64767974701110724300808782309285000597232014325443024846477192455851154088468787344053588010125761892123032068708848450626927784696677 : Int) = (-7608780891060706474445583616646462838081512506843972557864802788823479385044184507179488484600579551710366746571735130369811791813700 : Int) * 984396277801 * 65794615605204322812610677657392082755368807676212503491448065644402323869518785192001534836496067414616687004801504506077 := rfl
  have hBridge22 : (q11EdgeS001G029082P03LogY * q11EdgeS001G029082P03LogH0) = N3.frac (-7608780891060706474445583616646462838081512506843972557864802788823479385044184507179488484600579551710366746571735130369811791813700) (64767974701110724300808782309285000597232014325443024846477192455851154088468787344053588010125761892123032068708848450626927784696677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64767974701110724300808782309285000597232014325443024846477192455851154088468787344053588010125761892123032068708848450626927784696677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (64767974701110724300808782309285000597232014325443024846477192455851154088468787344053588010125761892123032068708848450626927784696677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7608780891060706474445583616646462838081512506843972557864802788823479385044184507179488484600579551710366746571735130369811791813700 : Int) * (64767974701110724300808782309285000597232014325443024846477192455851154088468787344053588010125761892123032068708848450626927784696677 : Int) = (-15217561782121412948891167233292925676163025013687945115729605577646958770088369014358976969201159103420733493143470260739623583627400 : Int) * 1 * 64767974701110724300808782309285000597232014325443024846477192455851154088468787344053588010125761892123032068708848450626927784696677 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G029082P03LogY * q11EdgeS001G029082P03LogH0)) = N3.frac (-15217561782121412948891167233292925676163025013687945115729605577646958770088369014358976969201159103420733493143470260739623583627400) (64767974701110724300808782309285000597232014325443024846477192455851154088468787344053588010125761892123032068708848450626927784696677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (984396277801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (828017574240035487039990695572875996747990349163111993625591009363384339064659445676033360886318990967599008701027886997274722547473189202773601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (815097418035704114756317015955612060535259480343237781938732228436086081995427276187163204570792557012842603559229264002817283506757615969052955449705131401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (115115349975 : Int) * (5415004952768563601017752850322916409498863732332588898050799230976989297714598533470616596170877899699577002562999784946441650390625 : Int) * (815097418035704114756317015955612060535259480343237781938732228436086081995427276187163204570792557012842603559229264002817283506757615969052955449705131401 : Int) = (623350190254311544109204885552976314242132112912300694096917348802376984178245477847091780847253854326909754009501192229959367215633392333984375 : Int) * 984396277801 * 828017574240035487039990695572875996747990349163111993625591009363384339064659445676033360886318990967599008701027886997274722547473189202773601 := rfl
  have hBridge32 : ((-q11EdgeS001G029082P03LogY) * q11EdgeS001G029082P03LogP6) = N3.frac (623350190254311544109204885552976314242132112912300694096917348802376984178245477847091780847253854326909754009501192229959367215633392333984375) (815097418035704114756317015955612060535259480343237781938732228436086081995427276187163204570792557012842603559229264002817283506757615969052955449705131401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (984396277801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (984396277801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (969036031748463565395601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-115115349975 : Int) * (-115115349975 : Int) * (969036031748463565395601 : Int) = (13251543799866732500625 : Int) * 984396277801 * 984396277801 := rfl
  have hBridge37 : (q11EdgeS001G029082P03LogY * q11EdgeS001G029082P03LogY) = N3.frac (13251543799866732500625) (969036031748463565395601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G029082P03LogY ^ 2) = (q11EdgeS001G029082P03LogY * q11EdgeS001G029082P03LogY) := pow_two q11EdgeS001G029082P03LogY
  have hBridge39 : (q11EdgeS001G029082P03LogY ^ 2) = N3.frac (13251543799866732500625) (969036031748463565395601) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (969036031748463565395601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (969036031748463565395601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 969036031748463565395601 - (13251543799866732500625 : Int) * 1) * (969036031748463565395601 : Int) = (955784487948596832894976 : Int) * 1 * 969036031748463565395601 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G029082P03LogY ^ 2)) = N3.frac (955784487948596832894976) (969036031748463565395601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (815097418035704114756317015955612060535259480343237781938732228436086081995427276187163204570792557012842603559229264002817283506757615969052955449705131401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (969036031748463565395601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (803950980976218021175876864462968015075664038178016389652216191784535236203643752654305623424672353015807106260779004136617217148570679720182210443687755776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (955784487948596832894976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (623350190254311544109204885552976314242132112912300694096917348802376984178245477847091780847253854326909754009501192229959367215633392333984375 : Int) * 969036031748463565395601 * (803950980976218021175876864462968015075664038178016389652216191784535236203643752654305623424672353015807106260779004136617217148570679720182210443687755776 : Int) = (623350190254311544109204885552976314242132112912300694096917348802376984178245477847091780847253854326909754009501192229959367215633392333984375 : Int) * 815097418035704114756317015955612060535259480343237781938732228436086081995427276187163204570792557012842603559229264002817283506757615969052955449705131401 * (955784487948596832894976 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G029082P03LogY) * q11EdgeS001G029082P03LogP6) / ((1 : Rat) - (q11EdgeS001G029082P03LogY ^ 2))) = N3.frac (623350190254311544109204885552976314242132112912300694096917348802376984178245477847091780847253854326909754009501192229959367215633392333984375) (803950980976218021175876864462968015075664038178016389652216191784535236203643752654305623424672353015807106260779004136617217148570679720182210443687755776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (803950980976218021175876864462968015075664038178016389652216191784535236203643752654305623424672353015807106260779004136617217148570679720182210443687755776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (401975490488109010587938432231484007537832019089008194826108095892267618101821876327152811712336176507903553130389502068308608574285339860091105221843877888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (623350190254311544109204885552976314242132112912300694096917348802376984178245477847091780847253854326909754009501192229959367215633392333984375 : Int) * (401975490488109010587938432231484007537832019089008194826108095892267618101821876327152811712336176507903553130389502068308608574285339860091105221843877888 : Int) = (623350190254311544109204885552976314242132112912300694096917348802376984178245477847091780847253854326909754009501192229959367215633392333984375 : Int) * 1 * 803950980976218021175876864462968015075664038178016389652216191784535236203643752654305623424672353015807106260779004136617217148570679720182210443687755776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G029082P03LogY) * q11EdgeS001G029082P03LogP6) / ((1 : Rat) - (q11EdgeS001G029082P03LogY ^ 2)))) = N3.frac (623350190254311544109204885552976314242132112912300694096917348802376984178245477847091780847253854326909754009501192229959367215633392333984375) (401975490488109010587938432231484007537832019089008194826108095892267618101821876327152811712336176507903553130389502068308608574285339860091105221843877888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G029082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G029082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G029082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G029082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((869280927827 : Int) * 549755813888 - (434640463913 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G029082P03LogUp - q11EdgeS001G029082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (869280927826 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (434640463913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (869280927826 : Int) = (1 : Int) * 1099511627776 * (434640463913 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G029082P03LogUp - q11EdgeS001G029082P03LogDown) / q11EdgeS001G029082P03LogDown) = N3.frac (1) (869280927826) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (64767974701110724300808782309285000597232014325443024846477192455851154088468787344053588010125761892123032068708848450626927784696677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (401975490488109010587938432231484007537832019089008194826108095892267618101821876327152811712336176507903553130389502068308608574285339860091105221843877888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (30952112767584393815271259281824268580413065469853631001610323383704606593840284477190766501849885591108573591039991659259762860219971169227015102081978597376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-15217561782121412948891167233292925676163025013687945115729605577646958770088369014358976969201159103420733493143470260739623583627400 : Int) * 401975490488109010587938432231484007537832019089008194826108095892267618101821876327152811712336176507903553130389502068308608574285339860091105221843877888 - (623350190254311544109204885552976314242132112912300694096917348802376984178245477847091780847253854326909754009501192229959367215633392333984375 : Int) * 64767974701110724300808782309285000597232014325443024846477192455851154088468787344053588010125761892123032068708848450626927784696677) * (30952112767584393815271259281824268580413065469853631001610323383704606593840284477190766501849885591108573591039991659259762860219971169227015102081978597376 : Int) = (-7272354747923523643637132303447369333063229426836230919690545926327961007177641681909924009613846499229481834347419283566752270318610599536075803598374768075 : Int) * 64767974701110724300808782309285000597232014325443024846477192455851154088468787344053588010125761892123032068708848450626927784696677 * 401975490488109010587938432231484007537832019089008194826108095892267618101821876327152811712336176507903553130389502068308608574285339860091105221843877888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G029082P03LogY * q11EdgeS001G029082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G029082P03LogY) * q11EdgeS001G029082P03LogP6) / ((1 : Rat) - (q11EdgeS001G029082P03LogY ^ 2))))) = N3.frac (-7272354747923523643637132303447369333063229426836230919690545926327961007177641681909924009613846499229481834347419283566752270318610599536075803598374768075) (30952112767584393815271259281824268580413065469853631001610323383704606593840284477190766501849885591108573591039991659259762860219971169227015102081978597376) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G029082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (30952112767584393815271259281824268580413065469853631001610323383704606593840284477190766501849885591108573591039991659259762860219971169227015102081978597376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (14759117492477604777942304268753179826933415160109344006352578822948745057029859770388968707013075633577620311279292897825128011808381638158328581849088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7272354747923523643637132303447369333063229426836230919690545926327961007177641681909924009613846499229481834347419283566752270318610599536075803598374768075 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 30952112767584393815271259281824268580413065469853631001610323383704606593840284477190766501849885591108573591039991659259762860219971169227015102081978597376) * (14759117492477604777942304268753179826933415160109344006352578822948745057029859770388968707013075633577620311279292897825128011808381638158328581849088000000000000000000000 : Int) = (16992752383482786678315227276872710012333515288014802142971199079548417722979435033534763961647677954672367888905977275402500464760026019865881989538181733708052774703289017 : Int) * 30952112767584393815271259281824268580413065469853631001610323383704606593840284477190766501849885591108573591039991659259762860219971169227015102081978597376 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G029082P03LogY * q11EdgeS001G029082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G029082P03LogY) * q11EdgeS001G029082P03LogP6) / ((1 : Rat) - (q11EdgeS001G029082P03LogY ^ 2))))) + ((q11EdgeS001G029082P03LogK : Rat) * L2.lo)) = N3.frac (16992752383482786678315227276872710012333515288014802142971199079548417722979435033534763961647677954672367888905977275402500464760026019865881989538181733708052774703289017) (14759117492477604777942304268753179826933415160109344006352578822948745057029859770388968707013075633577620311279292897825128011808381638158328581849088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (64767974701110724300808782309285000597232014325443024846477192455851154088468787344053588010125761892123032068708848450626927784696677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (401975490488109010587938432231484007537832019089008194826108095892267618101821876327152811712336176507903553130389502068308608574285339860091105221843877888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (30952112767584393815271259281824268580413065469853631001610323383704606593840284477190766501849885591108573591039991659259762860219971169227015102081978597376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-15217561782121412948891167233292925676163025013687945115729605577646958770088369014358976969201159103420733493143470260739623583627400 : Int) * 401975490488109010587938432231484007537832019089008194826108095892267618101821876327152811712336176507903553130389502068308608574285339860091105221843877888 + (623350190254311544109204885552976314242132112912300694096917348802376984178245477847091780847253854326909754009501192229959367215633392333984375 : Int) * 64767974701110724300808782309285000597232014325443024846477192455851154088468787344053588010125761892123032068708848450626927784696677) * (30952112767584393815271259281824268580413065469853631001610323383704606593840284477190766501849885591108573591039991659259762860219971169227015102081978597376 : Int) = (-7272354747827527714337968325654551780688071074442942574302051619437035735462075626346474206025394364979004740781075181449289086715196856984868261178941174325 : Int) * 64767974701110724300808782309285000597232014325443024846477192455851154088468787344053588010125761892123032068708848450626927784696677 * 401975490488109010587938432231484007537832019089008194826108095892267618101821876327152811712336176507903553130389502068308608574285339860091105221843877888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G029082P03LogY * q11EdgeS001G029082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G029082P03LogY) * q11EdgeS001G029082P03LogP6) / ((1 : Rat) - (q11EdgeS001G029082P03LogY ^ 2))))) = N3.frac (-7272354747827527714337968325654551780688071074442942574302051619437035735462075626346474206025394364979004740781075181449289086715196856984868261178941174325) (30952112767584393815271259281824268580413065469853631001610323383704606593840284477190766501849885591108573591039991659259762860219971169227015102081978597376) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (30952112767584393815271259281824268580413065469853631001610323383704606593840284477190766501849885591108573591039991659259762860219971169227015102081978597376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (869280927826 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (30952112767584393815271259281824268580413065469853631001610323383704606593840284477190766501849885591108573591039991659259762860219971169227015102081978597376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7272354747827527714337968325654551780688071074442942574302051619437035735462075626346474206025394364979004740781075181449289086715196856984868261178941174325 : Int) * 869280927826 + (1 : Int) * 30952112767584393815271259281824268580413065469853631001610323383704606593840284477190766501849885591108573591039991659259762860219971169227015102081978597376) * (30952112767584393815271259281824268580413065469853631001610323383704606593840284477190766501849885591108573591039991659259762860219971169227015102081978597376 : Int) = (-7272354747791921143692281805878955468832971882800260722186598014006388060273879961622783949083379790825411414166834989098125729397915202516743338683597124149 : Int) * 30952112767584393815271259281824268580413065469853631001610323383704606593840284477190766501849885591108573591039991659259762860219971169227015102081978597376 * 869280927826 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G029082P03LogY * q11EdgeS001G029082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G029082P03LogY) * q11EdgeS001G029082P03LogP6) / ((1 : Rat) - (q11EdgeS001G029082P03LogY ^ 2))))) + ((q11EdgeS001G029082P03LogUp - q11EdgeS001G029082P03LogDown) / q11EdgeS001G029082P03LogDown)) = N3.frac (-7272354747791921143692281805878955468832971882800260722186598014006388060273879961622783949083379790825411414166834989098125729397915202516743338683597124149) (30952112767584393815271259281824268580413065469853631001610323383704606593840284477190766501849885591108573591039991659259762860219971169227015102081978597376) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G029082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (30952112767584393815271259281824268580413065469853631001610323383704606593840284477190766501849885591108573591039991659259762860219971169227015102081978597376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (14759117492477604777942304268753179826933415160109344006352578822948745057029859770388968707013075633577620311279292897825128011808381638158328581849088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7272354747791921143692281805878955468832971882800260722186598014006388060273879961622783949083379790825411414166834989098125729397915202516743338683597124149 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 30952112767584393815271259281824268580413065469853631001610323383704606593840284477190766501849885591108573591039991659259762860219971169227015102081978597376) * (14759117492477604777942304268753179826933415160109344006352578822948745057029859770388968707013075633577620311279292897825128011808381638158328581849088000000000000000000000 : Int) = (16992752383545539640430874937654371356795337827630251445007853572528077856773734334231398861606358716657408531255355892522691890132519468284428661708447687851793443097455943 : Int) * 30952112767584393815271259281824268580413065469853631001610323383704606593840284477190766501849885591108573591039991659259762860219971169227015102081978597376 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G029082P03LogY * q11EdgeS001G029082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G029082P03LogY) * q11EdgeS001G029082P03LogP6) / ((1 : Rat) - (q11EdgeS001G029082P03LogY ^ 2))))) + ((q11EdgeS001G029082P03LogUp - q11EdgeS001G029082P03LogDown) / q11EdgeS001G029082P03LogDown)) + ((q11EdgeS001G029082P03LogK : Rat) * L2.hi)) = N3.frac (16992752383545539640430874937654371356795337827630251445007853572528077856773734334231398861606358716657408531255355892522691890132519468284428661708447687851793443097455943) (14759117492477604777942304268753179826933415160109344006352578822948745057029859770388968707013075633577620311279292897825128011808381638158328581849088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (14759117492477604777942304268753179826933415160109344006352578822948745057029859770388968707013075633577620311279292897825128011808381638158328581849088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1265910976254 : Int) * 14759117492477604777942304268753179826933415160109344006352578822948745057029859770388968707013075633577620311279292897825128011808381638158328581849088000000000000000000000 ≤ (16992752383482786678315227276872710012333515288014802142971199079548417722979435033534763961647677954672367888905977275402500464760026019865881989538181733708052774703289017 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7849391074426342298059762333138082137033179331519541551301607449499366732829813348002151307060651361614765953252256788022294778032905853557265953094522673326702502652936192 rfl
  have hInt115 : (16992752383482786678315227276872710012333515288014802142971199079548417722979435033534763961647677954672367888905977275402500464760026019865881989538181733708052774703289017 : Int) * 1099511627776 < ((1265910976254 : Int)+1) * 14759117492477604777942304268753179826933415160109344006352578822948745057029859770388968707013075633577620311279292897825128011808381638158328581849088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6909726418051262479882541935615097689900235828589802455050971373449378324200046422386817399952424271962854358027036109802833233775475784601062628754565326673297497347063807 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G029082P03LogY * q11EdgeS001G029082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G029082P03LogY) * q11EdgeS001G029082P03LogP6) / ((1 : Rat) - (q11EdgeS001G029082P03LogY ^ 2))))) + ((q11EdgeS001G029082P03LogK : Rat) * L2.lo))) = N3.frac (1265910976254) 1099511627776 := root129_rdn_cert (1265910976254 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (14759117492477604777942304268753179826933415160109344006352578822948745057029859770388968707013075633577620311279292897825128011808381638158328581849088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1265910976260 : Int)-1) * 14759117492477604777942304268753179826933415160109344006352578822948745057029859770388968707013075633577620311279292897825128011808381638158328581849088000000000000000000000 < (16992752383545539640430874937654371356795337827630251445007853572528077856773734334231398861606358716657408531255355892522691890132519468284428661708447687851793443097455943 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3051415135579738674879382368167326222595010690897875112908791502179612705976044115197307523703330824808588608805327846924553325562742128922580911267157261007415292375072767 rfl
  have hInt119 : (16992752383545539640430874937654371356795337827630251445007853572528077856773734334231398861606358716657408531255355892522691890132519468284428661708447687851793443097455943 : Int) * 1099511627776 ≤ (1265910976260 : Int) * 14759117492477604777942304268753179826933415160109344006352578822948745057029859770388968707013075633577620311279292897825128011808381638158328581849088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11707702356897866103062921900585853604338404469211468893443787320769132351053815655191661183309744808769031702473965050900574686245639509235747670581930738992584707624927232 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G029082P03LogY * q11EdgeS001G029082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G029082P03LogY) * q11EdgeS001G029082P03LogP6) / ((1 : Rat) - (q11EdgeS001G029082P03LogY ^ 2))))) + ((q11EdgeS001G029082P03LogUp - q11EdgeS001G029082P03LogDown) / q11EdgeS001G029082P03LogDown)) + ((q11EdgeS001G029082P03LogK : Rat) * L2.hi))) = N3.frac (1265910976260) 1099511627776 := root129_rup_cert (1265910976260 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G029082P03LogPositive.lo = N3.frac (632955488127) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G029082P03LogPositive.hi = N3.frac (316477744065) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1265910976254 : Int) * 549755813888 = (632955488127 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G029082P03LogY * q11EdgeS001G029082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G029082P03LogY) * q11EdgeS001G029082P03LogP6) / ((1 : Rat) - (q11EdgeS001G029082P03LogY ^ 2))))) + ((q11EdgeS001G029082P03LogK : Rat) * L2.lo))) = q11EdgeS001G029082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1265910976260 : Int) * 274877906944 = (316477744065 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G029082P03LogY * q11EdgeS001G029082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G029082P03LogY) * q11EdgeS001G029082P03LogP6) / ((1 : Rat) - (q11EdgeS001G029082P03LogY ^ 2))))) + ((q11EdgeS001G029082P03LogUp - q11EdgeS001G029082P03LogDown) / q11EdgeS001G029082P03LogDown)) + ((q11EdgeS001G029082P03LogK : Rat) * L2.hi))) = q11EdgeS001G029082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G029082P03LogValue : QI := ⟨((632955488127 : Rat) / 549755813888), ((316477744065 : Rat) / 274877906944)⟩
theorem q11EdgeS001G029082P03LogValue_exact : logI q11EdgeS001G029082P03LogArgument = q11EdgeS001G029082P03LogValue := by
  refine q11LogI082_exact q11EdgeS001G029082P03LogArgument q11EdgeS001G029082P03LogK q11EdgeS001G029082P03LogPositive q11EdgeS001G029082P03LogValue q11EdgeS001G029082P03LogK_exact q11EdgeS001G029082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P03LogArgument = N3.frac (31059154916812617362548360173130705281) (9821307728825514143702595829876562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9821307728825514143702595829876562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9821307728825514143702595829876562499 rfl
  have hInt7 : (0 : Int) * 9821307728825514143702595829876562500 < (31059154916812617362548360173130705281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31059154916812617362548360173130705280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G029082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G029082P03LogPositive.lo = N3.frac (632955488127) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G029082P03LogPositive.hi = N3.frac (316477744065) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G029082P03LogValue.lo = N3.frac (632955488127) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G029082P03LogValue.hi = N3.frac (316477744065) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (632955488127 : Int) * 549755813888 = (632955488127 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G029082P03LogPositive.lo = q11EdgeS001G029082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (316477744065 : Int) * 274877906944 = (316477744065 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G029082P03LogPositive.hi = q11EdgeS001G029082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G029082P03AtanMagnitude : Rat := ((1853326125595986197 : Rat) / 127277198125000000)
def q11EdgeS001G029082P03AtanReduced : Rat := ((127277198125000000 : Rat) / 1853326125595986197)
def q11EdgeS001G029082P03AtanRatio : Rat := ((127277198125000000 : Rat) / 1853326125595986197)
def q11EdgeS001G029082P03AtanDown : Rat := ((75508976729 : Rat) / 1099511627776)
def q11EdgeS001G029082P03AtanUp : Rat := ((37754488365 : Rat) / 549755813888)
def q11EdgeS001G029082P03AtanIndex : Nat := 0
theorem q11EdgeS001G029082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G029082P03AtanArgument = q11EdgeS001G029082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G029082P03AtanArgument = N3.frac (1853326125595986197) (127277198125000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (127277198125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127277198124999999 rfl
  have hInt5 : (0 : Int) * 127277198125000000 ≤ (1853326125595986197 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1853326125595986197 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G029082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G029082P03AtanMagnitude = N3.frac (1853326125595986197) (127277198125000000) := rfl
  have hInt8 : (127277198125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (127277198125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1853326125595986197 : Int) * 127277198125000000 = (1853326125595986197 : Int) * 127277198125000000 := rfl
  have hBridge11 : q11EdgeS001G029082P03AtanArgument = q11EdgeS001G029082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G029082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G029082P03AtanMagnitude = q11EdgeS001G029082P03AtanReduced := by
  have hBridge1 : q11EdgeS001G029082P03AtanMagnitude = N3.frac (1853326125595986197) (127277198125000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (127277198125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127277198124999999 rfl
  have hInt5 : (1 : Int) * 127277198125000000 < (1853326125595986197 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1726048927470986196 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G029082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (127277198125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1853326125595986197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1853326125595986197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 127277198125000000 * (1853326125595986197 : Int) = (127277198125000000 : Int) * 1 * (1853326125595986197 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G029082P03AtanMagnitude) = N3.frac (127277198125000000) (1853326125595986197) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G029082P03AtanReduced = N3.frac (127277198125000000) (1853326125595986197) := rfl
  have hInt14 : (1853326125595986197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1853326125595986197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (127277198125000000 : Int) * 1853326125595986197 = (127277198125000000 : Int) * 1853326125595986197 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G029082P03AtanMagnitude) = q11EdgeS001G029082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G029082P03AtanIndex_exact : atIdx q11EdgeS001G029082P03AtanReduced = q11EdgeS001G029082P03AtanIndex := by
  have hBridge1 : q11EdgeS001G029082P03AtanReduced = N3.frac (127277198125000000) (1853326125595986197) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1853326125595986197 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1853326125595986196 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (127277198125000000 : Int) * 8 < (1 : Int) * 1853326125595986197 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 835108540595986196 rfl
  have hBridge13 : q11EdgeS001G029082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G029082P03AtanIndex]
theorem q11EdgeS001G029082P03AtanRatio_exact : (q11EdgeS001G029082P03AtanReduced - (q11EdgeS001G029082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G029082P03AtanReduced * ((q11EdgeS001G029082P03AtanIndex : Rat) / 4)) = q11EdgeS001G029082P03AtanRatio := by
  have hBridge1 : q11EdgeS001G029082P03AtanReduced = N3.frac (127277198125000000) (1853326125595986197) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G029082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G029082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G029082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G029082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1853326125595986197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1853326125595986197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((127277198125000000 : Int) * 1 - (0 : Int) * 1853326125595986197) * (1853326125595986197 : Int) = (127277198125000000 : Int) * 1853326125595986197 * 1 := rfl
  have hBridge16 : (q11EdgeS001G029082P03AtanReduced - ((q11EdgeS001G029082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (127277198125000000) (1853326125595986197) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1853326125595986197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (127277198125000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1853326125595986197 * 1 := rfl
  have hBridge22 : (q11EdgeS001G029082P03AtanReduced * ((q11EdgeS001G029082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G029082P03AtanReduced * ((q11EdgeS001G029082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1853326125595986197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1853326125595986197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (127277198125000000 : Int) * 1 * (1853326125595986197 : Int) = (127277198125000000 : Int) * 1853326125595986197 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G029082P03AtanReduced - ((q11EdgeS001G029082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G029082P03AtanReduced * ((q11EdgeS001G029082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (127277198125000000) (1853326125595986197) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G029082P03AtanRatio = N3.frac (127277198125000000) (1853326125595986197) := rfl
  have hInt35 : (1853326125595986197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1853326125595986197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (127277198125000000 : Int) * 1853326125595986197 = (127277198125000000 : Int) * 1853326125595986197 := rfl
  have hBridge38 : ((q11EdgeS001G029082P03AtanReduced - ((q11EdgeS001G029082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G029082P03AtanReduced * ((q11EdgeS001G029082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G029082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G029082P03AtanDown_exact : rdn q11EdgeS001G029082P03AtanRatio = q11EdgeS001G029082P03AtanDown := by
  have hBridge1 : q11EdgeS001G029082P03AtanRatio = N3.frac (127277198125000000) (1853326125595986197) := rfl
  have hInt2 : 0 < (1853326125595986197 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (75508976729 : Int) * 1853326125595986197 ≤ (127277198125000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 312152114921790387 rfl
  have hInt4 : (127277198125000000 : Int) * 1099511627776 < ((75508976729 : Int)+1) * 1853326125595986197 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1541174010674195809 rfl
  have hBridge5 : (rdn q11EdgeS001G029082P03AtanRatio) = N3.frac (75508976729) 1099511627776 := root129_rdn_cert (75508976729 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G029082P03AtanDown = N3.frac (75508976729) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (75508976729 : Int) * 1099511627776 = (75508976729 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G029082P03AtanRatio) = q11EdgeS001G029082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G029082P03AtanUp_exact : rup q11EdgeS001G029082P03AtanRatio = q11EdgeS001G029082P03AtanUp := by
  have hBridge1 : q11EdgeS001G029082P03AtanRatio = N3.frac (127277198125000000) (1853326125595986197) := rfl
  have hInt2 : 0 < (1853326125595986197 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((75508976730 : Int)-1) * 1853326125595986197 < (127277198125000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312152114921790386 rfl
  have hInt4 : (127277198125000000 : Int) * 1099511627776 ≤ (75508976730 : Int) * 1853326125595986197 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1541174010674195810 rfl
  have hBridge5 : (rup q11EdgeS001G029082P03AtanRatio) = N3.frac (75508976730) 1099511627776 := root129_rup_cert (75508976730 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G029082P03AtanUp = N3.frac (37754488365) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (75508976730 : Int) * 549755813888 = (37754488365 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G029082P03AtanRatio) = q11EdgeS001G029082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G029082P03AtanH0 : Rat := ((8933469266266020347053550952427966172412711066715912315253040735706799212103169246510567396862126425590241627907544471114293 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G029082P03AtanH1 : Rat := ((2460107269983083380450281207710443394201947466787326423458713846502713464311469108105450140592851067 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G029082P03AtanH2 : Rat := ((1220315299650376918210662556164361663483583898456235429065356868207395918293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G029082P03AtanH3 : Rat := ((144159963118964586515324586137431204322625468934495 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G029082P03AtanH4 : Rat := ((13246869565660974949912967 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G029082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G029082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G029082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G029082P03AtanP1 : Rat := ((5701605566660663539441 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G029082P03AtanP2 : Rat := ((32508306037775866183896608569558709762592481 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G029082P03AtanP3 : Rat := ((185349538667691337422724317393221952960936617498552835317553543121 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G029082P03AtanP4 : Rat := ((1056789961445694836069342513426536964029253092929036638518700950837955524481350077735361 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G029082P03AtanP5 : Rat := ((6025399526969881680444851516222320983244042197057895390234249171833313427893330698058455220770170087983873201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G029082P03AtanP6 : Rat := ((34354451484326006281619847929744405129615957737322177353389564287262187228663673814475474075282558873286386789378848818700806420641 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G029082P03AtanH6_exact : hsum (-q11EdgeS001G029082P03AtanDown ^ 2) 6 0 = q11EdgeS001G029082P03AtanH6 := by
  have hBridge1 : q11EdgeS001G029082P03AtanDown = N3.frac (75508976729) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75508976729 : Int) * (75508976729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5701605566660663539441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082P03AtanDown * q11EdgeS001G029082P03AtanDown) = N3.frac (5701605566660663539441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P03AtanDown ^ 2) = (q11EdgeS001G029082P03AtanDown * q11EdgeS001G029082P03AtanDown) := pow_two q11EdgeS001G029082P03AtanDown
  have hBridge8 : (q11EdgeS001G029082P03AtanDown ^ 2) = N3.frac (5701605566660663539441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P03AtanDown ^ 2)) = N3.frac (-5701605566660663539441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5701605566660663539441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G029082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G029082P03AtanH5_exact : hsum (-q11EdgeS001G029082P03AtanDown ^ 2) 5 1 = q11EdgeS001G029082P03AtanH5 := by
  have hBridge1 : q11EdgeS001G029082P03AtanDown = N3.frac (75508976729) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75508976729 : Int) * (75508976729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5701605566660663539441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082P03AtanDown * q11EdgeS001G029082P03AtanDown) = N3.frac (5701605566660663539441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P03AtanDown ^ 2) = (q11EdgeS001G029082P03AtanDown * q11EdgeS001G029082P03AtanDown) := pow_two q11EdgeS001G029082P03AtanDown
  have hBridge8 : (q11EdgeS001G029082P03AtanDown ^ 2) = N3.frac (5701605566660663539441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P03AtanDown ^ 2)) = N3.frac (-5701605566660663539441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5701605566660663539441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5701605566660663539441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G029082P03AtanDown ^ 2)) * q11EdgeS001G029082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G029082P03AtanDown ^ 2)) * q11EdgeS001G029082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G029082P03AtanDown ^ 2)) * q11EdgeS001G029082P03AtanH6)) = q11EdgeS001G029082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082P03AtanDown ^ 2) 5 0 q11EdgeS001G029082P03AtanH6 q11EdgeS001G029082P03AtanH5 q11EdgeS001G029082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c6a3564429764d03 : q11EdgeS001G029082P03AtanH4 = N3.frac (13246869565660974949912967) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G029082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P03AtanH4_exact : hsum (-q11EdgeS001G029082P03AtanDown ^ 2) 4 2 = q11EdgeS001G029082P03AtanH4 := by
  have hBridge1 : q11EdgeS001G029082P03AtanDown = N3.frac (75508976729) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75508976729 : Int) * (75508976729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5701605566660663539441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082P03AtanDown * q11EdgeS001G029082P03AtanDown) = N3.frac (5701605566660663539441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P03AtanDown ^ 2) = (q11EdgeS001G029082P03AtanDown * q11EdgeS001G029082P03AtanDown) := pow_two q11EdgeS001G029082P03AtanDown
  have hBridge8 : (q11EdgeS001G029082P03AtanDown ^ 2) = N3.frac (5701605566660663539441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P03AtanDown ^ 2)) = N3.frac (-5701605566660663539441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5701605566660663539441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P03AtanH4 = N3.frac (13246869565660974949912967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c6a3564429764d03
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5701605566660663539441 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5701605566660663539441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G029082P03AtanDown ^ 2)) * q11EdgeS001G029082P03AtanH5) = N3.frac (-5701605566660663539441) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5701605566660663539441 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13246869565660974949912967 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G029082P03AtanDown ^ 2)) * q11EdgeS001G029082P03AtanH5)) = N3.frac (13246869565660974949912967) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13246869565660974949912967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13246869565660974949912967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G029082P03AtanDown ^ 2)) * q11EdgeS001G029082P03AtanH5)) = q11EdgeS001G029082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082P03AtanDown ^ 2) 4 1 q11EdgeS001G029082P03AtanH5 q11EdgeS001G029082P03AtanH4 q11EdgeS001G029082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bac7a6bc69cd792b : q11EdgeS001G029082P03AtanH3 = N3.frac (144159963118964586515324586137431204322625468934495) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G029082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P03AtanH3_exact : hsum (-q11EdgeS001G029082P03AtanDown ^ 2) 3 3 = q11EdgeS001G029082P03AtanH3 := by
  have hBridge1 : q11EdgeS001G029082P03AtanDown = N3.frac (75508976729) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75508976729 : Int) * (75508976729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5701605566660663539441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082P03AtanDown * q11EdgeS001G029082P03AtanDown) = N3.frac (5701605566660663539441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P03AtanDown ^ 2) = (q11EdgeS001G029082P03AtanDown * q11EdgeS001G029082P03AtanDown) := pow_two q11EdgeS001G029082P03AtanDown
  have hBridge8 : (q11EdgeS001G029082P03AtanDown ^ 2) = N3.frac (5701605566660663539441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P03AtanDown ^ 2)) = N3.frac (-5701605566660663539441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5701605566660663539441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P03AtanH3 = N3.frac (144159963118964586515324586137431204322625468934495) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bac7a6bc69cd792b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082P03AtanH4 = N3.frac (13246869565660974949912967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c6a3564429764d03
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5701605566660663539441 : Int) * (13246869565660974949912967 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-75528425256400340977173185925830660473121831447 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082P03AtanDown ^ 2)) * q11EdgeS001G029082P03AtanH4) = N3.frac (-75528425256400340977173185925830660473121831447) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-75528425256400340977173185925830660473121831447 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144159963118964586515324586137431204322625468934495 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G029082P03AtanDown ^ 2)) * q11EdgeS001G029082P03AtanH4)) = N3.frac (144159963118964586515324586137431204322625468934495) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144159963118964586515324586137431204322625468934495 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144159963118964586515324586137431204322625468934495 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G029082P03AtanDown ^ 2)) * q11EdgeS001G029082P03AtanH4)) = q11EdgeS001G029082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082P03AtanDown ^ 2) 3 2 q11EdgeS001G029082P03AtanH4 q11EdgeS001G029082P03AtanH3 q11EdgeS001G029082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e8faffbb2cb47ab7 : q11EdgeS001G029082P03AtanH2 = N3.frac (1220315299650376918210662556164361663483583898456235429065356868207395918293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G029082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P03AtanH2_exact : hsum (-q11EdgeS001G029082P03AtanDown ^ 2) 2 4 = q11EdgeS001G029082P03AtanH2 := by
  have hBridge1 : q11EdgeS001G029082P03AtanDown = N3.frac (75508976729) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75508976729 : Int) * (75508976729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5701605566660663539441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082P03AtanDown * q11EdgeS001G029082P03AtanDown) = N3.frac (5701605566660663539441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P03AtanDown ^ 2) = (q11EdgeS001G029082P03AtanDown * q11EdgeS001G029082P03AtanDown) := pow_two q11EdgeS001G029082P03AtanDown
  have hBridge8 : (q11EdgeS001G029082P03AtanDown ^ 2) = N3.frac (5701605566660663539441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P03AtanDown ^ 2)) = N3.frac (-5701605566660663539441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5701605566660663539441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P03AtanH2 = N3.frac (1220315299650376918210662556164361663483583898456235429065356868207395918293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e8faffbb2cb47ab7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082P03AtanH3 = N3.frac (144159963118964586515324586137431204322625468934495) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bac7a6bc69cd792b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5701605566660663539441 : Int) * (144159963118964586515324586137431204322625468934495 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-821943248208684438112522370096173596972488415713701782583245857677917295 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082P03AtanDown ^ 2)) * q11EdgeS001G029082P03AtanH3) = N3.frac (-821943248208684438112522370096173596972488415713701782583245857677917295) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-821943248208684438112522370096173596972488415713701782583245857677917295 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1220315299650376918210662556164361663483583898456235429065356868207395918293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G029082P03AtanDown ^ 2)) * q11EdgeS001G029082P03AtanH3)) = N3.frac (1220315299650376918210662556164361663483583898456235429065356868207395918293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1220315299650376918210662556164361663483583898456235429065356868207395918293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1220315299650376918210662556164361663483583898456235429065356868207395918293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G029082P03AtanDown ^ 2)) * q11EdgeS001G029082P03AtanH3)) = q11EdgeS001G029082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082P03AtanDown ^ 2) 2 3 q11EdgeS001G029082P03AtanH3 q11EdgeS001G029082P03AtanH2 q11EdgeS001G029082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a39c32e723c62e15 : q11EdgeS001G029082P03AtanH1 = N3.frac (2460107269983083380450281207710443394201947466787326423458713846502713464311469108105450140592851067) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G029082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P03AtanH1_exact : hsum (-q11EdgeS001G029082P03AtanDown ^ 2) 1 5 = q11EdgeS001G029082P03AtanH1 := by
  have hBridge1 : q11EdgeS001G029082P03AtanDown = N3.frac (75508976729) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75508976729 : Int) * (75508976729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5701605566660663539441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082P03AtanDown * q11EdgeS001G029082P03AtanDown) = N3.frac (5701605566660663539441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P03AtanDown ^ 2) = (q11EdgeS001G029082P03AtanDown * q11EdgeS001G029082P03AtanDown) := pow_two q11EdgeS001G029082P03AtanDown
  have hBridge8 : (q11EdgeS001G029082P03AtanDown ^ 2) = N3.frac (5701605566660663539441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P03AtanDown ^ 2)) = N3.frac (-5701605566660663539441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5701605566660663539441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P03AtanH1 = N3.frac (2460107269983083380450281207710443394201947466787326423458713846502713464311469108105450140592851067) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a39c32e723c62e15
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082P03AtanH2 = N3.frac (1220315299650376918210662556164361663483583898456235429065356868207395918293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e8faffbb2cb47ab7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5701605566660663539441 : Int) * (1220315299650376918210662556164361663483583898456235429065356868207395918293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-6957756505567764715968862915389298164176256534607525830119210531950318965170727171071069818894213 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082P03AtanDown ^ 2)) * q11EdgeS001G029082P03AtanH2) = N3.frac (-6957756505567764715968862915389298164176256534607525830119210531950318965170727171071069818894213) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-6957756505567764715968862915389298164176256534607525830119210531950318965170727171071069818894213 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2460107269983083380450281207710443394201947466787326423458713846502713464311469108105450140592851067 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G029082P03AtanDown ^ 2)) * q11EdgeS001G029082P03AtanH2)) = N3.frac (2460107269983083380450281207710443394201947466787326423458713846502713464311469108105450140592851067) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2460107269983083380450281207710443394201947466787326423458713846502713464311469108105450140592851067 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2460107269983083380450281207710443394201947466787326423458713846502713464311469108105450140592851067 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G029082P03AtanDown ^ 2)) * q11EdgeS001G029082P03AtanH2)) = q11EdgeS001G029082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082P03AtanDown ^ 2) 1 4 q11EdgeS001G029082P03AtanH2 q11EdgeS001G029082P03AtanH1 q11EdgeS001G029082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_79d46d8200e595d0 : q11EdgeS001G029082P03AtanH0 = N3.frac (8933469266266020347053550952427966172412711066715912315253040735706799212103169246510567396862126425590241627907544471114293) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G029082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P03AtanH0_exact : hsum (-q11EdgeS001G029082P03AtanDown ^ 2) 0 6 = q11EdgeS001G029082P03AtanH0 := by
  have hBridge1 : q11EdgeS001G029082P03AtanDown = N3.frac (75508976729) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75508976729 : Int) * (75508976729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5701605566660663539441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082P03AtanDown * q11EdgeS001G029082P03AtanDown) = N3.frac (5701605566660663539441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P03AtanDown ^ 2) = (q11EdgeS001G029082P03AtanDown * q11EdgeS001G029082P03AtanDown) := pow_two q11EdgeS001G029082P03AtanDown
  have hBridge8 : (q11EdgeS001G029082P03AtanDown ^ 2) = N3.frac (5701605566660663539441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P03AtanDown ^ 2)) = N3.frac (-5701605566660663539441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5701605566660663539441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P03AtanH0 = N3.frac (8933469266266020347053550952427966172412711066715912315253040735706799212103169246510567396862126425590241627907544471114293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_79d46d8200e595d0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082P03AtanH1 = N3.frac (2460107269983083380450281207710443394201947466787326423458713846502713464311469108105450140592851067) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a39c32e723c62e15
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5701605566660663539441 : Int) * (2460107269983083380450281207710443394201947466787326423458713846502713464311469108105450140592851067 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-14026561305117916104208978562469972139719505437347156705193934706544798185185492881153752253551160335162862978025593433547 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082P03AtanDown ^ 2)) * q11EdgeS001G029082P03AtanH1) = N3.frac (-14026561305117916104208978562469972139719505437347156705193934706544798185185492881153752253551160335162862978025593433547) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-14026561305117916104208978562469972139719505437347156705193934706544798185185492881153752253551160335162862978025593433547 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8933469266266020347053550952427966172412711066715912315253040735706799212103169246510567396862126425590241627907544471114293 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G029082P03AtanDown ^ 2)) * q11EdgeS001G029082P03AtanH1)) = N3.frac (8933469266266020347053550952427966172412711066715912315253040735706799212103169246510567396862126425590241627907544471114293) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8933469266266020347053550952427966172412711066715912315253040735706799212103169246510567396862126425590241627907544471114293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8933469266266020347053550952427966172412711066715912315253040735706799212103169246510567396862126425590241627907544471114293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G029082P03AtanDown ^ 2)) * q11EdgeS001G029082P03AtanH1)) = q11EdgeS001G029082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082P03AtanDown ^ 2) 0 5 q11EdgeS001G029082P03AtanH1 q11EdgeS001G029082P03AtanH0 q11EdgeS001G029082P03AtanH1_exact hBridge33
theorem q11EdgeS001G029082P03AtanP0_exact : (q11EdgeS001G029082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G029082P03AtanP0 := by
  have hBridge1 : q11EdgeS001G029082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G029082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_592d89a014753a9b : q11EdgeS001G029082P03AtanP1 = N3.frac (5701605566660663539441) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G029082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P03AtanP1_exact : (q11EdgeS001G029082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G029082P03AtanP1 := by
  have hBridge1 : q11EdgeS001G029082P03AtanP1 = N3.frac (5701605566660663539441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_592d89a014753a9b
  have hBridge2 : q11EdgeS001G029082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G029082P03AtanDown = N3.frac (75508976729) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (75508976729 : Int) * (75508976729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5701605566660663539441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G029082P03AtanDown * q11EdgeS001G029082P03AtanDown) = N3.frac (5701605566660663539441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P03AtanDown ^ 2) = (q11EdgeS001G029082P03AtanDown * q11EdgeS001G029082P03AtanDown) := pow_two q11EdgeS001G029082P03AtanDown
  have hBridge10 : (q11EdgeS001G029082P03AtanDown ^ 2) = N3.frac (5701605566660663539441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5701605566660663539441 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5701605566660663539441 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P03AtanP0 * (q11EdgeS001G029082P03AtanDown ^ 2)) = N3.frac (5701605566660663539441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5701605566660663539441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5701605566660663539441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082P03AtanP0 * (q11EdgeS001G029082P03AtanDown ^ 2)) = q11EdgeS001G029082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P03AtanDown ^ 2) 0 q11EdgeS001G029082P03AtanP0 q11EdgeS001G029082P03AtanP1 q11EdgeS001G029082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bb21b4b130ffca14 : q11EdgeS001G029082P03AtanP2 = N3.frac (32508306037775866183896608569558709762592481) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G029082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P03AtanP2_exact : (q11EdgeS001G029082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G029082P03AtanP2 := by
  have hBridge1 : q11EdgeS001G029082P03AtanP2 = N3.frac (32508306037775866183896608569558709762592481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bb21b4b130ffca14
  have hBridge2 : q11EdgeS001G029082P03AtanP1 = N3.frac (5701605566660663539441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_592d89a014753a9b
  have hBridge3 : q11EdgeS001G029082P03AtanDown = N3.frac (75508976729) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (75508976729 : Int) * (75508976729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5701605566660663539441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G029082P03AtanDown * q11EdgeS001G029082P03AtanDown) = N3.frac (5701605566660663539441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P03AtanDown ^ 2) = (q11EdgeS001G029082P03AtanDown * q11EdgeS001G029082P03AtanDown) := pow_two q11EdgeS001G029082P03AtanDown
  have hBridge10 : (q11EdgeS001G029082P03AtanDown ^ 2) = N3.frac (5701605566660663539441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5701605566660663539441 : Int) * (5701605566660663539441 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (32508306037775866183896608569558709762592481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P03AtanP1 * (q11EdgeS001G029082P03AtanDown ^ 2)) = N3.frac (32508306037775866183896608569558709762592481) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32508306037775866183896608569558709762592481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (32508306037775866183896608569558709762592481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082P03AtanP1 * (q11EdgeS001G029082P03AtanDown ^ 2)) = q11EdgeS001G029082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P03AtanDown ^ 2) 1 q11EdgeS001G029082P03AtanP1 q11EdgeS001G029082P03AtanP2 q11EdgeS001G029082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7fde4f9bb27ceac3 : q11EdgeS001G029082P03AtanP3 = N3.frac (185349538667691337422724317393221952960936617498552835317553543121) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G029082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P03AtanP3_exact : (q11EdgeS001G029082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G029082P03AtanP3 := by
  have hBridge1 : q11EdgeS001G029082P03AtanP3 = N3.frac (185349538667691337422724317393221952960936617498552835317553543121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7fde4f9bb27ceac3
  have hBridge2 : q11EdgeS001G029082P03AtanP2 = N3.frac (32508306037775866183896608569558709762592481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bb21b4b130ffca14
  have hBridge3 : q11EdgeS001G029082P03AtanDown = N3.frac (75508976729) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (75508976729 : Int) * (75508976729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5701605566660663539441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G029082P03AtanDown * q11EdgeS001G029082P03AtanDown) = N3.frac (5701605566660663539441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P03AtanDown ^ 2) = (q11EdgeS001G029082P03AtanDown * q11EdgeS001G029082P03AtanDown) := pow_two q11EdgeS001G029082P03AtanDown
  have hBridge10 : (q11EdgeS001G029082P03AtanDown ^ 2) = N3.frac (5701605566660663539441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32508306037775866183896608569558709762592481 : Int) * (5701605566660663539441 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (185349538667691337422724317393221952960936617498552835317553543121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P03AtanP2 * (q11EdgeS001G029082P03AtanDown ^ 2)) = N3.frac (185349538667691337422724317393221952960936617498552835317553543121) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (185349538667691337422724317393221952960936617498552835317553543121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (185349538667691337422724317393221952960936617498552835317553543121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082P03AtanP2 * (q11EdgeS001G029082P03AtanDown ^ 2)) = q11EdgeS001G029082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P03AtanDown ^ 2) 2 q11EdgeS001G029082P03AtanP2 q11EdgeS001G029082P03AtanP3 q11EdgeS001G029082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0d860a8045b69e53 : q11EdgeS001G029082P03AtanP4 = N3.frac (1056789961445694836069342513426536964029253092929036638518700950837955524481350077735361) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G029082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P03AtanP4_exact : (q11EdgeS001G029082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G029082P03AtanP4 := by
  have hBridge1 : q11EdgeS001G029082P03AtanP4 = N3.frac (1056789961445694836069342513426536964029253092929036638518700950837955524481350077735361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0d860a8045b69e53
  have hBridge2 : q11EdgeS001G029082P03AtanP3 = N3.frac (185349538667691337422724317393221952960936617498552835317553543121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7fde4f9bb27ceac3
  have hBridge3 : q11EdgeS001G029082P03AtanDown = N3.frac (75508976729) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (75508976729 : Int) * (75508976729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5701605566660663539441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G029082P03AtanDown * q11EdgeS001G029082P03AtanDown) = N3.frac (5701605566660663539441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P03AtanDown ^ 2) = (q11EdgeS001G029082P03AtanDown * q11EdgeS001G029082P03AtanDown) := pow_two q11EdgeS001G029082P03AtanDown
  have hBridge10 : (q11EdgeS001G029082P03AtanDown ^ 2) = N3.frac (5701605566660663539441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (185349538667691337422724317393221952960936617498552835317553543121 : Int) * (5701605566660663539441 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1056789961445694836069342513426536964029253092929036638518700950837955524481350077735361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P03AtanP3 * (q11EdgeS001G029082P03AtanDown ^ 2)) = N3.frac (1056789961445694836069342513426536964029253092929036638518700950837955524481350077735361) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1056789961445694836069342513426536964029253092929036638518700950837955524481350077735361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1056789961445694836069342513426536964029253092929036638518700950837955524481350077735361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082P03AtanP3 * (q11EdgeS001G029082P03AtanDown ^ 2)) = q11EdgeS001G029082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P03AtanDown ^ 2) 3 q11EdgeS001G029082P03AtanP3 q11EdgeS001G029082P03AtanP4 q11EdgeS001G029082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_86df2b964953c74b : q11EdgeS001G029082P03AtanP5 = N3.frac (6025399526969881680444851516222320983244042197057895390234249171833313427893330698058455220770170087983873201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G029082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P03AtanP5_exact : (q11EdgeS001G029082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G029082P03AtanP5 := by
  have hBridge1 : q11EdgeS001G029082P03AtanP5 = N3.frac (6025399526969881680444851516222320983244042197057895390234249171833313427893330698058455220770170087983873201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_86df2b964953c74b
  have hBridge2 : q11EdgeS001G029082P03AtanP4 = N3.frac (1056789961445694836069342513426536964029253092929036638518700950837955524481350077735361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0d860a8045b69e53
  have hBridge3 : q11EdgeS001G029082P03AtanDown = N3.frac (75508976729) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (75508976729 : Int) * (75508976729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5701605566660663539441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G029082P03AtanDown * q11EdgeS001G029082P03AtanDown) = N3.frac (5701605566660663539441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P03AtanDown ^ 2) = (q11EdgeS001G029082P03AtanDown * q11EdgeS001G029082P03AtanDown) := pow_two q11EdgeS001G029082P03AtanDown
  have hBridge10 : (q11EdgeS001G029082P03AtanDown ^ 2) = N3.frac (5701605566660663539441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1056789961445694836069342513426536964029253092929036638518700950837955524481350077735361 : Int) * (5701605566660663539441 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (6025399526969881680444851516222320983244042197057895390234249171833313427893330698058455220770170087983873201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P03AtanP4 * (q11EdgeS001G029082P03AtanDown ^ 2)) = N3.frac (6025399526969881680444851516222320983244042197057895390234249171833313427893330698058455220770170087983873201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6025399526969881680444851516222320983244042197057895390234249171833313427893330698058455220770170087983873201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (6025399526969881680444851516222320983244042197057895390234249171833313427893330698058455220770170087983873201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082P03AtanP4 * (q11EdgeS001G029082P03AtanDown ^ 2)) = q11EdgeS001G029082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P03AtanDown ^ 2) 4 q11EdgeS001G029082P03AtanP4 q11EdgeS001G029082P03AtanP5 q11EdgeS001G029082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_beadcbef505563c8 : q11EdgeS001G029082P03AtanP6 = N3.frac (34354451484326006281619847929744405129615957737322177353389564287262187228663673814475474075282558873286386789378848818700806420641) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G029082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P03AtanP6_exact : (q11EdgeS001G029082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G029082P03AtanP6 := by
  have hBridge1 : q11EdgeS001G029082P03AtanP6 = N3.frac (34354451484326006281619847929744405129615957737322177353389564287262187228663673814475474075282558873286386789378848818700806420641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_beadcbef505563c8
  have hBridge2 : q11EdgeS001G029082P03AtanP5 = N3.frac (6025399526969881680444851516222320983244042197057895390234249171833313427893330698058455220770170087983873201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_86df2b964953c74b
  have hBridge3 : q11EdgeS001G029082P03AtanDown = N3.frac (75508976729) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (75508976729 : Int) * (75508976729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5701605566660663539441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G029082P03AtanDown * q11EdgeS001G029082P03AtanDown) = N3.frac (5701605566660663539441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P03AtanDown ^ 2) = (q11EdgeS001G029082P03AtanDown * q11EdgeS001G029082P03AtanDown) := pow_two q11EdgeS001G029082P03AtanDown
  have hBridge10 : (q11EdgeS001G029082P03AtanDown ^ 2) = N3.frac (5701605566660663539441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6025399526969881680444851516222320983244042197057895390234249171833313427893330698058455220770170087983873201 : Int) * (5701605566660663539441 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (34354451484326006281619847929744405129615957737322177353389564287262187228663673814475474075282558873286386789378848818700806420641 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P03AtanP5 * (q11EdgeS001G029082P03AtanDown ^ 2)) = N3.frac (34354451484326006281619847929744405129615957737322177353389564287262187228663673814475474075282558873286386789378848818700806420641) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34354451484326006281619847929744405129615957737322177353389564287262187228663673814475474075282558873286386789378848818700806420641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (34354451484326006281619847929744405129615957737322177353389564287262187228663673814475474075282558873286386789378848818700806420641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082P03AtanP5 * (q11EdgeS001G029082P03AtanDown ^ 2)) = q11EdgeS001G029082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P03AtanDown ^ 2) 5 q11EdgeS001G029082P03AtanP5 q11EdgeS001G029082P03AtanP6 q11EdgeS001G029082P03AtanP5_exact hBridge19
def q11EdgeS001G029082P03AtanSeries : QI := ⟨((10601363795385322995358509794365260647793967693228537592290470339380568487416194867096438960554702168402723258921304890466769162708480827543186093199367382991551 : Rat) / (45045 * 2 ^ 520)), ((10601363795525960135708973900424026513612560887983542176955513721809966162897213672698243638601011783200598826614176488080014957721408607099800599936315268562241 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G029082P03AtanShifted : QI := ⟨((10601363795385322995358509794365260647793967693228537592290470339380568487416194867096438960554702168402723258921304890466769162708480827543186093199367382991551 : Rat) / (45045 * 2 ^ 520)), ((10601363795525960135708973900424026513612560887983542176955513721809966162897213672698243638601011783200598826614176488080014957721408607099800599936315268562241 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G029082P03AtanPositive : QI := ⟨((4430069628278655627302634842279469566538234873486162110265386174925245206599551458895854420920420818548666716925832206252345850764801632111286007845424006808085392607317874307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4430069628281338067891081004170648158311210652037102776051076438009023314355144812585035494295868628854596421882399200894329389886038450762148127646193163762317293638066874749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G029082P03AtanValue : QI := ⟨((412929555315 : Rat) / 274877906944), ((825859110631 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_3f8a82446e81d0db : q11EdgeS001G029082P03AtanSeries.lo = N3.frac (10601363795385322995358509794365260647793967693228537592290470339380568487416194867096438960554702168402723258921304890466769162708480827543186093199367382991551) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G029082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4555d9c44fa57734 : q11EdgeS001G029082P03AtanSeries.hi = N3.frac (10601363795525960135708973900424026513612560887983542176955513721809966162897213672698243638601011783200598826614176488080014957721408607099800599936315268562241) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G029082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P03AtanSeries_exact : atser q11EdgeS001G029082P03AtanRatio = q11EdgeS001G029082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G029082P03AtanRatio q11EdgeS001G029082P03AtanDown q11EdgeS001G029082P03AtanUp q11EdgeS001G029082P03AtanH0 q11EdgeS001G029082P03AtanP6 q11EdgeS001G029082P03AtanSeries
    q11EdgeS001G029082P03AtanDown_exact q11EdgeS001G029082P03AtanUp_exact q11EdgeS001G029082P03AtanH0_exact q11EdgeS001G029082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P03AtanDown = N3.frac (75508976729) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G029082P03AtanUp = N3.frac (37754488365) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G029082P03AtanH0 = N3.frac (8933469266266020347053550952427966172412711066715912315253040735706799212103169246510567396862126425590241627907544471114293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_79d46d8200e595d0
  have hBridge7 : q11EdgeS001G029082P03AtanP6 = N3.frac (34354451484326006281619847929744405129615957737322177353389564287262187228663673814475474075282558873286386789378848818700806420641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_beadcbef505563c8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (75508976729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75508976729 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G029082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (75508976729 : Int) * (8933469266266020347053550952427966172412711066715912315253040735706799212103169246510567396862126425590241627907544471114293 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (674557122935717635109107082583699083761510601720452589466446364658973741073773741781914898022248411891349505171157852432901762836287597 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G029082P03AtanDown * q11EdgeS001G029082P03AtanH0) = N3.frac (674557122935717635109107082583699083761510601720452589466446364658973741073773741781914898022248411891349505171157852432901762836287597) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (75508976729 : Int) * (34354451484326006281619847929744405129615957737322177353389564287262187228663673814475474075282558873286386789378848818700806420641 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2594069477667531916568340917751589113850119581494507784552703419038329966570806347824875235291753532062554239831700519816088332029715054263289 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G029082P03AtanDown * q11EdgeS001G029082P03AtanP6) = N3.frac (2594069477667531916568340917751589113850119581494507784552703419038329966570806347824875235291753532062554239831700519816088332029715054263289) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2594069477667531916568340917751589113850119581494507784552703419038329966570806347824875235291753532062554239831700519816088332029715054263289 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2594069477667531916568340917751589113850119581494507784552703419038329966570806347824875235291753532062554239831700519816088332029715054263289 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G029082P03AtanDown * q11EdgeS001G029082P03AtanP6) / (13 : Rat)) = N3.frac (2594069477667531916568340917751589113850119581494507784552703419038329966570806347824875235291753532062554239831700519816088332029715054263289) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((674557122935717635109107082583699083761510601720452589466446364658973741073773741781914898022248411891349505171157852432901762836287597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2594069477667531916568340917751589113850119581494507784552703419038329966570806347824875235291753532062554239831700519816088332029715054263289 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10601363795385322995358509794365260647793967693228537592290470339380568487416194867096438960554702168402723258921304890466769162708480827543186093199367382991551 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G029082P03AtanDown * q11EdgeS001G029082P03AtanH0) - ((q11EdgeS001G029082P03AtanDown * q11EdgeS001G029082P03AtanP6) / (13 : Rat))) = N3.frac (10601363795385322995358509794365260647793967693228537592290470339380568487416194867096438960554702168402723258921304890466769162708480827543186093199367382991551) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((674557122935717635109107082583699083761510601720452589466446364658973741073773741781914898022248411891349505171157852432901762836287597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2594069477667531916568340917751589113850119581494507784552703419038329966570806347824875235291753532062554239831700519816088332029715054263289 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10601363795385340972259990030361442466396527711741096573619170096319515437650888802723107296242692594788103830773282083967651196393083153035327059124693427584321 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G029082P03AtanDown * q11EdgeS001G029082P03AtanH0) + ((q11EdgeS001G029082P03AtanDown * q11EdgeS001G029082P03AtanP6) / (13 : Rat))) = N3.frac (10601363795385340972259990030361442466396527711741096573619170096319515437650888802723107296242692594788103830773282083967651196393083153035327059124693427584321) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((37754488365 : Int) * 1099511627776 - (75508976729 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G029082P03AtanUp - q11EdgeS001G029082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((10601363795385340972259990030361442466396527711741096573619170096319515437650888802723107296242692594788103830773282083967651196393083153035327059124693427584321 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10601363795525960135708973900424026513612560887983542176955513721809966162897213672698243638601011783200598826614176488080014957721408607099800599936315268562241 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G029082P03AtanDown * q11EdgeS001G029082P03AtanH0) + ((q11EdgeS001G029082P03AtanDown * q11EdgeS001G029082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G029082P03AtanUp - q11EdgeS001G029082P03AtanDown)) = N3.frac (10601363795525960135708973900424026513612560887983542176955513721809966162897213672698243638601011783200598826614176488080014957721408607099800599936315268562241) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G029082P03AtanSeries.lo = N3.frac (10601363795385322995358509794365260647793967693228537592290470339380568487416194867096438960554702168402723258921304890466769162708480827543186093199367382991551) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f8a82446e81d0db
  have hBridge52 : q11EdgeS001G029082P03AtanSeries.hi = N3.frac (10601363795525960135708973900424026513612560887983542176955513721809966162897213672698243638601011783200598826614176488080014957721408607099800599936315268562241) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4555d9c44fa57734
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (10601363795385322995358509794365260647793967693228537592290470339380568487416194867096438960554702168402723258921304890466769162708480827543186093199367382991551 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10601363795385322995358509794365260647793967693228537592290470339380568487416194867096438960554702168402723258921304890466769162708480827543186093199367382991551 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G029082P03AtanDown * q11EdgeS001G029082P03AtanH0) - ((q11EdgeS001G029082P03AtanDown * q11EdgeS001G029082P03AtanP6) / (13 : Rat))) = q11EdgeS001G029082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (10601363795525960135708973900424026513612560887983542176955513721809966162897213672698243638601011783200598826614176488080014957721408607099800599936315268562241 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10601363795525960135708973900424026513612560887983542176955513721809966162897213672698243638601011783200598826614176488080014957721408607099800599936315268562241 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G029082P03AtanDown * q11EdgeS001G029082P03AtanH0) + ((q11EdgeS001G029082P03AtanDown * q11EdgeS001G029082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G029082P03AtanUp - q11EdgeS001G029082P03AtanDown)) = q11EdgeS001G029082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9c508700c426ce62 : q11EdgeS001G029082P03AtanShifted.lo = N3.frac (10601363795385322995358509794365260647793967693228537592290470339380568487416194867096438960554702168402723258921304890466769162708480827543186093199367382991551) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G029082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_68cee694e73ac99f : q11EdgeS001G029082P03AtanShifted.hi = N3.frac (10601363795525960135708973900424026513612560887983542176955513721809966162897213672698243638601011783200598826614176488080014957721408607099800599936315268562241) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G029082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P03AtanShifted_exact : atanS q11EdgeS001G029082P03AtanReduced = q11EdgeS001G029082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G029082P03AtanReduced q11EdgeS001G029082P03AtanRatio q11EdgeS001G029082P03AtanIndex q11EdgeS001G029082P03AtanSeries q11EdgeS001G029082P03AtanShifted
    q11EdgeS001G029082P03AtanIndex_exact q11EdgeS001G029082P03AtanRatio_exact q11EdgeS001G029082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P03AtanSeries.lo = N3.frac (10601363795385322995358509794365260647793967693228537592290470339380568487416194867096438960554702168402723258921304890466769162708480827543186093199367382991551) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f8a82446e81d0db
  have hBridge5 : q11EdgeS001G029082P03AtanSeries.hi = N3.frac (10601363795525960135708973900424026513612560887983542176955513721809966162897213672698243638601011783200598826614176488080014957721408607099800599936315268562241) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4555d9c44fa57734
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (10601363795385322995358509794365260647793967693228537592290470339380568487416194867096438960554702168402723258921304890466769162708480827543186093199367382991551 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10601363795385322995358509794365260647793967693228537592290470339380568487416194867096438960554702168402723258921304890466769162708480827543186093199367382991551 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G029082P03AtanSeries.lo) = N3.frac (10601363795385322995358509794365260647793967693228537592290470339380568487416194867096438960554702168402723258921304890466769162708480827543186093199367382991551) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (10601363795525960135708973900424026513612560887983542176955513721809966162897213672698243638601011783200598826614176488080014957721408607099800599936315268562241 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10601363795525960135708973900424026513612560887983542176955513721809966162897213672698243638601011783200598826614176488080014957721408607099800599936315268562241 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G029082P03AtanSeries.hi) = N3.frac (10601363795525960135708973900424026513612560887983542176955513721809966162897213672698243638601011783200598826614176488080014957721408607099800599936315268562241) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G029082P03AtanShifted.lo = N3.frac (10601363795385322995358509794365260647793967693228537592290470339380568487416194867096438960554702168402723258921304890466769162708480827543186093199367382991551) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c508700c426ce62
  have hBridge17 : q11EdgeS001G029082P03AtanShifted.hi = N3.frac (10601363795525960135708973900424026513612560887983542176955513721809966162897213672698243638601011783200598826614176488080014957721408607099800599936315268562241) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_68cee694e73ac99f
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (10601363795385322995358509794365260647793967693228537592290470339380568487416194867096438960554702168402723258921304890466769162708480827543186093199367382991551 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10601363795385322995358509794365260647793967693228537592290470339380568487416194867096438960554702168402723258921304890466769162708480827543186093199367382991551 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G029082P03AtanSeries.lo) = q11EdgeS001G029082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (10601363795525960135708973900424026513612560887983542176955513721809966162897213672698243638601011783200598826614176488080014957721408607099800599936315268562241 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10601363795525960135708973900424026513612560887983542176955513721809966162897213672698243638601011783200598826614176488080014957721408607099800599936315268562241 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G029082P03AtanSeries.hi) = q11EdgeS001G029082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G029082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ff2a7c299ec8e58a : q11EdgeS001G029082P03AtanPositive.lo = N3.frac (4430069628278655627302634842279469566538234873486162110265386174925245206599551458895854420920420818548666716925832206252345850764801632111286007845424006808085392607317874307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G029082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e182ea287ab8d32e : q11EdgeS001G029082P03AtanPositive.hi = N3.frac (4430069628281338067891081004170648158311210652037102776051076438009023314355144812585035494295868628854596421882399200894329389886038450762148127646193163762317293638066874749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G029082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P03AtanPositive_exact : atanP q11EdgeS001G029082P03AtanMagnitude = q11EdgeS001G029082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G029082P03AtanMagnitude q11EdgeS001G029082P03AtanReduced q11EdgeS001G029082P03AtanShifted q11EdgeS001G029082P03AtanPositive
    q11EdgeS001G029082P03AtanReduced_exact q11EdgeS001G029082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P03AtanMagnitude = N3.frac (1853326125595986197) (127277198125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (127277198125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127277198124999999 rfl
  have hInt7 : (1 : Int) * 127277198125000000 < (1853326125595986197 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1726048927470986196 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G029082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G029082P03AtanShifted.lo = N3.frac (10601363795385322995358509794365260647793967693228537592290470339380568487416194867096438960554702168402723258921304890466769162708480827543186093199367382991551) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c508700c426ce62
  have hBridge24 : q11EdgeS001G029082P03AtanShifted.hi = N3.frac (10601363795525960135708973900424026513612560887983542176955513721809966162897213672698243638601011783200598826614176488080014957721408607099800599936315268562241) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_68cee694e73ac99f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (10601363795525960135708973900424026513612560887983542176955513721809966162897213672698243638601011783200598826614176488080014957721408607099800599936315268562241 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4430069628278655627302634842279469566538234873486162110265386174925245206599551458895854420920420818548666716925832206252345850764801632111286007845424006808085392607317874307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G029082P03AtanShifted.hi) = N3.frac (4430069628278655627302634842279469566538234873486162110265386174925245206599551458895854420920420818548666716925832206252345850764801632111286007845424006808085392607317874307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (10601363795385322995358509794365260647793967693228537592290470339380568487416194867096438960554702168402723258921304890466769162708480827543186093199367382991551 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4430069628281338067891081004170648158311210652037102776051076438009023314355144812585035494295868628854596421882399200894329389886038450762148127646193163762317293638066874749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G029082P03AtanShifted.lo) = N3.frac (4430069628281338067891081004170648158311210652037102776051076438009023314355144812585035494295868628854596421882399200894329389886038450762148127646193163762317293638066874749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G029082P03AtanPositive.lo = N3.frac (4430069628278655627302634842279469566538234873486162110265386174925245206599551458895854420920420818548666716925832206252345850764801632111286007845424006808085392607317874307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff2a7c299ec8e58a
  have hBridge46 : q11EdgeS001G029082P03AtanPositive.hi = N3.frac (4430069628281338067891081004170648158311210652037102776051076438009023314355144812585035494295868628854596421882399200894329389886038450762148127646193163762317293638066874749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e182ea287ab8d32e
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4430069628278655627302634842279469566538234873486162110265386174925245206599551458895854420920420818548666716925832206252345850764801632111286007845424006808085392607317874307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4430069628278655627302634842279469566538234873486162110265386174925245206599551458895854420920420818548666716925832206252345850764801632111286007845424006808085392607317874307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G029082P03AtanShifted.hi) = q11EdgeS001G029082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4430069628281338067891081004170648158311210652037102776051076438009023314355144812585035494295868628854596421882399200894329389886038450762148127646193163762317293638066874749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4430069628281338067891081004170648158311210652037102776051076438009023314355144812585035494295868628854596421882399200894329389886038450762148127646193163762317293638066874749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G029082P03AtanShifted.lo) = q11EdgeS001G029082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G029082P03AtanValue_exact : atanI q11EdgeS001G029082P03AtanArgument = q11EdgeS001G029082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G029082P03AtanArgument q11EdgeS001G029082P03AtanMagnitude q11EdgeS001G029082P03AtanPositive q11EdgeS001G029082P03AtanValue
    q11EdgeS001G029082P03AtanMagnitude_exact q11EdgeS001G029082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P03AtanArgument = N3.frac (1853326125595986197) (127277198125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (127277198125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127277198124999999 rfl
  have hInt7 : (0 : Int) * 127277198125000000 ≤ (1853326125595986197 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1853326125595986197 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G029082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G029082P03AtanPositive.lo = N3.frac (4430069628278655627302634842279469566538234873486162110265386174925245206599551458895854420920420818548666716925832206252345850764801632111286007845424006808085392607317874307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff2a7c299ec8e58a
  have hBridge10 : q11EdgeS001G029082P03AtanPositive.hi = N3.frac (4430069628281338067891081004170648158311210652037102776051076438009023314355144812585035494295868628854596421882399200894329389886038450762148127646193163762317293638066874749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e182ea287ab8d32e
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1651718221260 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4430069628278655627302634842279469566538234873486162110265386174925245206599551458895854420920420818548666716925832206252345850764801632111286007845424006808085392607317874307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1491820368826870466791209829389378886424989573159566303748555807571757280130159147263382206307566939536790176044863692704215139460535965388685098311691679680112748749737951232 rfl
  have hInt13 : (4430069628278655627302634842279469566538234873486162110265386174925245206599551458895854420920420818548666716925832206252345850764801632111286007845424006808085392607317874307 : Int) * 1099511627776 < ((1651718221260 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1457177229826763743903672768482605189806983246120630765096941385946049657050812159230955819868840115640443637685655175267988686961652185213058572193577158719887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G029082P03AtanPositive.lo) = N3.frac (1651718221260) 1099511627776 := root129_rdn_cert (1651718221260 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1651718221262 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4430069628281338067891081004170648158311210652037102776051076438009023314355144812585035494295868628854596421882399200894329389886038450762148127646193163762317293638066874749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1492197387988087015605719246945394932158694727896860365901607332399528626467564588218560882538798326185948021917936273320482398231473382668558007369170675385878453218101428223 rfl
  have hInt17 : (4430069628281338067891081004170648158311210652037102776051076438009023314355144812585035494295868628854596421882399200894329389886038450762148127646193163762317293638066874749 : Int) * 1099511627776 ≤ (1651718221262 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1456800210665547195089163350926589144073278091383336702943889861118278310713406718275777143637608728991285791812582594651721428190714767933185663136098163014121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G029082P03AtanPositive.hi) = N3.frac (1651718221262) 1099511627776 := root129_rup_cert (1651718221262 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G029082P03AtanValue.lo = N3.frac (412929555315) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G029082P03AtanValue.hi = N3.frac (825859110631) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1651718221260 : Int) * 274877906944 = (412929555315 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G029082P03AtanPositive.lo) = q11EdgeS001G029082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1651718221262 : Int) * 549755813888 = (825859110631 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G029082P03AtanPositive.hi) = q11EdgeS001G029082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G029082P03 : EV := ⟨⟨((-39155804135 : Rat) / 68719476736), ((-313246433077 : Rat) / 549755813888)⟩, ⟨((632955488127 : Rat) / 1099511627776), ((316477744065 : Rat) / 549755813888)⟩, ⟨((412929555315 : Rat) / 274877906944), ((825859110631 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G029082P03AtU_exact : edge q11EdgeS001G029082P03U q11EdgeS001G029082Y = q11EdgeS001G029082P03 := by
  refine q11Edge082_exact q11EdgeS001G029082P03U q11EdgeS001G029082Y q11EdgeS001G029082P03LogArgument q11EdgeS001G029082P03AtanArgument q11EdgeS001G029082P03LogValue q11EdgeS001G029082P03AtanValue q11EdgeS001G029082P03
    q11EdgeS001G029082P03LogArgument_exact q11EdgeS001G029082P03AtanArgument_exact q11EdgeS001G029082P03LogValue_exact q11EdgeS001G029082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P03U = N3.frac (5559978376787958591) (3133896572770951250) := rfl
  have hBridge5 : q11EdgeS001G029082Y = N3.frac (305465275500000) (2507117258216761) := rfl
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
  have hInt17 : 0 < (3133896572770951250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3133896572770951249 rfl
  have hInt18 : (0 : Int) * 3133896572770951250 ≤ (5559978376787958591 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5559978376787958591 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G029082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (2507117258216761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2507117258216760 rfl
  have hInt22 : (0 : Int) * 2507117258216761 ≤ (305465275500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305465275500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G029082P03LogValue.lo = N3.frac (632955488127) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G029082P03LogValue.hi = N3.frac (316477744065) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (632955488127 : Int) * (1099511627776 : Int) = (632955488127 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P03LogValue.lo) = N3.frac (632955488127) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (316477744065 : Int) * (549755813888 : Int) = (316477744065 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P03LogValue.hi) = N3.frac (316477744065) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G029082P03AtanValue.lo = N3.frac (412929555315) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G029082P03AtanValue.hi = N3.frac (825859110631) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((632955488127 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-466556139649 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P03LogValue.lo) - (1 : Rat)) = N3.frac (-466556139649) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (3133896572770951250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3445755722009016247695441920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5559978376787958591 : Int) * (-466556139649 : Int) * (3445755722009016247695441920000 : Int) = (-2594042048006103148444225274559 : Int) * 3133896572770951250 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G029082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P03LogValue.lo) - (1 : Rat))) = N3.frac (-2594042048006103148444225274559) (3445755722009016247695441920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (21535973262556351548096512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (305465275500000 : Int) * (412929555315 : Int) * (21535973262556351548096512 : Int) = (3941738761762155133828125 : Int) * 2507117258216761 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G029082Y * q11EdgeS001G029082P03AtanValue.lo) = N3.frac (3941738761762155133828125) (21535973262556351548096512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3445755722009016247695441920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (21535973262556351548096512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3445755722009016247695441920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2594042048006103148444225274559 : Int) * 21535973262556351548096512 + (3941738761762155133828125 : Int) * 3445755722009016247695441920000) * (3445755722009016247695441920000 : Int) = (-1963363846124158327031725274559 : Int) * 3445755722009016247695441920000 * 21535973262556351548096512 := rfl
  have hBridge57 : ((q11EdgeS001G029082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082P03AtanValue.lo)) = N3.frac (-1963363846124158327031725274559) (3445755722009016247695441920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((316477744065 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-233278069823 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P03LogValue.hi) - (1 : Rat)) = N3.frac (-233278069823) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (3133896572770951250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1722877861004508123847720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5559978376787958591 : Int) * (-233278069823 : Int) * (1722877861004508123847720960000 : Int) = (-1297021023994711606656930699393 : Int) * 3133896572770951250 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G029082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P03LogValue.hi) - (1 : Rat))) = N3.frac (-1297021023994711606656930699393) (1722877861004508123847720960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (43071946525112703096193024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (305465275500000 : Int) * (825859110631 : Int) * (43071946525112703096193024 : Int) = (7883477523533856057515625 : Int) * 2507117258216761 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G029082Y * q11EdgeS001G029082P03AtanValue.hi) = N3.frac (7883477523533856057515625) (43071946525112703096193024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1722877861004508123847720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (43071946525112703096193024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1722877861004508123847720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1297021023994711606656930699393 : Int) * 43071946525112703096193024 + (7883477523533856057515625 : Int) * 1722877861004508123847720960000) * (1722877861004508123847720960000 : Int) = (-981681923053357364356305699393 : Int) * 1722877861004508123847720960000 * 43071946525112703096193024 := rfl
  have hBridge77 : ((q11EdgeS001G029082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082P03AtanValue.hi)) = N3.frac (-981681923053357364356305699393) (1722877861004508123847720960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3445755722009016247695441920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-626492866160 : Int) * 3445755722009016247695441920000 ≤ (-1963363846124158327031725274559 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127471628128704204606816649216 rfl
  have hInt80 : (-1963363846124158327031725274559 : Int) * 1099511627776 < ((-626492866160 : Int)+1) * 3445755722009016247695441920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3318284093880312043088625270783 rfl
  have hBridge81 : (rdn ((q11EdgeS001G029082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082P03AtanValue.lo))) = N3.frac (-626492866160) 1099511627776 := root129_rdn_cert (-626492866160 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1722877861004508123847720960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-626492866154 : Int)-1) * 1722877861004508123847720960000 < (-981681923053357364356305699393 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1039066100101609005604543660031 rfl
  have hInt84 : (-981681923053357364356305699393 : Int) * 1099511627776 ≤ (-626492866154 : Int) * 1722877861004508123847720960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 683811760902899118243177299968 rfl
  have hBridge85 : (rup ((q11EdgeS001G029082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082P03AtanValue.hi))) = N3.frac (-626492866154) 1099511627776 := root129_rup_cert (-626492866154 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G029082P03.g.lo = N3.frac (-39155804135) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-626492866160 : Int) * 68719476736 = (-39155804135 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G029082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082P03AtanValue.lo))) = q11EdgeS001G029082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G029082P03.g.hi = N3.frac (-313246433077) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-626492866154 : Int) * 549755813888 = (-313246433077 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G029082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082P03AtanValue.hi))) = q11EdgeS001G029082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G029082P03.l.lo = N3.frac (632955488127) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (632955488127 : Int) * 1099511627776 = (632955488127 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P03LogValue.lo) = q11EdgeS001G029082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G029082P03.l.hi = N3.frac (316477744065) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (316477744065 : Int) * 549755813888 = (316477744065 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P03LogValue.hi) = q11EdgeS001G029082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G029082P03.a.lo = N3.frac (412929555315) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (412929555315 : Int) * 274877906944 = (412929555315 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G029082P03AtanValue.lo = q11EdgeS001G029082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G029082P03.a.hi = N3.frac (825859110631) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (825859110631 : Int) * 549755813888 = (825859110631 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G029082P03AtanValue.hi = q11EdgeS001G029082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G029082P03_exact : edge (q11EdgeS001G029082X - pinnedEdge 3) q11EdgeS001G029082Y = q11EdgeS001G029082P03 := by
  rw [q11EdgeS001G029082P03U_exact]
  exact q11EdgeS001G029082P03AtU_exact

end Li2Lean.P0.Q11Data
end
