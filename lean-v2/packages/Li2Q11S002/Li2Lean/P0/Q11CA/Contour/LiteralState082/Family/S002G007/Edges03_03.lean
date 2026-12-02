/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G007.Coordinates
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
def q11EdgeS002G007082P03U : Rat := ((555593127550829398431 : Rat) / 313911729165596751250)
def q11EdgeS002G007082P03LogArgument : Rat := ((310997238668370286148443456149857345261761 : Rat) / 98540573707734966030763106524554376562500)
def q11EdgeS002G007082P03AtanArgument : Rat := ((555593127550829398431 : Rat) / 48099015443750000000)
theorem q11EdgeS002G007082P03U_exact : q11EdgeS002G007082X - pinnedEdge 3 = q11EdgeS002G007082P03U := by
  have hBridge1 : q11EdgeS002G007082X = N3.frac (3007151833117309471849) (1255646916662387005000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313911729165596751250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007151833117309471849 : Int) * 32 - (20 : Int) * 1255646916662387005000) * (313911729165596751250 : Int) = (555593127550829398431 : Int) * 1255646916662387005000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G007082X - pinnedEdge 3) = N3.frac (555593127550829398431) (313911729165596751250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G007082P03U = N3.frac (555593127550829398431) (313911729165596751250) := rfl
  have hInt9 : (313911729165596751250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313911729165596751250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (555593127550829398431 : Int) * 313911729165596751250 = (555593127550829398431 : Int) * 313911729165596751250 := rfl
  have hBridge12 : (q11EdgeS002G007082X - pinnedEdge 3) = q11EdgeS002G007082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G007082P03LogArgument_exact : q11EdgeS002G007082P03U ^ 2 + q11EdgeS002G007082Y ^ 2 = q11EdgeS002G007082P03LogArgument := by
  have hBridge1 : q11EdgeS002G007082P03U = N3.frac (555593127550829398431) (313911729165596751250) := rfl
  have hInt2 : (313911729165596751250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313911729165596751250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98540573707734966030763106524554376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (555593127550829398431 : Int) * (555593127550829398431 : Int) * (98540573707734966030763106524554376562500 : Int) = (308683723381712185139029393649857345261761 : Int) * 313911729165596751250 * 313911729165596751250 := rfl
  have hBridge6 : (q11EdgeS002G007082P03U * q11EdgeS002G007082P03U) = N3.frac (308683723381712185139029393649857345261761) (98540573707734966030763106524554376562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P03U ^ 2) = (q11EdgeS002G007082P03U * q11EdgeS002G007082P03U) := pow_two q11EdgeS002G007082P03U
  have hBridge8 : (q11EdgeS002G007082P03U ^ 2) = N3.frac (308683723381712185139029393649857345261761) (98540573707734966030763106524554376562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082Y = N3.frac (38479212355000000) (251129383332477401) := rfl
  have hInt10 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63065967172950378259688388175714801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38479212355000000 : Int) * (38479212355000000 : Int) * (63065967172950378259688388175714801 : Int) = (1480649783461184646025000000000000 : Int) * 251129383332477401 * 251129383332477401 := rfl
  have hBridge14 : (q11EdgeS002G007082Y * q11EdgeS002G007082Y) = N3.frac (1480649783461184646025000000000000) (63065967172950378259688388175714801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G007082Y ^ 2) = (q11EdgeS002G007082Y * q11EdgeS002G007082Y) := pow_two q11EdgeS002G007082Y
  have hBridge16 : (q11EdgeS002G007082Y ^ 2) = N3.frac (1480649783461184646025000000000000) (63065967172950378259688388175714801) := hBridge15.trans hBridge14
  have hInt17 : (98540573707734966030763106524554376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63065967172950378259688388175714801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98540573707734966030763106524554376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((308683723381712185139029393649857345261761 : Int) * 63065967172950378259688388175714801 + (1480649783461184646025000000000000 : Int) * 98540573707734966030763106524554376562500) * (98540573707734966030763106524554376562500 : Int) = (310997238668370286148443456149857345261761 : Int) * 98540573707734966030763106524554376562500 * 63065967172950378259688388175714801 := rfl
  have hBridge21 : ((q11EdgeS002G007082P03U ^ 2) + (q11EdgeS002G007082Y ^ 2)) = N3.frac (310997238668370286148443456149857345261761) (98540573707734966030763106524554376562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G007082P03LogArgument = N3.frac (310997238668370286148443456149857345261761) (98540573707734966030763106524554376562500) := rfl
  have hInt23 : (98540573707734966030763106524554376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98540573707734966030763106524554376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (310997238668370286148443456149857345261761 : Int) * 98540573707734966030763106524554376562500 = (310997238668370286148443456149857345261761 : Int) * 98540573707734966030763106524554376562500 := rfl
  have hBridge26 : ((q11EdgeS002G007082P03U ^ 2) + (q11EdgeS002G007082Y ^ 2)) = q11EdgeS002G007082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G007082P03AtanArgument_exact : q11EdgeS002G007082P03U / q11EdgeS002G007082Y = q11EdgeS002G007082P03AtanArgument := by
  have hBridge1 : q11EdgeS002G007082P03U = N3.frac (555593127550829398431) (313911729165596751250) := rfl
  have hBridge2 : q11EdgeS002G007082Y = N3.frac (38479212355000000) (251129383332477401) := rfl
  have hInt3 : (313911729165596751250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48099015443750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (38479212355000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (555593127550829398431 : Int) * 251129383332477401 * (48099015443750000000 : Int) = (555593127550829398431 : Int) * 313911729165596751250 * (38479212355000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G007082P03U / q11EdgeS002G007082Y) = N3.frac (555593127550829398431) (48099015443750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G007082P03AtanArgument = N3.frac (555593127550829398431) (48099015443750000000) := rfl
  have hInt10 : (48099015443750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (48099015443750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (555593127550829398431 : Int) * 48099015443750000000 = (555593127550829398431 : Int) * 48099015443750000000 := rfl
  have hBridge13 : (q11EdgeS002G007082P03U / q11EdgeS002G007082Y) = q11EdgeS002G007082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G007082P03LogK : Int := 2
def q11EdgeS002G007082P03LogDown : Rat := ((433761783669 : Rat) / 549755813888)
def q11EdgeS002G007082P03LogUp : Rat := ((867523567339 : Rat) / 1099511627776)
def q11EdgeS002G007082P03LogY : Rat := ((-115994030219 : Rat) / 983517597557)
theorem q11EdgeS002G007082P03LogK_exact : logRed q11EdgeS002G007082P03LogArgument = q11EdgeS002G007082P03LogK := by
  have hBridge1 : q11EdgeS002G007082P03LogArgument = N3.frac (310997238668370286148443456149857345261761) (98540573707734966030763106524554376562500) := rfl
  have hInt2 : (98540573707734966030763106524554376562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (13162940271358493643879861221259181169841 : Int) * 310997238668370286148443456149857345261761 + (-41542665352148737099180384089356163002780 : Int) * 98540573707734966030763106524554376562500 = 1 := rfl
  have hBridge4 : q11EdgeS002G007082P03LogArgument.num = (310997238668370286148443456149857345261761 : Int) ∧ q11EdgeS002G007082P03LogArgument.den = (98540573707734966030763106524554376562500 : Nat) := N3.canonical hInt2 (13162940271358493643879861221259181169841) (-41542665352148737099180384089356163002780) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 310997238668370286148443456149857345261761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (310997238668370286148443456149857345261761 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 310997238668370286148443456149857345261761 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98540573707734966030763106524554376562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98540573707734966030763106524554376562500 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98540573707734966030763106524554376562500 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (98540573707734966030763106524554376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (197081147415469932061526213049108753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (310997238668370286148443456149857345261761 : Int) * 1 * (197081147415469932061526213049108753125000 : Int) = (310997238668370286148443456149857345261761 : Int) * 98540573707734966030763106524554376562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G007082P03LogArgument / pow2z (1 : Int)) = N3.frac (310997238668370286148443456149857345261761) (197081147415469932061526213049108753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (197081147415469932061526213049108753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197081147415469932061526213049108753124999 rfl
  have hInt41 : (4 : Int) * 197081147415469932061526213049108753125000 < (310997238668370286148443456149857345261761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144667126343231130199225516253137023285282 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G007082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G007082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G007082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 310997238668370286148443456149857345261761 : Int) - (Nat.log2 98540573707734966030763106524554376562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G007082P03LogArgument (1) he hBridge42
theorem q11EdgeS002G007082P03LogDown_exact : rdn (q11EdgeS002G007082P03LogArgument / pow2z q11EdgeS002G007082P03LogK) = q11EdgeS002G007082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G007082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G007082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G007082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P03LogArgument = N3.frac (310997238668370286148443456149857345261761) (98540573707734966030763106524554376562500) := rfl
  have hInt10 : (98540573707734966030763106524554376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (394162294830939864123052426098217506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (310997238668370286148443456149857345261761 : Int) * 1 * (394162294830939864123052426098217506250000 : Int) = (310997238668370286148443456149857345261761 : Int) * 98540573707734966030763106524554376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P03LogArgument / pow2z q11EdgeS002G007082P03LogK) = N3.frac (310997238668370286148443456149857345261761) (394162294830939864123052426098217506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (394162294830939864123052426098217506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (867523567338 : Int) * 394162294830939864123052426098217506250000 ≤ (310997238668370286148443456149857345261761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 231515428802528349703664093906567055773536 rfl
  have hInt18 : (310997238668370286148443456149857345261761 : Int) * 1099511627776 < ((867523567338 : Int)+1) * 394162294830939864123052426098217506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 162646866028411514419388332191650450476463 rfl
  have hBridge19 : (rdn (q11EdgeS002G007082P03LogArgument / pow2z q11EdgeS002G007082P03LogK)) = N3.frac (867523567338) 1099511627776 := root129_rdn_cert (867523567338 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G007082P03LogDown = N3.frac (433761783669) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (867523567338 : Int) * 549755813888 = (433761783669 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G007082P03LogArgument / pow2z q11EdgeS002G007082P03LogK)) = q11EdgeS002G007082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G007082P03LogUp_exact : rup (q11EdgeS002G007082P03LogArgument / pow2z q11EdgeS002G007082P03LogK) = q11EdgeS002G007082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G007082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G007082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G007082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P03LogArgument = N3.frac (310997238668370286148443456149857345261761) (98540573707734966030763106524554376562500) := rfl
  have hInt10 : (98540573707734966030763106524554376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (394162294830939864123052426098217506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (310997238668370286148443456149857345261761 : Int) * 1 * (394162294830939864123052426098217506250000 : Int) = (310997238668370286148443456149857345261761 : Int) * 98540573707734966030763106524554376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P03LogArgument / pow2z q11EdgeS002G007082P03LogK) = N3.frac (310997238668370286148443456149857345261761) (394162294830939864123052426098217506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (394162294830939864123052426098217506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((867523567339 : Int)-1) * 394162294830939864123052426098217506250000 < (310997238668370286148443456149857345261761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 231515428802528349703664093906567055773535 rfl
  have hInt18 : (310997238668370286148443456149857345261761 : Int) * 1099511627776 ≤ (867523567339 : Int) * 394162294830939864123052426098217506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 162646866028411514419388332191650450476464 rfl
  have hBridge19 : (rup (q11EdgeS002G007082P03LogArgument / pow2z q11EdgeS002G007082P03LogK)) = N3.frac (867523567339) 1099511627776 := root129_rup_cert (867523567339 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G007082P03LogUp = N3.frac (867523567339) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (867523567339 : Int) * 1099511627776 = (867523567339 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G007082P03LogArgument / pow2z q11EdgeS002G007082P03LogK)) = q11EdgeS002G007082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G007082P03LogY_exact : logCoordinate q11EdgeS002G007082P03LogDown = q11EdgeS002G007082P03LogY := by
  have hBridge1 : q11EdgeS002G007082P03LogDown = N3.frac (433761783669) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((433761783669 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-115994030219 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G007082P03LogDown - (1 : Rat)) = N3.frac (-115994030219) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((433761783669 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (983517597557 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G007082P03LogDown + (1 : Rat)) = N3.frac (983517597557) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (983517597557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (983517597557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-115994030219 : Int) * 549755813888 * (983517597557 : Int) = (-115994030219 : Int) * 549755813888 * (983517597557 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G007082P03LogDown - (1 : Rat)) / (q11EdgeS002G007082P03LogDown + (1 : Rat))) = N3.frac (-115994030219) (983517597557) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G007082P03LogDown = ((q11EdgeS002G007082P03LogDown - (1 : Rat)) / (q11EdgeS002G007082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G007082P03LogDown = N3.frac (-115994030219) (983517597557) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G007082P03LogY = N3.frac (-115994030219) (983517597557) := rfl
  have hInt23 : (983517597557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (983517597557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-115994030219 : Int) * 983517597557 = (-115994030219 : Int) * 983517597557 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G007082P03LogDown = q11EdgeS002G007082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G007082P03LogH0 : Rat := ((2948155691551783946897352943636360662573978855507343666798662254202904875533862711841677395799711018057420034669190912540812 : Rat) / 2934435636482309745453618315718636410734049597213182804162050917627481071761805578903710319491438237659856526188424601802785)
def q11EdgeS002G007082P03LogH1 : Rat := ((1019728548316811627408627233823718447509513131712541191071800463323740528758641268174446777397794307 : Rat) / 3033613989061651702220245246609816903904070476414247779205478004989607589803359186050006138789183465)
def q11EdgeS002G007082P03LogH2 : Rat := ((633528738416967229652815357511613842141810685217520713314055889302393294432 : Rat) / 3136144381637394365119573104749865792583353687965680579512349314596898892785)
def q11EdgeS002G007082P03LogH3 : Rat := ((93646114255083270412729740279206576330640943210175 : Rat) / 648428021359306252743375049117159075449095244918693)
def q11EdgeS002G007082P03LogH4 : Rat := ((10761467047165239702742388 : Rat) / 95763379605725008224456651)
def q11EdgeS002G007082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G007082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G007082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G007082P03LogP1 : Rat := ((13454615046446285187961 : Rat) / 967306864704293012368249)
def q11EdgeS002G007082P03LogP2 : Rat := ((181026666048058772925693187791405385099337521 : Rat) / 935682570504049426758116953993014538887583326001)
def q11EdgeS002G007082P03LogP3 : Rat := ((2435644104818218444981540090972264406042675437428346400216064784681 : Rat) / 905092173632725646499155297186108453848009722356617771865035877228542249)
def q11EdgeS002G007082P03LogP4 : Rat := ((32770653820475394871888252704703381202906848318206606455027030370569577113769113078425441 : Rat) / 875501872745065426326189104360697519164233903727055636134337086577087327504576965670997442652001)
def q11EdgeS002G007082P03LogP5 : Rat := ((440916531974850688115974651622128652073010475427473920027672357260778081967040461799905048979146647270609315801 : Rat) / 846878971567766160304074549990948459086305800061524618805786700613991651302108392180002978208207283595918189376168716249)
def q11EdgeS002G007082P03LogP6 : Rat := ((5932362205335740679276154446540448405095119012239430938498193404582127367582214162827560430467456285763206306610446987979246892271761 : Rat) / 819191842771211990005842364927045403795891580748794245064294942081562876498806561580538257440522983560248854572321413727967576642766305577978001)
theorem q11EdgeS002G007082P03LogH6_exact : hsum (q11EdgeS002G007082P03LogY ^ 2) 6 0 = q11EdgeS002G007082P03LogH6 := by
  have hBridge1 : q11EdgeS002G007082P03LogY = N3.frac (-115994030219) (983517597557) := rfl
  have hInt2 : (983517597557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983517597557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (967306864704293012368249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115994030219 : Int) * (-115994030219 : Int) * (967306864704293012368249 : Int) = (13454615046446285187961 : Int) * 983517597557 * 983517597557 := rfl
  have hBridge6 : (q11EdgeS002G007082P03LogY * q11EdgeS002G007082P03LogY) = N3.frac (13454615046446285187961) (967306864704293012368249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P03LogY ^ 2) = (q11EdgeS002G007082P03LogY * q11EdgeS002G007082P03LogY) := pow_two q11EdgeS002G007082P03LogY
  have hBridge8 : (q11EdgeS002G007082P03LogY ^ 2) = N3.frac (13454615046446285187961) (967306864704293012368249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G007082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G007082P03LogH5_exact : hsum (q11EdgeS002G007082P03LogY ^ 2) 5 1 = q11EdgeS002G007082P03LogH5 := by
  have hBridge1 : q11EdgeS002G007082P03LogY = N3.frac (-115994030219) (983517597557) := rfl
  have hInt2 : (983517597557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983517597557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (967306864704293012368249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115994030219 : Int) * (-115994030219 : Int) * (967306864704293012368249 : Int) = (13454615046446285187961 : Int) * 983517597557 * 983517597557 := rfl
  have hBridge6 : (q11EdgeS002G007082P03LogY * q11EdgeS002G007082P03LogY) = N3.frac (13454615046446285187961) (967306864704293012368249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P03LogY ^ 2) = (q11EdgeS002G007082P03LogY * q11EdgeS002G007082P03LogY) := pow_two q11EdgeS002G007082P03LogY
  have hBridge8 : (q11EdgeS002G007082P03LogY ^ 2) = N3.frac (13454615046446285187961) (967306864704293012368249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (967306864704293012368249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13454615046446285187961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 967306864704293012368249 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G007082P03LogY ^ 2) * q11EdgeS002G007082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G007082P03LogY ^ 2) * q11EdgeS002G007082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G007082P03LogY ^ 2) * q11EdgeS002G007082P03LogH6)) = q11EdgeS002G007082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082P03LogY ^ 2) 5 0 q11EdgeS002G007082P03LogH6 q11EdgeS002G007082P03LogH5 q11EdgeS002G007082P03LogH6_exact hBridge32
theorem q11EdgeS002G007082P03LogH4_exact : hsum (q11EdgeS002G007082P03LogY ^ 2) 4 2 = q11EdgeS002G007082P03LogH4 := by
  have hBridge1 : q11EdgeS002G007082P03LogY = N3.frac (-115994030219) (983517597557) := rfl
  have hInt2 : (983517597557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983517597557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (967306864704293012368249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115994030219 : Int) * (-115994030219 : Int) * (967306864704293012368249 : Int) = (13454615046446285187961 : Int) * 983517597557 * 983517597557 := rfl
  have hBridge6 : (q11EdgeS002G007082P03LogY * q11EdgeS002G007082P03LogY) = N3.frac (13454615046446285187961) (967306864704293012368249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P03LogY ^ 2) = (q11EdgeS002G007082P03LogY * q11EdgeS002G007082P03LogY) := pow_two q11EdgeS002G007082P03LogY
  have hBridge8 : (q11EdgeS002G007082P03LogY ^ 2) = N3.frac (13454615046446285187961) (967306864704293012368249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P03LogH4 = N3.frac (10761467047165239702742388) (95763379605725008224456651) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (967306864704293012368249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10640375511747223136050739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13454615046446285187961 : Int) * (1 : Int) * (10640375511747223136050739 : Int) = (13454615046446285187961 : Int) * 967306864704293012368249 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G007082P03LogY ^ 2) * q11EdgeS002G007082P03LogH5) = N3.frac (13454615046446285187961) (10640375511747223136050739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10640375511747223136050739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (95763379605725008224456651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10640375511747223136050739 + (13454615046446285187961 : Int) * 9) * (95763379605725008224456651 : Int) = (10761467047165239702742388 : Int) * 9 * 10640375511747223136050739 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G007082P03LogY ^ 2) * q11EdgeS002G007082P03LogH5)) = N3.frac (10761467047165239702742388) (95763379605725008224456651) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (95763379605725008224456651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (95763379605725008224456651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10761467047165239702742388 : Int) * 95763379605725008224456651 = (10761467047165239702742388 : Int) * 95763379605725008224456651 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G007082P03LogY ^ 2) * q11EdgeS002G007082P03LogH5)) = q11EdgeS002G007082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082P03LogY ^ 2) 4 1 q11EdgeS002G007082P03LogH5 q11EdgeS002G007082P03LogH4 q11EdgeS002G007082P03LogH5_exact hBridge32
theorem q11EdgeS002G007082P03LogH3_exact : hsum (q11EdgeS002G007082P03LogY ^ 2) 3 3 = q11EdgeS002G007082P03LogH3 := by
  have hBridge1 : q11EdgeS002G007082P03LogY = N3.frac (-115994030219) (983517597557) := rfl
  have hInt2 : (983517597557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983517597557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (967306864704293012368249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115994030219 : Int) * (-115994030219 : Int) * (967306864704293012368249 : Int) = (13454615046446285187961 : Int) * 983517597557 * 983517597557 := rfl
  have hBridge6 : (q11EdgeS002G007082P03LogY * q11EdgeS002G007082P03LogY) = N3.frac (13454615046446285187961) (967306864704293012368249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P03LogY ^ 2) = (q11EdgeS002G007082P03LogY * q11EdgeS002G007082P03LogY) := pow_two q11EdgeS002G007082P03LogY
  have hBridge8 : (q11EdgeS002G007082P03LogY ^ 2) = N3.frac (13454615046446285187961) (967306864704293012368249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P03LogH3 = N3.frac (93646114255083270412729740279206576330640943210175) (648428021359306252743375049117159075449095244918693) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082P03LogH4 = N3.frac (10761467047165239702742388) (95763379605725008224456651) := rfl
  have hInt19 : (967306864704293012368249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (95763379605725008224456651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (92632574479900893249053578445308439349870749274099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13454615046446285187961 : Int) * (10761467047165239702742388 : Int) * (92632574479900893249053578445308439349870749274099 : Int) = (144791396454625309096594547699733854395741990868 : Int) * 967306864704293012368249 * 95763379605725008224456651 := rfl
  have hBridge23 : ((q11EdgeS002G007082P03LogY ^ 2) * q11EdgeS002G007082P03LogH4) = N3.frac (144791396454625309096594547699733854395741990868) (92632574479900893249053578445308439349870749274099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (92632574479900893249053578445308439349870749274099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (648428021359306252743375049117159075449095244918693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 92632574479900893249053578445308439349870749274099 + (144791396454625309096594547699733854395741990868 : Int) * 7) * (648428021359306252743375049117159075449095244918693 : Int) = (93646114255083270412729740279206576330640943210175 : Int) * 7 * 92632574479900893249053578445308439349870749274099 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G007082P03LogY ^ 2) * q11EdgeS002G007082P03LogH4)) = N3.frac (93646114255083270412729740279206576330640943210175) (648428021359306252743375049117159075449095244918693) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (648428021359306252743375049117159075449095244918693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (648428021359306252743375049117159075449095244918693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (93646114255083270412729740279206576330640943210175 : Int) * 648428021359306252743375049117159075449095244918693 = (93646114255083270412729740279206576330640943210175 : Int) * 648428021359306252743375049117159075449095244918693 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G007082P03LogY ^ 2) * q11EdgeS002G007082P03LogH4)) = q11EdgeS002G007082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082P03LogY ^ 2) 3 2 q11EdgeS002G007082P03LogH4 q11EdgeS002G007082P03LogH3 q11EdgeS002G007082P03LogH4_exact hBridge32
theorem q11EdgeS002G007082P03LogH2_exact : hsum (q11EdgeS002G007082P03LogY ^ 2) 2 4 = q11EdgeS002G007082P03LogH2 := by
  have hBridge1 : q11EdgeS002G007082P03LogY = N3.frac (-115994030219) (983517597557) := rfl
  have hInt2 : (983517597557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983517597557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (967306864704293012368249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115994030219 : Int) * (-115994030219 : Int) * (967306864704293012368249 : Int) = (13454615046446285187961 : Int) * 983517597557 * 983517597557 := rfl
  have hBridge6 : (q11EdgeS002G007082P03LogY * q11EdgeS002G007082P03LogY) = N3.frac (13454615046446285187961) (967306864704293012368249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P03LogY ^ 2) = (q11EdgeS002G007082P03LogY * q11EdgeS002G007082P03LogY) := pow_two q11EdgeS002G007082P03LogY
  have hBridge8 : (q11EdgeS002G007082P03LogY ^ 2) = N3.frac (13454615046446285187961) (967306864704293012368249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P03LogH2 = N3.frac (633528738416967229652815357511613842141810685217520713314055889302393294432) (3136144381637394365119573104749865792583353687965680579512349314596898892785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082P03LogH3 = N3.frac (93646114255083270412729740279206576330640943210175) (648428021359306252743375049117159075449095244918693) := rfl
  have hInt19 : (967306864704293012368249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (648428021359306252743375049117159075449095244918693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (627228876327478873023914620949973158516670737593136115902469862919379778557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13454615046446285187961 : Int) * (93646114255083270412729740279206576330640943210175 : Int) * (627228876327478873023914620949973158516670737593136115902469862919379778557 : Int) = (1259972417897671325780147312328136725027989524876919482317205276602703175 : Int) * 967306864704293012368249 * 648428021359306252743375049117159075449095244918693 := rfl
  have hBridge23 : ((q11EdgeS002G007082P03LogY ^ 2) * q11EdgeS002G007082P03LogH3) = N3.frac (1259972417897671325780147312328136725027989524876919482317205276602703175) (627228876327478873023914620949973158516670737593136115902469862919379778557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (627228876327478873023914620949973158516670737593136115902469862919379778557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3136144381637394365119573104749865792583353687965680579512349314596898892785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 627228876327478873023914620949973158516670737593136115902469862919379778557 + (1259972417897671325780147312328136725027989524876919482317205276602703175 : Int) * 5) * (3136144381637394365119573104749865792583353687965680579512349314596898892785 : Int) = (633528738416967229652815357511613842141810685217520713314055889302393294432 : Int) * 5 * 627228876327478873023914620949973158516670737593136115902469862919379778557 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G007082P03LogY ^ 2) * q11EdgeS002G007082P03LogH3)) = N3.frac (633528738416967229652815357511613842141810685217520713314055889302393294432) (3136144381637394365119573104749865792583353687965680579512349314596898892785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3136144381637394365119573104749865792583353687965680579512349314596898892785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3136144381637394365119573104749865792583353687965680579512349314596898892785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (633528738416967229652815357511613842141810685217520713314055889302393294432 : Int) * 3136144381637394365119573104749865792583353687965680579512349314596898892785 = (633528738416967229652815357511613842141810685217520713314055889302393294432 : Int) * 3136144381637394365119573104749865792583353687965680579512349314596898892785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G007082P03LogY ^ 2) * q11EdgeS002G007082P03LogH3)) = q11EdgeS002G007082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082P03LogY ^ 2) 2 3 q11EdgeS002G007082P03LogH3 q11EdgeS002G007082P03LogH2 q11EdgeS002G007082P03LogH3_exact hBridge32
theorem q11EdgeS002G007082P03LogH1_exact : hsum (q11EdgeS002G007082P03LogY ^ 2) 1 5 = q11EdgeS002G007082P03LogH1 := by
  have hBridge1 : q11EdgeS002G007082P03LogY = N3.frac (-115994030219) (983517597557) := rfl
  have hInt2 : (983517597557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983517597557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (967306864704293012368249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115994030219 : Int) * (-115994030219 : Int) * (967306864704293012368249 : Int) = (13454615046446285187961 : Int) * 983517597557 * 983517597557 := rfl
  have hBridge6 : (q11EdgeS002G007082P03LogY * q11EdgeS002G007082P03LogY) = N3.frac (13454615046446285187961) (967306864704293012368249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P03LogY ^ 2) = (q11EdgeS002G007082P03LogY * q11EdgeS002G007082P03LogY) := pow_two q11EdgeS002G007082P03LogY
  have hBridge8 : (q11EdgeS002G007082P03LogY ^ 2) = N3.frac (13454615046446285187961) (967306864704293012368249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P03LogH1 = N3.frac (1019728548316811627408627233823718447509513131712541191071800463323740528758641268174446777397794307) (3033613989061651702220245246609816903904070476414247779205478004989607589803359186050006138789183465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082P03LogH2 = N3.frac (633528738416967229652815357511613842141810685217520713314055889302393294432) (3136144381637394365119573104749865792583353687965680579512349314596898892785) := rfl
  have hInt19 : (967306864704293012368249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3136144381637394365119573104749865792583353687965680579512349314596898892785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3033613989061651702220245246609816903904070476414247779205478004989607589803359186050006138789183465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13454615046446285187961 : Int) * (633528738416967229652815357511613842141810685217520713314055889302393294432 : Int) * (3033613989061651702220245246609816903904070476414247779205478004989607589803359186050006138789183465 : Int) = (8523885296261060001878818287112812874822972907791931336641128327204665490854872824444731134733152 : Int) * 967306864704293012368249 * 3136144381637394365119573104749865792583353687965680579512349314596898892785 := rfl
  have hBridge23 : ((q11EdgeS002G007082P03LogY ^ 2) * q11EdgeS002G007082P03LogH2) = N3.frac (8523885296261060001878818287112812874822972907791931336641128327204665490854872824444731134733152) (3033613989061651702220245246609816903904070476414247779205478004989607589803359186050006138789183465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3033613989061651702220245246609816903904070476414247779205478004989607589803359186050006138789183465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3033613989061651702220245246609816903904070476414247779205478004989607589803359186050006138789183465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3033613989061651702220245246609816903904070476414247779205478004989607589803359186050006138789183465 + (8523885296261060001878818287112812874822972907791931336641128327204665490854872824444731134733152 : Int) * 3) * (3033613989061651702220245246609816903904070476414247779205478004989607589803359186050006138789183465 : Int) = (1019728548316811627408627233823718447509513131712541191071800463323740528758641268174446777397794307 : Int) * 3 * 3033613989061651702220245246609816903904070476414247779205478004989607589803359186050006138789183465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G007082P03LogY ^ 2) * q11EdgeS002G007082P03LogH2)) = N3.frac (1019728548316811627408627233823718447509513131712541191071800463323740528758641268174446777397794307) (3033613989061651702220245246609816903904070476414247779205478004989607589803359186050006138789183465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3033613989061651702220245246609816903904070476414247779205478004989607589803359186050006138789183465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3033613989061651702220245246609816903904070476414247779205478004989607589803359186050006138789183465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1019728548316811627408627233823718447509513131712541191071800463323740528758641268174446777397794307 : Int) * 3033613989061651702220245246609816903904070476414247779205478004989607589803359186050006138789183465 = (1019728548316811627408627233823718447509513131712541191071800463323740528758641268174446777397794307 : Int) * 3033613989061651702220245246609816903904070476414247779205478004989607589803359186050006138789183465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G007082P03LogY ^ 2) * q11EdgeS002G007082P03LogH2)) = q11EdgeS002G007082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082P03LogY ^ 2) 1 4 q11EdgeS002G007082P03LogH2 q11EdgeS002G007082P03LogH1 q11EdgeS002G007082P03LogH2_exact hBridge32
theorem q11EdgeS002G007082P03LogH0_exact : hsum (q11EdgeS002G007082P03LogY ^ 2) 0 6 = q11EdgeS002G007082P03LogH0 := by
  have hBridge1 : q11EdgeS002G007082P03LogY = N3.frac (-115994030219) (983517597557) := rfl
  have hInt2 : (983517597557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983517597557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (967306864704293012368249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115994030219 : Int) * (-115994030219 : Int) * (967306864704293012368249 : Int) = (13454615046446285187961 : Int) * 983517597557 * 983517597557 := rfl
  have hBridge6 : (q11EdgeS002G007082P03LogY * q11EdgeS002G007082P03LogY) = N3.frac (13454615046446285187961) (967306864704293012368249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P03LogY ^ 2) = (q11EdgeS002G007082P03LogY * q11EdgeS002G007082P03LogY) := pow_two q11EdgeS002G007082P03LogY
  have hBridge8 : (q11EdgeS002G007082P03LogY ^ 2) = N3.frac (13454615046446285187961) (967306864704293012368249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P03LogH0 = N3.frac (2948155691551783946897352943636360662573978855507343666798662254202904875533862711841677395799711018057420034669190912540812) (2934435636482309745453618315718636410734049597213182804162050917627481071761805578903710319491438237659856526188424601802785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082P03LogH1 = N3.frac (1019728548316811627408627233823718447509513131712541191071800463323740528758641268174446777397794307) (3033613989061651702220245246609816903904070476414247779205478004989607589803359186050006138789183465) := rfl
  have hInt19 : (967306864704293012368249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3033613989061651702220245246609816903904070476414247779205478004989607589803359186050006138789183465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2934435636482309745453618315718636410734049597213182804162050917627481071761805578903710319491438237659856526188424601802785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13454615046446285187961 : Int) * (1019728548316811627408627233823718447509513131712541191071800463323740528758641268174446777397794307 : Int) * (2934435636482309745453618315718636410734049597213182804162050917627481071761805578903710319491438237659856526188424601802785 : Int) = (13720055069474201443734627917724251839929258294160862636611336575423803772057132937967076308272780397563508480766310738027 : Int) * 967306864704293012368249 * 3033613989061651702220245246609816903904070476414247779205478004989607589803359186050006138789183465 := rfl
  have hBridge23 : ((q11EdgeS002G007082P03LogY ^ 2) * q11EdgeS002G007082P03LogH1) = N3.frac (13720055069474201443734627917724251839929258294160862636611336575423803772057132937967076308272780397563508480766310738027) (2934435636482309745453618315718636410734049597213182804162050917627481071761805578903710319491438237659856526188424601802785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2934435636482309745453618315718636410734049597213182804162050917627481071761805578903710319491438237659856526188424601802785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2934435636482309745453618315718636410734049597213182804162050917627481071761805578903710319491438237659856526188424601802785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2934435636482309745453618315718636410734049597213182804162050917627481071761805578903710319491438237659856526188424601802785 + (13720055069474201443734627917724251839929258294160862636611336575423803772057132937967076308272780397563508480766310738027 : Int) * 1) * (2934435636482309745453618315718636410734049597213182804162050917627481071761805578903710319491438237659856526188424601802785 : Int) = (2948155691551783946897352943636360662573978855507343666798662254202904875533862711841677395799711018057420034669190912540812 : Int) * 1 * 2934435636482309745453618315718636410734049597213182804162050917627481071761805578903710319491438237659856526188424601802785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G007082P03LogY ^ 2) * q11EdgeS002G007082P03LogH1)) = N3.frac (2948155691551783946897352943636360662573978855507343666798662254202904875533862711841677395799711018057420034669190912540812) (2934435636482309745453618315718636410734049597213182804162050917627481071761805578903710319491438237659856526188424601802785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2934435636482309745453618315718636410734049597213182804162050917627481071761805578903710319491438237659856526188424601802785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2934435636482309745453618315718636410734049597213182804162050917627481071761805578903710319491438237659856526188424601802785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2948155691551783946897352943636360662573978855507343666798662254202904875533862711841677395799711018057420034669190912540812 : Int) * 2934435636482309745453618315718636410734049597213182804162050917627481071761805578903710319491438237659856526188424601802785 = (2948155691551783946897352943636360662573978855507343666798662254202904875533862711841677395799711018057420034669190912540812 : Int) * 2934435636482309745453618315718636410734049597213182804162050917627481071761805578903710319491438237659856526188424601802785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G007082P03LogY ^ 2) * q11EdgeS002G007082P03LogH1)) = q11EdgeS002G007082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082P03LogY ^ 2) 0 5 q11EdgeS002G007082P03LogH1 q11EdgeS002G007082P03LogH0 q11EdgeS002G007082P03LogH1_exact hBridge32
theorem q11EdgeS002G007082P03LogP0_exact : (q11EdgeS002G007082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G007082P03LogP0 := by
  have hBridge1 : q11EdgeS002G007082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G007082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G007082P03LogP1_exact : (q11EdgeS002G007082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G007082P03LogP1 := by
  have hBridge1 : q11EdgeS002G007082P03LogP1 = N3.frac (13454615046446285187961) (967306864704293012368249) := rfl
  have hBridge2 : q11EdgeS002G007082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G007082P03LogY = N3.frac (-115994030219) (983517597557) := rfl
  have hInt4 : (983517597557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983517597557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (967306864704293012368249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115994030219 : Int) * (-115994030219 : Int) * (967306864704293012368249 : Int) = (13454615046446285187961 : Int) * 983517597557 * 983517597557 := rfl
  have hBridge8 : (q11EdgeS002G007082P03LogY * q11EdgeS002G007082P03LogY) = N3.frac (13454615046446285187961) (967306864704293012368249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P03LogY ^ 2) = (q11EdgeS002G007082P03LogY * q11EdgeS002G007082P03LogY) := pow_two q11EdgeS002G007082P03LogY
  have hBridge10 : (q11EdgeS002G007082P03LogY ^ 2) = N3.frac (13454615046446285187961) (967306864704293012368249) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (967306864704293012368249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (967306864704293012368249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (13454615046446285187961 : Int) * (967306864704293012368249 : Int) = (13454615046446285187961 : Int) * 1 * 967306864704293012368249 := rfl
  have hBridge15 : (q11EdgeS002G007082P03LogP0 * (q11EdgeS002G007082P03LogY ^ 2)) = N3.frac (13454615046446285187961) (967306864704293012368249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (967306864704293012368249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (967306864704293012368249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13454615046446285187961 : Int) * 967306864704293012368249 = (13454615046446285187961 : Int) * 967306864704293012368249 := rfl
  have hBridge19 : (q11EdgeS002G007082P03LogP0 * (q11EdgeS002G007082P03LogY ^ 2)) = q11EdgeS002G007082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P03LogY ^ 2) 0 q11EdgeS002G007082P03LogP0 q11EdgeS002G007082P03LogP1 q11EdgeS002G007082P03LogP0_exact hBridge19
theorem q11EdgeS002G007082P03LogP2_exact : (q11EdgeS002G007082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G007082P03LogP2 := by
  have hBridge1 : q11EdgeS002G007082P03LogP2 = N3.frac (181026666048058772925693187791405385099337521) (935682570504049426758116953993014538887583326001) := rfl
  have hBridge2 : q11EdgeS002G007082P03LogP1 = N3.frac (13454615046446285187961) (967306864704293012368249) := rfl
  have hBridge3 : q11EdgeS002G007082P03LogY = N3.frac (-115994030219) (983517597557) := rfl
  have hInt4 : (983517597557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983517597557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (967306864704293012368249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115994030219 : Int) * (-115994030219 : Int) * (967306864704293012368249 : Int) = (13454615046446285187961 : Int) * 983517597557 * 983517597557 := rfl
  have hBridge8 : (q11EdgeS002G007082P03LogY * q11EdgeS002G007082P03LogY) = N3.frac (13454615046446285187961) (967306864704293012368249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P03LogY ^ 2) = (q11EdgeS002G007082P03LogY * q11EdgeS002G007082P03LogY) := pow_two q11EdgeS002G007082P03LogY
  have hBridge10 : (q11EdgeS002G007082P03LogY ^ 2) = N3.frac (13454615046446285187961) (967306864704293012368249) := hBridge9.trans hBridge8
  have hInt11 : (967306864704293012368249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (967306864704293012368249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (935682570504049426758116953993014538887583326001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13454615046446285187961 : Int) * (13454615046446285187961 : Int) * (935682570504049426758116953993014538887583326001 : Int) = (181026666048058772925693187791405385099337521 : Int) * 967306864704293012368249 * 967306864704293012368249 := rfl
  have hBridge15 : (q11EdgeS002G007082P03LogP1 * (q11EdgeS002G007082P03LogY ^ 2)) = N3.frac (181026666048058772925693187791405385099337521) (935682570504049426758116953993014538887583326001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (935682570504049426758116953993014538887583326001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (935682570504049426758116953993014538887583326001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (181026666048058772925693187791405385099337521 : Int) * 935682570504049426758116953993014538887583326001 = (181026666048058772925693187791405385099337521 : Int) * 935682570504049426758116953993014538887583326001 := rfl
  have hBridge19 : (q11EdgeS002G007082P03LogP1 * (q11EdgeS002G007082P03LogY ^ 2)) = q11EdgeS002G007082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P03LogY ^ 2) 1 q11EdgeS002G007082P03LogP1 q11EdgeS002G007082P03LogP2 q11EdgeS002G007082P03LogP1_exact hBridge19
theorem q11EdgeS002G007082P03LogP3_exact : (q11EdgeS002G007082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G007082P03LogP3 := by
  have hBridge1 : q11EdgeS002G007082P03LogP3 = N3.frac (2435644104818218444981540090972264406042675437428346400216064784681) (905092173632725646499155297186108453848009722356617771865035877228542249) := rfl
  have hBridge2 : q11EdgeS002G007082P03LogP2 = N3.frac (181026666048058772925693187791405385099337521) (935682570504049426758116953993014538887583326001) := rfl
  have hBridge3 : q11EdgeS002G007082P03LogY = N3.frac (-115994030219) (983517597557) := rfl
  have hInt4 : (983517597557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983517597557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (967306864704293012368249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115994030219 : Int) * (-115994030219 : Int) * (967306864704293012368249 : Int) = (13454615046446285187961 : Int) * 983517597557 * 983517597557 := rfl
  have hBridge8 : (q11EdgeS002G007082P03LogY * q11EdgeS002G007082P03LogY) = N3.frac (13454615046446285187961) (967306864704293012368249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P03LogY ^ 2) = (q11EdgeS002G007082P03LogY * q11EdgeS002G007082P03LogY) := pow_two q11EdgeS002G007082P03LogY
  have hBridge10 : (q11EdgeS002G007082P03LogY ^ 2) = N3.frac (13454615046446285187961) (967306864704293012368249) := hBridge9.trans hBridge8
  have hInt11 : (935682570504049426758116953993014538887583326001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (967306864704293012368249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (905092173632725646499155297186108453848009722356617771865035877228542249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (181026666048058772925693187791405385099337521 : Int) * (13454615046446285187961 : Int) * (905092173632725646499155297186108453848009722356617771865035877228542249 : Int) = (2435644104818218444981540090972264406042675437428346400216064784681 : Int) * 935682570504049426758116953993014538887583326001 * 967306864704293012368249 := rfl
  have hBridge15 : (q11EdgeS002G007082P03LogP2 * (q11EdgeS002G007082P03LogY ^ 2)) = N3.frac (2435644104818218444981540090972264406042675437428346400216064784681) (905092173632725646499155297186108453848009722356617771865035877228542249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (905092173632725646499155297186108453848009722356617771865035877228542249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (905092173632725646499155297186108453848009722356617771865035877228542249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2435644104818218444981540090972264406042675437428346400216064784681 : Int) * 905092173632725646499155297186108453848009722356617771865035877228542249 = (2435644104818218444981540090972264406042675437428346400216064784681 : Int) * 905092173632725646499155297186108453848009722356617771865035877228542249 := rfl
  have hBridge19 : (q11EdgeS002G007082P03LogP2 * (q11EdgeS002G007082P03LogY ^ 2)) = q11EdgeS002G007082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P03LogY ^ 2) 2 q11EdgeS002G007082P03LogP2 q11EdgeS002G007082P03LogP3 q11EdgeS002G007082P03LogP2_exact hBridge19
theorem q11EdgeS002G007082P03LogP4_exact : (q11EdgeS002G007082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G007082P03LogP4 := by
  have hBridge1 : q11EdgeS002G007082P03LogP4 = N3.frac (32770653820475394871888252704703381202906848318206606455027030370569577113769113078425441) (875501872745065426326189104360697519164233903727055636134337086577087327504576965670997442652001) := rfl
  have hBridge2 : q11EdgeS002G007082P03LogP3 = N3.frac (2435644104818218444981540090972264406042675437428346400216064784681) (905092173632725646499155297186108453848009722356617771865035877228542249) := rfl
  have hBridge3 : q11EdgeS002G007082P03LogY = N3.frac (-115994030219) (983517597557) := rfl
  have hInt4 : (983517597557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983517597557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (967306864704293012368249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115994030219 : Int) * (-115994030219 : Int) * (967306864704293012368249 : Int) = (13454615046446285187961 : Int) * 983517597557 * 983517597557 := rfl
  have hBridge8 : (q11EdgeS002G007082P03LogY * q11EdgeS002G007082P03LogY) = N3.frac (13454615046446285187961) (967306864704293012368249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P03LogY ^ 2) = (q11EdgeS002G007082P03LogY * q11EdgeS002G007082P03LogY) := pow_two q11EdgeS002G007082P03LogY
  have hBridge10 : (q11EdgeS002G007082P03LogY ^ 2) = N3.frac (13454615046446285187961) (967306864704293012368249) := hBridge9.trans hBridge8
  have hInt11 : (905092173632725646499155297186108453848009722356617771865035877228542249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (967306864704293012368249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (875501872745065426326189104360697519164233903727055636134337086577087327504576965670997442652001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2435644104818218444981540090972264406042675437428346400216064784681 : Int) * (13454615046446285187961 : Int) * (875501872745065426326189104360697519164233903727055636134337086577087327504576965670997442652001 : Int) = (32770653820475394871888252704703381202906848318206606455027030370569577113769113078425441 : Int) * 905092173632725646499155297186108453848009722356617771865035877228542249 * 967306864704293012368249 := rfl
  have hBridge15 : (q11EdgeS002G007082P03LogP3 * (q11EdgeS002G007082P03LogY ^ 2)) = N3.frac (32770653820475394871888252704703381202906848318206606455027030370569577113769113078425441) (875501872745065426326189104360697519164233903727055636134337086577087327504576965670997442652001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (875501872745065426326189104360697519164233903727055636134337086577087327504576965670997442652001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (875501872745065426326189104360697519164233903727055636134337086577087327504576965670997442652001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32770653820475394871888252704703381202906848318206606455027030370569577113769113078425441 : Int) * 875501872745065426326189104360697519164233903727055636134337086577087327504576965670997442652001 = (32770653820475394871888252704703381202906848318206606455027030370569577113769113078425441 : Int) * 875501872745065426326189104360697519164233903727055636134337086577087327504576965670997442652001 := rfl
  have hBridge19 : (q11EdgeS002G007082P03LogP3 * (q11EdgeS002G007082P03LogY ^ 2)) = q11EdgeS002G007082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P03LogY ^ 2) 3 q11EdgeS002G007082P03LogP3 q11EdgeS002G007082P03LogP4 q11EdgeS002G007082P03LogP3_exact hBridge19
theorem q11EdgeS002G007082P03LogP5_exact : (q11EdgeS002G007082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G007082P03LogP5 := by
  have hBridge1 : q11EdgeS002G007082P03LogP5 = N3.frac (440916531974850688115974651622128652073010475427473920027672357260778081967040461799905048979146647270609315801) (846878971567766160304074549990948459086305800061524618805786700613991651302108392180002978208207283595918189376168716249) := rfl
  have hBridge2 : q11EdgeS002G007082P03LogP4 = N3.frac (32770653820475394871888252704703381202906848318206606455027030370569577113769113078425441) (875501872745065426326189104360697519164233903727055636134337086577087327504576965670997442652001) := rfl
  have hBridge3 : q11EdgeS002G007082P03LogY = N3.frac (-115994030219) (983517597557) := rfl
  have hInt4 : (983517597557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983517597557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (967306864704293012368249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115994030219 : Int) * (-115994030219 : Int) * (967306864704293012368249 : Int) = (13454615046446285187961 : Int) * 983517597557 * 983517597557 := rfl
  have hBridge8 : (q11EdgeS002G007082P03LogY * q11EdgeS002G007082P03LogY) = N3.frac (13454615046446285187961) (967306864704293012368249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P03LogY ^ 2) = (q11EdgeS002G007082P03LogY * q11EdgeS002G007082P03LogY) := pow_two q11EdgeS002G007082P03LogY
  have hBridge10 : (q11EdgeS002G007082P03LogY ^ 2) = N3.frac (13454615046446285187961) (967306864704293012368249) := hBridge9.trans hBridge8
  have hInt11 : (875501872745065426326189104360697519164233903727055636134337086577087327504576965670997442652001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (967306864704293012368249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (846878971567766160304074549990948459086305800061524618805786700613991651302108392180002978208207283595918189376168716249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32770653820475394871888252704703381202906848318206606455027030370569577113769113078425441 : Int) * (13454615046446285187961 : Int) * (846878971567766160304074549990948459086305800061524618805786700613991651302108392180002978208207283595918189376168716249 : Int) = (440916531974850688115974651622128652073010475427473920027672357260778081967040461799905048979146647270609315801 : Int) * 875501872745065426326189104360697519164233903727055636134337086577087327504576965670997442652001 * 967306864704293012368249 := rfl
  have hBridge15 : (q11EdgeS002G007082P03LogP4 * (q11EdgeS002G007082P03LogY ^ 2)) = N3.frac (440916531974850688115974651622128652073010475427473920027672357260778081967040461799905048979146647270609315801) (846878971567766160304074549990948459086305800061524618805786700613991651302108392180002978208207283595918189376168716249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (846878971567766160304074549990948459086305800061524618805786700613991651302108392180002978208207283595918189376168716249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (846878971567766160304074549990948459086305800061524618805786700613991651302108392180002978208207283595918189376168716249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (440916531974850688115974651622128652073010475427473920027672357260778081967040461799905048979146647270609315801 : Int) * 846878971567766160304074549990948459086305800061524618805786700613991651302108392180002978208207283595918189376168716249 = (440916531974850688115974651622128652073010475427473920027672357260778081967040461799905048979146647270609315801 : Int) * 846878971567766160304074549990948459086305800061524618805786700613991651302108392180002978208207283595918189376168716249 := rfl
  have hBridge19 : (q11EdgeS002G007082P03LogP4 * (q11EdgeS002G007082P03LogY ^ 2)) = q11EdgeS002G007082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P03LogY ^ 2) 4 q11EdgeS002G007082P03LogP4 q11EdgeS002G007082P03LogP5 q11EdgeS002G007082P03LogP4_exact hBridge19
theorem q11EdgeS002G007082P03LogP6_exact : (q11EdgeS002G007082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G007082P03LogP6 := by
  have hBridge1 : q11EdgeS002G007082P03LogP6 = N3.frac (5932362205335740679276154446540448405095119012239430938498193404582127367582214162827560430467456285763206306610446987979246892271761) (819191842771211990005842364927045403795891580748794245064294942081562876498806561580538257440522983560248854572321413727967576642766305577978001) := rfl
  have hBridge2 : q11EdgeS002G007082P03LogP5 = N3.frac (440916531974850688115974651622128652073010475427473920027672357260778081967040461799905048979146647270609315801) (846878971567766160304074549990948459086305800061524618805786700613991651302108392180002978208207283595918189376168716249) := rfl
  have hBridge3 : q11EdgeS002G007082P03LogY = N3.frac (-115994030219) (983517597557) := rfl
  have hInt4 : (983517597557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983517597557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (967306864704293012368249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115994030219 : Int) * (-115994030219 : Int) * (967306864704293012368249 : Int) = (13454615046446285187961 : Int) * 983517597557 * 983517597557 := rfl
  have hBridge8 : (q11EdgeS002G007082P03LogY * q11EdgeS002G007082P03LogY) = N3.frac (13454615046446285187961) (967306864704293012368249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P03LogY ^ 2) = (q11EdgeS002G007082P03LogY * q11EdgeS002G007082P03LogY) := pow_two q11EdgeS002G007082P03LogY
  have hBridge10 : (q11EdgeS002G007082P03LogY ^ 2) = N3.frac (13454615046446285187961) (967306864704293012368249) := hBridge9.trans hBridge8
  have hInt11 : (846878971567766160304074549990948459086305800061524618805786700613991651302108392180002978208207283595918189376168716249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (967306864704293012368249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (819191842771211990005842364927045403795891580748794245064294942081562876498806561580538257440522983560248854572321413727967576642766305577978001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (440916531974850688115974651622128652073010475427473920027672357260778081967040461799905048979146647270609315801 : Int) * (13454615046446285187961 : Int) * (819191842771211990005842364927045403795891580748794245064294942081562876498806561580538257440522983560248854572321413727967576642766305577978001 : Int) = (5932362205335740679276154446540448405095119012239430938498193404582127367582214162827560430467456285763206306610446987979246892271761 : Int) * 846878971567766160304074549990948459086305800061524618805786700613991651302108392180002978208207283595918189376168716249 * 967306864704293012368249 := rfl
  have hBridge15 : (q11EdgeS002G007082P03LogP5 * (q11EdgeS002G007082P03LogY ^ 2)) = N3.frac (5932362205335740679276154446540448405095119012239430938498193404582127367582214162827560430467456285763206306610446987979246892271761) (819191842771211990005842364927045403795891580748794245064294942081562876498806561580538257440522983560248854572321413727967576642766305577978001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (819191842771211990005842364927045403795891580748794245064294942081562876498806561580538257440522983560248854572321413727967576642766305577978001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (819191842771211990005842364927045403795891580748794245064294942081562876498806561580538257440522983560248854572321413727967576642766305577978001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5932362205335740679276154446540448405095119012239430938498193404582127367582214162827560430467456285763206306610446987979246892271761 : Int) * 819191842771211990005842364927045403795891580748794245064294942081562876498806561580538257440522983560248854572321413727967576642766305577978001 = (5932362205335740679276154446540448405095119012239430938498193404582127367582214162827560430467456285763206306610446987979246892271761 : Int) * 819191842771211990005842364927045403795891580748794245064294942081562876498806561580538257440522983560248854572321413727967576642766305577978001 := rfl
  have hBridge19 : (q11EdgeS002G007082P03LogP5 * (q11EdgeS002G007082P03LogY ^ 2)) = q11EdgeS002G007082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P03LogY ^ 2) 5 q11EdgeS002G007082P03LogP5 q11EdgeS002G007082P03LogP6 q11EdgeS002G007082P03LogP5_exact hBridge19
def q11EdgeS002G007082P03LogPositive : QI := ⟨((315921481411 : Rat) / 274877906944), ((1263685925651 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G007082P03LogPositive_exact : logPos q11EdgeS002G007082P03LogArgument q11EdgeS002G007082P03LogK = q11EdgeS002G007082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G007082P03LogArgument q11EdgeS002G007082P03LogK q11EdgeS002G007082P03LogDown q11EdgeS002G007082P03LogUp q11EdgeS002G007082P03LogY q11EdgeS002G007082P03LogH0 q11EdgeS002G007082P03LogP6 q11EdgeS002G007082P03LogPositive
    q11EdgeS002G007082P03LogDown_exact q11EdgeS002G007082P03LogUp_exact q11EdgeS002G007082P03LogY_exact q11EdgeS002G007082P03LogH0_exact q11EdgeS002G007082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P03LogDown = N3.frac (433761783669) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G007082P03LogUp = N3.frac (867523567339) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G007082P03LogY = N3.frac (-115994030219) (983517597557) := rfl
  have hBridge7 : q11EdgeS002G007082P03LogH0 = N3.frac (2948155691551783946897352943636360662573978855507343666798662254202904875533862711841677395799711018057420034669190912540812) (2934435636482309745453618315718636410734049597213182804162050917627481071761805578903710319491438237659856526188424601802785) := rfl
  have hBridge8 : q11EdgeS002G007082P03LogP6 = N3.frac (5932362205335740679276154446540448405095119012239430938498193404582127367582214162827560430467456285763206306610446987979246892271761) (819191842771211990005842364927045403795891580748794245064294942081562876498806561580538257440522983560248854572321413727967576642766305577978001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (433761783669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 433761783668 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G007082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (983517597557 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 983517597556 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-115994030219 : Int) * 1 < (0 : Int) * 983517597557 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115994030218 rfl
  have hBridge16 : q11EdgeS002G007082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G007082P03LogY) = N3.frac (115994030219) (983517597557) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-115994030219) (983517597557))
  have hInt18 : (983517597557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2934435636482309745453618315718636410734049597213182804162050917627481071761805578903710319491438237659856526188424601802785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2886069087378727463378870889048446012657137946708793073918924739014887485980662536315896775259688245533868092378147018667709474311796245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-115994030219 : Int) * (2948155691551783946897352943636360662573978855507343666798662254202904875533862711841677395799711018057420034669190912540812 : Int) * (2886069087378727463378870889048446012657137946708793073918924739014887485980662536315896775259688245533868092378147018667709474311796245 : Int) = (-341968460376174470139770648635264622441788965688785855863062296502786407890257305155160816992040903500019634178594158377539133198797828 : Int) * 983517597557 * 2934435636482309745453618315718636410734049597213182804162050917627481071761805578903710319491438237659856526188424601802785 := rfl
  have hBridge22 : (q11EdgeS002G007082P03LogY * q11EdgeS002G007082P03LogH0) = N3.frac (-341968460376174470139770648635264622441788965688785855863062296502786407890257305155160816992040903500019634178594158377539133198797828) (2886069087378727463378870889048446012657137946708793073918924739014887485980662536315896775259688245533868092378147018667709474311796245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2886069087378727463378870889048446012657137946708793073918924739014887485980662536315896775259688245533868092378147018667709474311796245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2886069087378727463378870889048446012657137946708793073918924739014887485980662536315896775259688245533868092378147018667709474311796245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-341968460376174470139770648635264622441788965688785855863062296502786407890257305155160816992040903500019634178594158377539133198797828 : Int) * (2886069087378727463378870889048446012657137946708793073918924739014887485980662536315896775259688245533868092378147018667709474311796245 : Int) = (-683936920752348940279541297270529244883577931377571711726124593005572815780514610310321633984081807000039268357188316755078266397595656 : Int) * 1 * 2886069087378727463378870889048446012657137946708793073918924739014887485980662536315896775259688245533868092378147018667709474311796245 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G007082P03LogY * q11EdgeS002G007082P03LogH0)) = N3.frac (-683936920752348940279541297270529244883577931377571711726124593005572815780514610310321633984081807000039268357188316755078266397595656) (2886069087378727463378870889048446012657137946708793073918924739014887485980662536315896775259688245533868092378147018667709474311796245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (983517597557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (819191842771211990005842364927045403795891580748794245064294942081562876498806561580538257440522983560248854572321413727967576642766305577978001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (805689593140634093611699177147098973115594255884897187030142866436125181037944525023358763724830344608817760014030631538156510120084784484641451869317343557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (115994030219 : Int) * (5932362205335740679276154446540448405095119012239430938498193404582127367582214162827560430467456285763206306610446987979246892271761 : Int) * (805689593140634093611699177147098973115594255884897187030142866436125181037944525023358763724830344608817760014030631538156510120084784484641451869317343557 : Int) = (688118600915767387392705845918123992306413588275101983143522976248005774942638270569949831057690772706878851807303567384762293767032482994345659 : Int) * 983517597557 * 819191842771211990005842364927045403795891580748794245064294942081562876498806561580538257440522983560248854572321413727967576642766305577978001 := rfl
  have hBridge32 : ((-q11EdgeS002G007082P03LogY) * q11EdgeS002G007082P03LogP6) = N3.frac (688118600915767387392705845918123992306413588275101983143522976248005774942638270569949831057690772706878851807303567384762293767032482994345659) (805689593140634093611699177147098973115594255884897187030142866436125181037944525023358763724830344608817760014030631538156510120084784484641451869317343557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (983517597557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (983517597557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (967306864704293012368249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-115994030219 : Int) * (-115994030219 : Int) * (967306864704293012368249 : Int) = (13454615046446285187961 : Int) * 983517597557 * 983517597557 := rfl
  have hBridge37 : (q11EdgeS002G007082P03LogY * q11EdgeS002G007082P03LogY) = N3.frac (13454615046446285187961) (967306864704293012368249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G007082P03LogY ^ 2) = (q11EdgeS002G007082P03LogY * q11EdgeS002G007082P03LogY) := pow_two q11EdgeS002G007082P03LogY
  have hBridge39 : (q11EdgeS002G007082P03LogY ^ 2) = N3.frac (13454615046446285187961) (967306864704293012368249) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (967306864704293012368249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (967306864704293012368249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 967306864704293012368249 - (13454615046446285187961 : Int) * 1) * (967306864704293012368249 : Int) = (953852249657846727180288 : Int) * 1 * 967306864704293012368249 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G007082P03LogY ^ 2)) = N3.frac (953852249657846727180288) (967306864704293012368249) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (805689593140634093611699177147098973115594255884897187030142866436125181037944525023358763724830344608817760014030631538156510120084784484641451869317343557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (967306864704293012368249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (794482970177249006998642895074640199527227626285393774254833950333378661360917451961938119311028632341444493727873436894761136780648347326832539096353603584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (953852249657846727180288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (688118600915767387392705845918123992306413588275101983143522976248005774942638270569949831057690772706878851807303567384762293767032482994345659 : Int) * 967306864704293012368249 * (794482970177249006998642895074640199527227626285393774254833950333378661360917451961938119311028632341444493727873436894761136780648347326832539096353603584 : Int) = (688118600915767387392705845918123992306413588275101983143522976248005774942638270569949831057690772706878851807303567384762293767032482994345659 : Int) * 805689593140634093611699177147098973115594255884897187030142866436125181037944525023358763724830344608817760014030631538156510120084784484641451869317343557 * (953852249657846727180288 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G007082P03LogY) * q11EdgeS002G007082P03LogP6) / ((1 : Rat) - (q11EdgeS002G007082P03LogY ^ 2))) = N3.frac (688118600915767387392705845918123992306413588275101983143522976248005774942638270569949831057690772706878851807303567384762293767032482994345659) (794482970177249006998642895074640199527227626285393774254833950333378661360917451961938119311028632341444493727873436894761136780648347326832539096353603584) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (794482970177249006998642895074640199527227626285393774254833950333378661360917451961938119311028632341444493727873436894761136780648347326832539096353603584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (397241485088624503499321447537320099763613813142696887127416975166689330680458725980969059655514316170722246863936718447380568390324173663416269548176801792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (688118600915767387392705845918123992306413588275101983143522976248005774942638270569949831057690772706878851807303567384762293767032482994345659 : Int) * (397241485088624503499321447537320099763613813142696887127416975166689330680458725980969059655514316170722246863936718447380568390324173663416269548176801792 : Int) = (688118600915767387392705845918123992306413588275101983143522976248005774942638270569949831057690772706878851807303567384762293767032482994345659 : Int) * 1 * 794482970177249006998642895074640199527227626285393774254833950333378661360917451961938119311028632341444493727873436894761136780648347326832539096353603584 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G007082P03LogY) * q11EdgeS002G007082P03LogP6) / ((1 : Rat) - (q11EdgeS002G007082P03LogY ^ 2)))) = N3.frac (688118600915767387392705845918123992306413588275101983143522976248005774942638270569949831057690772706878851807303567384762293767032482994345659) (397241485088624503499321447537320099763613813142696887127416975166689330680458725980969059655514316170722246863936718447380568390324173663416269548176801792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G007082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G007082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G007082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G007082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((867523567339 : Int) * 549755813888 - (433761783669 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G007082P03LogUp - q11EdgeS002G007082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (867523567338 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (433761783669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (867523567338 : Int) = (1 : Int) * 1099511627776 * (433761783669 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G007082P03LogUp - q11EdgeS002G007082P03LogDown) / q11EdgeS002G007082P03LogDown) = N3.frac (1) (867523567338) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2886069087378727463378870889048446012657137946708793073918924739014887485980662536315896775259688245533868092378147018667709474311796245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (397241485088624503499321447537320099763613813142696887127416975166689330680458725980969059655514316170722246863936718447380568390324173663416269548176801792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (152937971759120433847238757301868238408991318059938301544055535439175392311976609502673087967373011725728065042615636602241518830274806860415263776048068689920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-683936920752348940279541297270529244883577931377571711726124593005572815780514610310321633984081807000039268357188316755078266397595656 : Int) * 397241485088624503499321447537320099763613813142696887127416975166689330680458725980969059655514316170722246863936718447380568390324173663416269548176801792 - (688118600915767387392705845918123992306413588275101983143522976248005774942638270569949831057690772706878851807303567384762293767032482994345659 : Int) * 2886069087378727463378870889048446012657137946708793073918924739014887485980662536315896775259688245533868092378147018667709474311796245) * (152937971759120433847238757301868238408991318059938301544055535439175392311976609502673087967373011725728065042615636602241518830274806860415263776048068689920 : Int) = (-36243042804914285307636120587662084798919710610261128125734817871932119264305997315965864460215776301863813880478941337614137833882911821870434031581025169211 : Int) * 2886069087378727463378870889048446012657137946708793073918924739014887485980662536315896775259688245533868092378147018667709474311796245 * 397241485088624503499321447537320099763613813142696887127416975166689330680458725980969059655514316170722246863936718447380568390324173663416269548176801792 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G007082P03LogY * q11EdgeS002G007082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G007082P03LogY) * q11EdgeS002G007082P03LogP6) / ((1 : Rat) - (q11EdgeS002G007082P03LogY ^ 2))))) = N3.frac (-36243042804914285307636120587662084798919710610261128125734817871932119264305997315965864460215776301863813880478941337614137833882911821870434031581025169211) (152937971759120433847238757301868238408991318059938301544055535439175392311976609502673087967373011725728065042615636602241518830274806860415263776048068689920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G007082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (152937971759120433847238757301868238408991318059938301544055535439175392311976609502673087967373011725728065042615636602241518830274806860415263776048068689920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (14585301566993754753803134660898994294070369535440282968907884162824191313932095480220135494935322926113897804509700451110984690692406354943777444462592000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-36243042804914285307636120587662084798919710610261128125734817871932119264305997315965864460215776301863813880478941337614137833882911821870434031581025169211 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 152937971759120433847238757301868238408991318059938301544055535439175392311976609502673087967373011725728065042615636602241518830274806860415263776048068689920) * (14585301566993754753803134660898994294070369535440282968907884162824191313932095480220135494935322926113897804509700451110984690692406354943777444462592000000000000000000000 : Int) = (16763115410410637906273104522518677035096996742379399874176624989910898346482838149303098060457136471815676773514577519575030415997501927678782526803683657922315605476860853 : Int) * 152937971759120433847238757301868238408991318059938301544055535439175392311976609502673087967373011725728065042615636602241518830274806860415263776048068689920 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G007082P03LogY * q11EdgeS002G007082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G007082P03LogY) * q11EdgeS002G007082P03LogP6) / ((1 : Rat) - (q11EdgeS002G007082P03LogY ^ 2))))) + ((q11EdgeS002G007082P03LogK : Rat) * L2.lo)) = N3.frac (16763115410410637906273104522518677035096996742379399874176624989910898346482838149303098060457136471815676773514577519575030415997501927678782526803683657922315605476860853) (14585301566993754753803134660898994294070369535440282968907884162824191313932095480220135494935322926113897804509700451110984690692406354943777444462592000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2886069087378727463378870889048446012657137946708793073918924739014887485980662536315896775259688245533868092378147018667709474311796245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (397241485088624503499321447537320099763613813142696887127416975166689330680458725980969059655514316170722246863936718447380568390324173663416269548176801792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (152937971759120433847238757301868238408991318059938301544055535439175392311976609502673087967373011725728065042615636602241518830274806860415263776048068689920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-683936920752348940279541297270529244883577931377571711726124593005572815780514610310321633984081807000039268357188316755078266397595656 : Int) * 397241485088624503499321447537320099763613813142696887127416975166689330680458725980969059655514316170722246863936718447380568390324173663416269548176801792 + (688118600915767387392705845918123992306413588275101983143522976248005774942638270569949831057690772706878851807303567384762293767032482994345659 : Int) * 2886069087378727463378870889048446012657137946708793073918924739014887485980662536315896775259688245533868092378147018667709474311796245) * (152937971759120433847238757301868238408991318059938301544055535439175392311976609502673087967373011725728065042615636602241518830274806860415263776048068689920 : Int) = (-36243042804384433984930979699369701297562755136185189662762989344911606572595032869260032991876914931949391985494644621722514086996644855669819019675379011781 : Int) * 2886069087378727463378870889048446012657137946708793073918924739014887485980662536315896775259688245533868092378147018667709474311796245 * 397241485088624503499321447537320099763613813142696887127416975166689330680458725980969059655514316170722246863936718447380568390324173663416269548176801792 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G007082P03LogY * q11EdgeS002G007082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G007082P03LogY) * q11EdgeS002G007082P03LogP6) / ((1 : Rat) - (q11EdgeS002G007082P03LogY ^ 2))))) = N3.frac (-36243042804384433984930979699369701297562755136185189662762989344911606572595032869260032991876914931949391985494644621722514086996644855669819019675379011781) (152937971759120433847238757301868238408991318059938301544055535439175392311976609502673087967373011725728065042615636602241518830274806860415263776048068689920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (152937971759120433847238757301868238408991318059938301544055535439175392311976609502673087967373011725728065042615636602241518830274806860415263776048068689920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (867523567338 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (5664369324411867920268102122291416237370048817034751909039093905154644159702837388987892146939741175026965371948727281564500697417585439274639399112891432960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-36243042804384433984930979699369701297562755136185189662762989344911606572595032869260032991876914931949391985494644621722514086996644855669819019675379011781 : Int) * 867523567338 + (1 : Int) * 152937971759120433847238757301868238408991318059938301544055535439175392311976609502673087967373011725728065042615636602241518830274806860415263776048068689920) * (5664369324411867920268102122291416237370048817034751909039093905154644159702837388987892146939741175026965371948727281564500697417585439274639399112891432960 : Int) = (-1342334918674375607425143734934978283119150196058093636804449886407102812089433532370931076561359745674028984919634498606207590943443688681289551455675777183 : Int) * 152937971759120433847238757301868238408991318059938301544055535439175392311976609502673087967373011725728065042615636602241518830274806860415263776048068689920 * 867523567338 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G007082P03LogY * q11EdgeS002G007082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G007082P03LogY) * q11EdgeS002G007082P03LogP6) / ((1 : Rat) - (q11EdgeS002G007082P03LogY ^ 2))))) + ((q11EdgeS002G007082P03LogUp - q11EdgeS002G007082P03LogDown) / q11EdgeS002G007082P03LogDown)) = N3.frac (-1342334918674375607425143734934978283119150196058093636804449886407102812089433532370931076561359745674028984919634498606207590943443688681289551455675777183) (5664369324411867920268102122291416237370048817034751909039093905154644159702837388987892146939741175026965371948727281564500697417585439274639399112891432960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G007082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (5664369324411867920268102122291416237370048817034751909039093905154644159702837388987892146939741175026965371948727281564500697417585439274639399112891432960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (540196354333102027918634617070333122002606279090380850700292006030525604219707240008153166479086034300514733500359275967073507062681716849769534980096000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1342334918674375607425143734934978283119150196058093636804449886407102812089433532370931076561359745674028984919634498606207590943443688681289551455675777183 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 5664369324411867920268102122291416237370048817034751909039093905154644159702837388987892146939741175026965371948727281564500697417585439274639399112891432960) * (540196354333102027918634617070333122002606279090380850700292006030525604219707240008153166479086034300514733500359275967073507062681716849769534980096000000000000000000000 : Int) = (620856126313999297670242112357462264625887755615335225823999125266139847743406253268155450100729340865440115569191587484702569266937853897437942816399901891236236751828881 : Int) * 5664369324411867920268102122291416237370048817034751909039093905154644159702837388987892146939741175026965371948727281564500697417585439274639399112891432960 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G007082P03LogY * q11EdgeS002G007082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G007082P03LogY) * q11EdgeS002G007082P03LogP6) / ((1 : Rat) - (q11EdgeS002G007082P03LogY ^ 2))))) + ((q11EdgeS002G007082P03LogUp - q11EdgeS002G007082P03LogDown) / q11EdgeS002G007082P03LogDown)) + ((q11EdgeS002G007082P03LogK : Rat) * L2.hi)) = N3.frac (620856126313999297670242112357462264625887755615335225823999125266139847743406253268155450100729340865440115569191587484702569266937853897437942816399901891236236751828881) (540196354333102027918634617070333122002606279090380850700292006030525604219707240008153166479086034300514733500359275967073507062681716849769534980096000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (14585301566993754753803134660898994294070369535440282968907884162824191313932095480220135494935322926113897804509700451110984690692406354943777444462592000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1263685925644 : Int) * 14585301566993754753803134660898994294070369535440282968907884162824191313932095480220135494935322926113897804509700451110984690692406354943777444462592000000000000000000000 ≤ (16763115410410637906273104522518677035096996742379399874176624989910898346482838149303098060457136471815676773514577519575030415997501927678782526803683657922315605476860853 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14164126486030121856572176530539103396551032376302460318835204361787547706030052648530955003536748617428640873529139424177219322880589820185195463625941533070297184681852928 rfl
  have hInt115 : (16763115410410637906273104522518677035096996742379399874176624989910898346482838149303098060457136471815676773514577519575030415997501927678782526803683657922315605476860853 : Int) * 1099511627776 < ((1263685925644 : Int)+1) * 14585301566993754753803134660898994294070369535440282968907884162824191313932095480220135494935322926113897804509700451110984690692406354943777444462592000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 421175080963632897230958130359890897519337159137822650072679801036643607902042831689180491398574308685256930980561026933765367811816534758581980836650466929702815318147071 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G007082P03LogY * q11EdgeS002G007082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G007082P03LogY) * q11EdgeS002G007082P03LogP6) / ((1 : Rat) - (q11EdgeS002G007082P03LogY ^ 2))))) + ((q11EdgeS002G007082P03LogK : Rat) * L2.lo))) = N3.frac (1263685925644) 1099511627776 := root129_rdn_cert (1263685925644 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (540196354333102027918634617070333122002606279090380850700292006030525604219707240008153166479086034300514733500359275967073507062681716849769534980096000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1263685925651 : Int)-1) * 540196354333102027918634617070333122002606279090380850700292006030525604219707240008153166479086034300514733500359275967073507062681716849769534980096000000000000000000000 < (620856126313999297670242112357462264625887755615335225823999125266139847743406253268155450100729340865440115569191587484702569266937853897437942816399901891236236751828881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25810091676740477520816927587212340854353325424874741393422884003120340017171036156474118730006777266826853695747739803472869171841461511993950737455579959887893318598655 rfl
  have hInt119 : (620856126313999297670242112357462264625887755615335225823999125266139847743406253268155450100729340865440115569191587484702569266937853897437942816399901891236236751828881 : Int) * 1099511627776 ≤ (1263685925651 : Int) * 540196354333102027918634617070333122002606279090380850700292006030525604219707240008153166479086034300514733500359275967073507062681716849769534980096000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 514386262656361550397817689483120781148252953665506109306869122027405264202536203851679047749079257033687879804611536163600637890840255337775584242640420040112106681401344 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G007082P03LogY * q11EdgeS002G007082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G007082P03LogY) * q11EdgeS002G007082P03LogP6) / ((1 : Rat) - (q11EdgeS002G007082P03LogY ^ 2))))) + ((q11EdgeS002G007082P03LogUp - q11EdgeS002G007082P03LogDown) / q11EdgeS002G007082P03LogDown)) + ((q11EdgeS002G007082P03LogK : Rat) * L2.hi))) = N3.frac (1263685925651) 1099511627776 := root129_rup_cert (1263685925651 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G007082P03LogPositive.lo = N3.frac (315921481411) (274877906944) := rfl
  have hBridge122 : q11EdgeS002G007082P03LogPositive.hi = N3.frac (1263685925651) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1263685925644 : Int) * 274877906944 = (315921481411 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G007082P03LogY * q11EdgeS002G007082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G007082P03LogY) * q11EdgeS002G007082P03LogP6) / ((1 : Rat) - (q11EdgeS002G007082P03LogY ^ 2))))) + ((q11EdgeS002G007082P03LogK : Rat) * L2.lo))) = q11EdgeS002G007082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1263685925651 : Int) * 1099511627776 = (1263685925651 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G007082P03LogY * q11EdgeS002G007082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G007082P03LogY) * q11EdgeS002G007082P03LogP6) / ((1 : Rat) - (q11EdgeS002G007082P03LogY ^ 2))))) + ((q11EdgeS002G007082P03LogUp - q11EdgeS002G007082P03LogDown) / q11EdgeS002G007082P03LogDown)) + ((q11EdgeS002G007082P03LogK : Rat) * L2.hi))) = q11EdgeS002G007082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G007082P03LogValue : QI := ⟨((315921481411 : Rat) / 274877906944), ((1263685925651 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G007082P03LogValue_exact : logI q11EdgeS002G007082P03LogArgument = q11EdgeS002G007082P03LogValue := by
  refine q11LogI082_exact q11EdgeS002G007082P03LogArgument q11EdgeS002G007082P03LogK q11EdgeS002G007082P03LogPositive q11EdgeS002G007082P03LogValue q11EdgeS002G007082P03LogK_exact q11EdgeS002G007082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P03LogArgument = N3.frac (310997238668370286148443456149857345261761) (98540573707734966030763106524554376562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98540573707734966030763106524554376562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98540573707734966030763106524554376562499 rfl
  have hInt7 : (0 : Int) * 98540573707734966030763106524554376562500 < (310997238668370286148443456149857345261761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 310997238668370286148443456149857345261760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G007082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G007082P03LogPositive.lo = N3.frac (315921481411) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G007082P03LogPositive.hi = N3.frac (1263685925651) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G007082P03LogValue.lo = N3.frac (315921481411) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G007082P03LogValue.hi = N3.frac (1263685925651) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (315921481411 : Int) * 274877906944 = (315921481411 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G007082P03LogPositive.lo = q11EdgeS002G007082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1263685925651 : Int) * 1099511627776 = (1263685925651 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G007082P03LogPositive.hi = q11EdgeS002G007082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G007082P03AtanMagnitude : Rat := ((555593127550829398431 : Rat) / 48099015443750000000)
def q11EdgeS002G007082P03AtanReduced : Rat := ((48099015443750000000 : Rat) / 555593127550829398431)
def q11EdgeS002G007082P03AtanRatio : Rat := ((48099015443750000000 : Rat) / 555593127550829398431)
def q11EdgeS002G007082P03AtanDown : Rat := ((11898416337 : Rat) / 137438953472)
def q11EdgeS002G007082P03AtanUp : Rat := ((95187330697 : Rat) / 1099511627776)
def q11EdgeS002G007082P03AtanIndex : Nat := 0
theorem q11EdgeS002G007082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G007082P03AtanArgument = q11EdgeS002G007082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G007082P03AtanArgument = N3.frac (555593127550829398431) (48099015443750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (48099015443750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48099015443749999999 rfl
  have hInt5 : (0 : Int) * 48099015443750000000 ≤ (555593127550829398431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 555593127550829398431 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G007082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G007082P03AtanMagnitude = N3.frac (555593127550829398431) (48099015443750000000) := rfl
  have hInt8 : (48099015443750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48099015443750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (555593127550829398431 : Int) * 48099015443750000000 = (555593127550829398431 : Int) * 48099015443750000000 := rfl
  have hBridge11 : q11EdgeS002G007082P03AtanArgument = q11EdgeS002G007082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G007082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G007082P03AtanMagnitude = q11EdgeS002G007082P03AtanReduced := by
  have hBridge1 : q11EdgeS002G007082P03AtanMagnitude = N3.frac (555593127550829398431) (48099015443750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (48099015443750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48099015443749999999 rfl
  have hInt5 : (1 : Int) * 48099015443750000000 < (555593127550829398431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 507494112107079398430 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G007082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (48099015443750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (555593127550829398431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (555593127550829398431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 48099015443750000000 * (555593127550829398431 : Int) = (48099015443750000000 : Int) * 1 * (555593127550829398431 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G007082P03AtanMagnitude) = N3.frac (48099015443750000000) (555593127550829398431) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G007082P03AtanReduced = N3.frac (48099015443750000000) (555593127550829398431) := rfl
  have hInt14 : (555593127550829398431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (555593127550829398431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (48099015443750000000 : Int) * 555593127550829398431 = (48099015443750000000 : Int) * 555593127550829398431 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G007082P03AtanMagnitude) = q11EdgeS002G007082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G007082P03AtanIndex_exact : atIdx q11EdgeS002G007082P03AtanReduced = q11EdgeS002G007082P03AtanIndex := by
  have hBridge1 : q11EdgeS002G007082P03AtanReduced = N3.frac (48099015443750000000) (555593127550829398431) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (555593127550829398431 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 555593127550829398430 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (48099015443750000000 : Int) * 8 < (1 : Int) * 555593127550829398431 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 170801004000829398430 rfl
  have hBridge13 : q11EdgeS002G007082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G007082P03AtanIndex]
theorem q11EdgeS002G007082P03AtanRatio_exact : (q11EdgeS002G007082P03AtanReduced - (q11EdgeS002G007082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G007082P03AtanReduced * ((q11EdgeS002G007082P03AtanIndex : Rat) / 4)) = q11EdgeS002G007082P03AtanRatio := by
  have hBridge1 : q11EdgeS002G007082P03AtanReduced = N3.frac (48099015443750000000) (555593127550829398431) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G007082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G007082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G007082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G007082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (555593127550829398431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (555593127550829398431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((48099015443750000000 : Int) * 1 - (0 : Int) * 555593127550829398431) * (555593127550829398431 : Int) = (48099015443750000000 : Int) * 555593127550829398431 * 1 := rfl
  have hBridge16 : (q11EdgeS002G007082P03AtanReduced - ((q11EdgeS002G007082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (48099015443750000000) (555593127550829398431) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (555593127550829398431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48099015443750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 555593127550829398431 * 1 := rfl
  have hBridge22 : (q11EdgeS002G007082P03AtanReduced * ((q11EdgeS002G007082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G007082P03AtanReduced * ((q11EdgeS002G007082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (555593127550829398431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (555593127550829398431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (48099015443750000000 : Int) * 1 * (555593127550829398431 : Int) = (48099015443750000000 : Int) * 555593127550829398431 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G007082P03AtanReduced - ((q11EdgeS002G007082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G007082P03AtanReduced * ((q11EdgeS002G007082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (48099015443750000000) (555593127550829398431) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G007082P03AtanRatio = N3.frac (48099015443750000000) (555593127550829398431) := rfl
  have hInt35 : (555593127550829398431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (555593127550829398431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (48099015443750000000 : Int) * 555593127550829398431 = (48099015443750000000 : Int) * 555593127550829398431 := rfl
  have hBridge38 : ((q11EdgeS002G007082P03AtanReduced - ((q11EdgeS002G007082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G007082P03AtanReduced * ((q11EdgeS002G007082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G007082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G007082P03AtanDown_exact : rdn q11EdgeS002G007082P03AtanRatio = q11EdgeS002G007082P03AtanDown := by
  have hBridge1 : q11EdgeS002G007082P03AtanRatio = N3.frac (48099015443750000000) (555593127550829398431) := rfl
  have hInt2 : 0 < (555593127550829398431 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (95187330696 : Int) * 555593127550829398431 ≤ (48099015443750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 374818968069659462024 rfl
  have hInt4 : (48099015443750000000 : Int) * 1099511627776 < ((95187330696 : Int)+1) * 555593127550829398431 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180774159481169936406 rfl
  have hBridge5 : (rdn q11EdgeS002G007082P03AtanRatio) = N3.frac (95187330696) 1099511627776 := root129_rdn_cert (95187330696 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G007082P03AtanDown = N3.frac (11898416337) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (95187330696 : Int) * 137438953472 = (11898416337 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G007082P03AtanRatio) = q11EdgeS002G007082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G007082P03AtanUp_exact : rup q11EdgeS002G007082P03AtanRatio = q11EdgeS002G007082P03AtanUp := by
  have hBridge1 : q11EdgeS002G007082P03AtanRatio = N3.frac (48099015443750000000) (555593127550829398431) := rfl
  have hInt2 : 0 < (555593127550829398431 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((95187330697 : Int)-1) * 555593127550829398431 < (48099015443750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 374818968069659462023 rfl
  have hInt4 : (48099015443750000000 : Int) * 1099511627776 ≤ (95187330697 : Int) * 555593127550829398431 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 180774159481169936407 rfl
  have hBridge5 : (rup q11EdgeS002G007082P03AtanRatio) = N3.frac (95187330697) 1099511627776 := root129_rup_cert (95187330697 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G007082P03AtanUp = N3.frac (95187330697) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (95187330697 : Int) * 1099511627776 = (95187330697 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G007082P03AtanRatio) = q11EdgeS002G007082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G007082P03AtanH0 : Rat := ((923586663007921217280162896753284353626440202727543755985314822558079005053434050812953835062679314063604751694973 : Rat) / (385 * 2 ^ 370))
def q11EdgeS002G007082P03AtanH1 : Rat := ((48796932180264210124170374648104499758050508994026867049021332550538153528029214585174058729 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS002G007082P03AtanH2 : Rat := ((516216761660154143801386634123722627545140644111507004559683923535933 : Rat) / (385 * 2 ^ 222))
def q11EdgeS002G007082P03AtanH3 : Rat := ((3902191970412343218774423344768309560851194055 : Rat) / (77 * 2 ^ 148))
def q11EdgeS002G007082P03AtanH4 : Rat := ((206509974444307092924503 : Rat) / (99 * 2 ^ 74))
def q11EdgeS002G007082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G007082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G007082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G007082P03AtanP1 : Rat := ((141572311328588497569 : Rat) / (1 * 2 ^ 74))
def q11EdgeS002G007082P03AtanP2 : Rat := ((20042719334918787045692824652652718909761 : Rat) / (1 * 2 ^ 148))
def q11EdgeS002G007082P03AtanP3 : Rat := ((2837494101554642712833706936169883101787186424552242678871009 : Rat) / (1 * 2 ^ 222))
def q11EdgeS002G007082P03AtanP4 : Rat := ((401710598338327385325916805816921916016776284074301222299934010431503588461077121 : Rat) / (1 * 2 ^ 296))
def q11EdgeS002G007082P03AtanP5 : Rat := ((56871097891947249780712553885931019177912825366532635933891773603361665398760159087254047024830018849 : Rat) / (1 * 2 ^ 370))
def q11EdgeS002G007082P03AtanP6 : Rat := ((8051372776357389052964189389589187567237465042122748122527532189439467434688515217818500031264089840330260370202860678081 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS002G007082P03AtanH6_exact : hsum (-q11EdgeS002G007082P03AtanDown ^ 2) 6 0 = q11EdgeS002G007082P03AtanH6 := by
  have hBridge1 : q11EdgeS002G007082P03AtanDown = N3.frac (11898416337) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11898416337 : Int) * (11898416337 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (141572311328588497569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G007082P03AtanDown * q11EdgeS002G007082P03AtanDown) = N3.frac (141572311328588497569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P03AtanDown ^ 2) = (q11EdgeS002G007082P03AtanDown * q11EdgeS002G007082P03AtanDown) := pow_two q11EdgeS002G007082P03AtanDown
  have hBridge8 : (q11EdgeS002G007082P03AtanDown ^ 2) = N3.frac (141572311328588497569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P03AtanDown ^ 2)) = N3.frac (-141572311328588497569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (141572311328588497569) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G007082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G007082P03AtanH5_exact : hsum (-q11EdgeS002G007082P03AtanDown ^ 2) 5 1 = q11EdgeS002G007082P03AtanH5 := by
  have hBridge1 : q11EdgeS002G007082P03AtanDown = N3.frac (11898416337) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11898416337 : Int) * (11898416337 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (141572311328588497569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G007082P03AtanDown * q11EdgeS002G007082P03AtanDown) = N3.frac (141572311328588497569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P03AtanDown ^ 2) = (q11EdgeS002G007082P03AtanDown * q11EdgeS002G007082P03AtanDown) := pow_two q11EdgeS002G007082P03AtanDown
  have hBridge8 : (q11EdgeS002G007082P03AtanDown ^ 2) = N3.frac (141572311328588497569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P03AtanDown ^ 2)) = N3.frac (-141572311328588497569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (141572311328588497569) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-141572311328588497569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G007082P03AtanDown ^ 2)) * q11EdgeS002G007082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G007082P03AtanDown ^ 2)) * q11EdgeS002G007082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G007082P03AtanDown ^ 2)) * q11EdgeS002G007082P03AtanH6)) = q11EdgeS002G007082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082P03AtanDown ^ 2) 5 0 q11EdgeS002G007082P03AtanH6 q11EdgeS002G007082P03AtanH5 q11EdgeS002G007082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_74c1fb6111782f4c : q11EdgeS002G007082P03AtanH4 = N3.frac (206509974444307092924503) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G007082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P03AtanH4_exact : hsum (-q11EdgeS002G007082P03AtanDown ^ 2) 4 2 = q11EdgeS002G007082P03AtanH4 := by
  have hBridge1 : q11EdgeS002G007082P03AtanDown = N3.frac (11898416337) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11898416337 : Int) * (11898416337 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (141572311328588497569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G007082P03AtanDown * q11EdgeS002G007082P03AtanDown) = N3.frac (141572311328588497569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P03AtanDown ^ 2) = (q11EdgeS002G007082P03AtanDown * q11EdgeS002G007082P03AtanDown) := pow_two q11EdgeS002G007082P03AtanDown
  have hBridge8 : (q11EdgeS002G007082P03AtanDown ^ 2) = N3.frac (141572311328588497569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P03AtanDown ^ 2)) = N3.frac (-141572311328588497569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (141572311328588497569) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P03AtanH4 = N3.frac (206509974444307092924503) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_74c1fb6111782f4c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-141572311328588497569 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-141572311328588497569 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G007082P03AtanDown ^ 2)) * q11EdgeS002G007082P03AtanH5) = N3.frac (-141572311328588497569) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-141572311328588497569 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206509974444307092924503 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G007082P03AtanDown ^ 2)) * q11EdgeS002G007082P03AtanH5)) = N3.frac (206509974444307092924503) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206509974444307092924503 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206509974444307092924503 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G007082P03AtanDown ^ 2)) * q11EdgeS002G007082P03AtanH5)) = q11EdgeS002G007082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082P03AtanDown ^ 2) 4 1 q11EdgeS002G007082P03AtanH5 q11EdgeS002G007082P03AtanH4 q11EdgeS002G007082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b9a51fac6ec2ced0 : q11EdgeS002G007082P03AtanH3 = N3.frac (3902191970412343218774423344768309560851194055) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G007082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P03AtanH3_exact : hsum (-q11EdgeS002G007082P03AtanDown ^ 2) 3 3 = q11EdgeS002G007082P03AtanH3 := by
  have hBridge1 : q11EdgeS002G007082P03AtanDown = N3.frac (11898416337) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11898416337 : Int) * (11898416337 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (141572311328588497569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G007082P03AtanDown * q11EdgeS002G007082P03AtanDown) = N3.frac (141572311328588497569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P03AtanDown ^ 2) = (q11EdgeS002G007082P03AtanDown * q11EdgeS002G007082P03AtanDown) := pow_two q11EdgeS002G007082P03AtanDown
  have hBridge8 : (q11EdgeS002G007082P03AtanDown ^ 2) = N3.frac (141572311328588497569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P03AtanDown ^ 2)) = N3.frac (-141572311328588497569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (141572311328588497569) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P03AtanH3 = N3.frac (3902191970412343218774423344768309560851194055) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b9a51fac6ec2ced0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082P03AtanH4 = N3.frac (206509974444307092924503) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_74c1fb6111782f4c
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-141572311328588497569 : Int) * (206509974444307092924503 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-3248454932720922019409010173971723457337023 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082P03AtanDown ^ 2)) * q11EdgeS002G007082P03AtanH4) = N3.frac (-3248454932720922019409010173971723457337023) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-3248454932720922019409010173971723457337023 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3902191970412343218774423344768309560851194055 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G007082P03AtanDown ^ 2)) * q11EdgeS002G007082P03AtanH4)) = N3.frac (3902191970412343218774423344768309560851194055) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3902191970412343218774423344768309560851194055 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3902191970412343218774423344768309560851194055 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G007082P03AtanDown ^ 2)) * q11EdgeS002G007082P03AtanH4)) = q11EdgeS002G007082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082P03AtanDown ^ 2) 3 2 q11EdgeS002G007082P03AtanH4 q11EdgeS002G007082P03AtanH3 q11EdgeS002G007082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4e4e0dc8ac613ac4 : q11EdgeS002G007082P03AtanH2 = N3.frac (516216761660154143801386634123722627545140644111507004559683923535933) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G007082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P03AtanH2_exact : hsum (-q11EdgeS002G007082P03AtanDown ^ 2) 2 4 = q11EdgeS002G007082P03AtanH2 := by
  have hBridge1 : q11EdgeS002G007082P03AtanDown = N3.frac (11898416337) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11898416337 : Int) * (11898416337 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (141572311328588497569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G007082P03AtanDown * q11EdgeS002G007082P03AtanDown) = N3.frac (141572311328588497569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P03AtanDown ^ 2) = (q11EdgeS002G007082P03AtanDown * q11EdgeS002G007082P03AtanDown) := pow_two q11EdgeS002G007082P03AtanDown
  have hBridge8 : (q11EdgeS002G007082P03AtanDown ^ 2) = N3.frac (141572311328588497569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P03AtanDown ^ 2)) = N3.frac (-141572311328588497569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (141572311328588497569) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P03AtanH2 = N3.frac (516216761660154143801386634123722627545140644111507004559683923535933) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_4e4e0dc8ac613ac4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082P03AtanH3 = N3.frac (3902191970412343218774423344768309560851194055) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b9a51fac6ec2ced0
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-141572311328588497569 : Int) * (3902191970412343218774423344768309560851194055 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-552442336499134449190681260281052584474877204479803140312114752295 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082P03AtanDown ^ 2)) * q11EdgeS002G007082P03AtanH3) = N3.frac (-552442336499134449190681260281052584474877204479803140312114752295) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-552442336499134449190681260281052584474877204479803140312114752295 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (516216761660154143801386634123722627545140644111507004559683923535933 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G007082P03AtanDown ^ 2)) * q11EdgeS002G007082P03AtanH3)) = N3.frac (516216761660154143801386634123722627545140644111507004559683923535933) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (516216761660154143801386634123722627545140644111507004559683923535933 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (516216761660154143801386634123722627545140644111507004559683923535933 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G007082P03AtanDown ^ 2)) * q11EdgeS002G007082P03AtanH3)) = q11EdgeS002G007082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082P03AtanDown ^ 2) 2 3 q11EdgeS002G007082P03AtanH3 q11EdgeS002G007082P03AtanH2 q11EdgeS002G007082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6c07ba29db5b822a : q11EdgeS002G007082P03AtanH1 = N3.frac (48796932180264210124170374648104499758050508994026867049021332550538153528029214585174058729) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G007082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P03AtanH1_exact : hsum (-q11EdgeS002G007082P03AtanDown ^ 2) 1 5 = q11EdgeS002G007082P03AtanH1 := by
  have hBridge1 : q11EdgeS002G007082P03AtanDown = N3.frac (11898416337) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11898416337 : Int) * (11898416337 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (141572311328588497569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G007082P03AtanDown * q11EdgeS002G007082P03AtanDown) = N3.frac (141572311328588497569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P03AtanDown ^ 2) = (q11EdgeS002G007082P03AtanDown * q11EdgeS002G007082P03AtanDown) := pow_two q11EdgeS002G007082P03AtanDown
  have hBridge8 : (q11EdgeS002G007082P03AtanDown ^ 2) = N3.frac (141572311328588497569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P03AtanDown ^ 2)) = N3.frac (-141572311328588497569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (141572311328588497569) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P03AtanH1 = N3.frac (48796932180264210124170374648104499758050508994026867049021332550538153528029214585174058729) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_6c07ba29db5b822a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082P03AtanH2 = N3.frac (516216761660154143801386634123722627545140644111507004559683923535933) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_4e4e0dc8ac613ac4
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-141572311328588497569 : Int) * (516216761660154143801386634123722627545140644111507004559683923535933 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-73082000094787108888033243082054080750149742853241327303599004017215499175358302454646877 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082P03AtanDown ^ 2)) * q11EdgeS002G007082P03AtanH2) = N3.frac (-73082000094787108888033243082054080750149742853241327303599004017215499175358302454646877) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-73082000094787108888033243082054080750149742853241327303599004017215499175358302454646877 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (48796932180264210124170374648104499758050508994026867049021332550538153528029214585174058729 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G007082P03AtanDown ^ 2)) * q11EdgeS002G007082P03AtanH2)) = N3.frac (48796932180264210124170374648104499758050508994026867049021332550538153528029214585174058729) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (48796932180264210124170374648104499758050508994026867049021332550538153528029214585174058729 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (48796932180264210124170374648104499758050508994026867049021332550538153528029214585174058729 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G007082P03AtanDown ^ 2)) * q11EdgeS002G007082P03AtanH2)) = q11EdgeS002G007082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082P03AtanDown ^ 2) 1 4 q11EdgeS002G007082P03AtanH2 q11EdgeS002G007082P03AtanH1 q11EdgeS002G007082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_057375e564d08161 : q11EdgeS002G007082P03AtanH0 = N3.frac (923586663007921217280162896753284353626440202727543755985314822558079005053434050812953835062679314063604751694973) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G007082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P03AtanH0_exact : hsum (-q11EdgeS002G007082P03AtanDown ^ 2) 0 6 = q11EdgeS002G007082P03AtanH0 := by
  have hBridge1 : q11EdgeS002G007082P03AtanDown = N3.frac (11898416337) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11898416337 : Int) * (11898416337 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (141572311328588497569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G007082P03AtanDown * q11EdgeS002G007082P03AtanDown) = N3.frac (141572311328588497569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P03AtanDown ^ 2) = (q11EdgeS002G007082P03AtanDown * q11EdgeS002G007082P03AtanDown) := pow_two q11EdgeS002G007082P03AtanDown
  have hBridge8 : (q11EdgeS002G007082P03AtanDown ^ 2) = N3.frac (141572311328588497569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P03AtanDown ^ 2)) = N3.frac (-141572311328588497569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (141572311328588497569) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P03AtanH0 = N3.frac (923586663007921217280162896753284353626440202727543755985314822558079005053434050812953835062679314063604751694973) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_057375e564d08161
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082P03AtanH1 = N3.frac (48796932180264210124170374648104499758050508994026867049021332550538153528029214585174058729) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_6c07ba29db5b822a
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-141572311328588497569 : Int) * (48796932180264210124170374648104499758050508994026867049021332550538153528029214585174058729 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-2302764824834794482985933724943876046148885354072269842327570058779081007749181938174858060531899419705293243267 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082P03AtanDown ^ 2)) * q11EdgeS002G007082P03AtanH1) = N3.frac (-2302764824834794482985933724943876046148885354072269842327570058779081007749181938174858060531899419705293243267) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-2302764824834794482985933724943876046148885354072269842327570058779081007749181938174858060531899419705293243267 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (923586663007921217280162896753284353626440202727543755985314822558079005053434050812953835062679314063604751694973 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G007082P03AtanDown ^ 2)) * q11EdgeS002G007082P03AtanH1)) = N3.frac (923586663007921217280162896753284353626440202727543755985314822558079005053434050812953835062679314063604751694973) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (923586663007921217280162896753284353626440202727543755985314822558079005053434050812953835062679314063604751694973 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (923586663007921217280162896753284353626440202727543755985314822558079005053434050812953835062679314063604751694973 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G007082P03AtanDown ^ 2)) * q11EdgeS002G007082P03AtanH1)) = q11EdgeS002G007082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082P03AtanDown ^ 2) 0 5 q11EdgeS002G007082P03AtanH1 q11EdgeS002G007082P03AtanH0 q11EdgeS002G007082P03AtanH1_exact hBridge33
theorem q11EdgeS002G007082P03AtanP0_exact : (q11EdgeS002G007082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G007082P03AtanP0 := by
  have hBridge1 : q11EdgeS002G007082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G007082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ce4238b9ee1bb887 : q11EdgeS002G007082P03AtanP1 = N3.frac (141572311328588497569) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G007082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P03AtanP1_exact : (q11EdgeS002G007082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G007082P03AtanP1 := by
  have hBridge1 : q11EdgeS002G007082P03AtanP1 = N3.frac (141572311328588497569) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_ce4238b9ee1bb887
  have hBridge2 : q11EdgeS002G007082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G007082P03AtanDown = N3.frac (11898416337) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11898416337 : Int) * (11898416337 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (141572311328588497569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G007082P03AtanDown * q11EdgeS002G007082P03AtanDown) = N3.frac (141572311328588497569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P03AtanDown ^ 2) = (q11EdgeS002G007082P03AtanDown * q11EdgeS002G007082P03AtanDown) := pow_two q11EdgeS002G007082P03AtanDown
  have hBridge10 : (q11EdgeS002G007082P03AtanDown ^ 2) = N3.frac (141572311328588497569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (141572311328588497569 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (141572311328588497569 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P03AtanP0 * (q11EdgeS002G007082P03AtanDown ^ 2)) = N3.frac (141572311328588497569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (141572311328588497569 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (141572311328588497569 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082P03AtanP0 * (q11EdgeS002G007082P03AtanDown ^ 2)) = q11EdgeS002G007082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P03AtanDown ^ 2) 0 q11EdgeS002G007082P03AtanP0 q11EdgeS002G007082P03AtanP1 q11EdgeS002G007082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ea08bf480f9a1a73 : q11EdgeS002G007082P03AtanP2 = N3.frac (20042719334918787045692824652652718909761) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G007082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P03AtanP2_exact : (q11EdgeS002G007082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G007082P03AtanP2 := by
  have hBridge1 : q11EdgeS002G007082P03AtanP2 = N3.frac (20042719334918787045692824652652718909761) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_ea08bf480f9a1a73
  have hBridge2 : q11EdgeS002G007082P03AtanP1 = N3.frac (141572311328588497569) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_ce4238b9ee1bb887
  have hBridge3 : q11EdgeS002G007082P03AtanDown = N3.frac (11898416337) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11898416337 : Int) * (11898416337 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (141572311328588497569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G007082P03AtanDown * q11EdgeS002G007082P03AtanDown) = N3.frac (141572311328588497569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P03AtanDown ^ 2) = (q11EdgeS002G007082P03AtanDown * q11EdgeS002G007082P03AtanDown) := pow_two q11EdgeS002G007082P03AtanDown
  have hBridge10 : (q11EdgeS002G007082P03AtanDown ^ 2) = N3.frac (141572311328588497569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (141572311328588497569 : Int) * (141572311328588497569 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (20042719334918787045692824652652718909761 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P03AtanP1 * (q11EdgeS002G007082P03AtanDown ^ 2)) = N3.frac (20042719334918787045692824652652718909761) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20042719334918787045692824652652718909761 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (20042719334918787045692824652652718909761 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082P03AtanP1 * (q11EdgeS002G007082P03AtanDown ^ 2)) = q11EdgeS002G007082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P03AtanDown ^ 2) 1 q11EdgeS002G007082P03AtanP1 q11EdgeS002G007082P03AtanP2 q11EdgeS002G007082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b1415924e8bb0cf4 : q11EdgeS002G007082P03AtanP3 = N3.frac (2837494101554642712833706936169883101787186424552242678871009) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G007082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P03AtanP3_exact : (q11EdgeS002G007082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G007082P03AtanP3 := by
  have hBridge1 : q11EdgeS002G007082P03AtanP3 = N3.frac (2837494101554642712833706936169883101787186424552242678871009) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_b1415924e8bb0cf4
  have hBridge2 : q11EdgeS002G007082P03AtanP2 = N3.frac (20042719334918787045692824652652718909761) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_ea08bf480f9a1a73
  have hBridge3 : q11EdgeS002G007082P03AtanDown = N3.frac (11898416337) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11898416337 : Int) * (11898416337 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (141572311328588497569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G007082P03AtanDown * q11EdgeS002G007082P03AtanDown) = N3.frac (141572311328588497569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P03AtanDown ^ 2) = (q11EdgeS002G007082P03AtanDown * q11EdgeS002G007082P03AtanDown) := pow_two q11EdgeS002G007082P03AtanDown
  have hBridge10 : (q11EdgeS002G007082P03AtanDown ^ 2) = N3.frac (141572311328588497569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20042719334918787045692824652652718909761 : Int) * (141572311328588497569 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (2837494101554642712833706936169883101787186424552242678871009 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P03AtanP2 * (q11EdgeS002G007082P03AtanDown ^ 2)) = N3.frac (2837494101554642712833706936169883101787186424552242678871009) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2837494101554642712833706936169883101787186424552242678871009 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (2837494101554642712833706936169883101787186424552242678871009 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082P03AtanP2 * (q11EdgeS002G007082P03AtanDown ^ 2)) = q11EdgeS002G007082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P03AtanDown ^ 2) 2 q11EdgeS002G007082P03AtanP2 q11EdgeS002G007082P03AtanP3 q11EdgeS002G007082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2fc68b30da826c3a : q11EdgeS002G007082P03AtanP4 = N3.frac (401710598338327385325916805816921916016776284074301222299934010431503588461077121) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G007082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P03AtanP4_exact : (q11EdgeS002G007082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G007082P03AtanP4 := by
  have hBridge1 : q11EdgeS002G007082P03AtanP4 = N3.frac (401710598338327385325916805816921916016776284074301222299934010431503588461077121) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2fc68b30da826c3a
  have hBridge2 : q11EdgeS002G007082P03AtanP3 = N3.frac (2837494101554642712833706936169883101787186424552242678871009) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_b1415924e8bb0cf4
  have hBridge3 : q11EdgeS002G007082P03AtanDown = N3.frac (11898416337) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11898416337 : Int) * (11898416337 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (141572311328588497569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G007082P03AtanDown * q11EdgeS002G007082P03AtanDown) = N3.frac (141572311328588497569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P03AtanDown ^ 2) = (q11EdgeS002G007082P03AtanDown * q11EdgeS002G007082P03AtanDown) := pow_two q11EdgeS002G007082P03AtanDown
  have hBridge10 : (q11EdgeS002G007082P03AtanDown ^ 2) = N3.frac (141572311328588497569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2837494101554642712833706936169883101787186424552242678871009 : Int) * (141572311328588497569 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (401710598338327385325916805816921916016776284074301222299934010431503588461077121 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P03AtanP3 * (q11EdgeS002G007082P03AtanDown ^ 2)) = N3.frac (401710598338327385325916805816921916016776284074301222299934010431503588461077121) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (401710598338327385325916805816921916016776284074301222299934010431503588461077121 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (401710598338327385325916805816921916016776284074301222299934010431503588461077121 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082P03AtanP3 * (q11EdgeS002G007082P03AtanDown ^ 2)) = q11EdgeS002G007082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P03AtanDown ^ 2) 3 q11EdgeS002G007082P03AtanP3 q11EdgeS002G007082P03AtanP4 q11EdgeS002G007082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_87ed6be796d41e97 : q11EdgeS002G007082P03AtanP5 = N3.frac (56871097891947249780712553885931019177912825366532635933891773603361665398760159087254047024830018849) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G007082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P03AtanP5_exact : (q11EdgeS002G007082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G007082P03AtanP5 := by
  have hBridge1 : q11EdgeS002G007082P03AtanP5 = N3.frac (56871097891947249780712553885931019177912825366532635933891773603361665398760159087254047024830018849) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_87ed6be796d41e97
  have hBridge2 : q11EdgeS002G007082P03AtanP4 = N3.frac (401710598338327385325916805816921916016776284074301222299934010431503588461077121) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2fc68b30da826c3a
  have hBridge3 : q11EdgeS002G007082P03AtanDown = N3.frac (11898416337) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11898416337 : Int) * (11898416337 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (141572311328588497569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G007082P03AtanDown * q11EdgeS002G007082P03AtanDown) = N3.frac (141572311328588497569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P03AtanDown ^ 2) = (q11EdgeS002G007082P03AtanDown * q11EdgeS002G007082P03AtanDown) := pow_two q11EdgeS002G007082P03AtanDown
  have hBridge10 : (q11EdgeS002G007082P03AtanDown ^ 2) = N3.frac (141572311328588497569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (401710598338327385325916805816921916016776284074301222299934010431503588461077121 : Int) * (141572311328588497569 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (56871097891947249780712553885931019177912825366532635933891773603361665398760159087254047024830018849 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P03AtanP4 * (q11EdgeS002G007082P03AtanDown ^ 2)) = N3.frac (56871097891947249780712553885931019177912825366532635933891773603361665398760159087254047024830018849) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56871097891947249780712553885931019177912825366532635933891773603361665398760159087254047024830018849 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (56871097891947249780712553885931019177912825366532635933891773603361665398760159087254047024830018849 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082P03AtanP4 * (q11EdgeS002G007082P03AtanDown ^ 2)) = q11EdgeS002G007082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P03AtanDown ^ 2) 4 q11EdgeS002G007082P03AtanP4 q11EdgeS002G007082P03AtanP5 q11EdgeS002G007082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5e490da97d530cca : q11EdgeS002G007082P03AtanP6 = N3.frac (8051372776357389052964189389589187567237465042122748122527532189439467434688515217818500031264089840330260370202860678081) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS002G007082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P03AtanP6_exact : (q11EdgeS002G007082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G007082P03AtanP6 := by
  have hBridge1 : q11EdgeS002G007082P03AtanP6 = N3.frac (8051372776357389052964189389589187567237465042122748122527532189439467434688515217818500031264089840330260370202860678081) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_5e490da97d530cca
  have hBridge2 : q11EdgeS002G007082P03AtanP5 = N3.frac (56871097891947249780712553885931019177912825366532635933891773603361665398760159087254047024830018849) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_87ed6be796d41e97
  have hBridge3 : q11EdgeS002G007082P03AtanDown = N3.frac (11898416337) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11898416337 : Int) * (11898416337 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (141572311328588497569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G007082P03AtanDown * q11EdgeS002G007082P03AtanDown) = N3.frac (141572311328588497569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P03AtanDown ^ 2) = (q11EdgeS002G007082P03AtanDown * q11EdgeS002G007082P03AtanDown) := pow_two q11EdgeS002G007082P03AtanDown
  have hBridge10 : (q11EdgeS002G007082P03AtanDown ^ 2) = N3.frac (141572311328588497569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (56871097891947249780712553885931019177912825366532635933891773603361665398760159087254047024830018849 : Int) * (141572311328588497569 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (8051372776357389052964189389589187567237465042122748122527532189439467434688515217818500031264089840330260370202860678081 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P03AtanP5 * (q11EdgeS002G007082P03AtanDown ^ 2)) = N3.frac (8051372776357389052964189389589187567237465042122748122527532189439467434688515217818500031264089840330260370202860678081) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8051372776357389052964189389589187567237465042122748122527532189439467434688515217818500031264089840330260370202860678081 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (8051372776357389052964189389589187567237465042122748122527532189439467434688515217818500031264089840330260370202860678081 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082P03AtanP5 * (q11EdgeS002G007082P03AtanDown ^ 2)) = q11EdgeS002G007082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P03AtanDown ^ 2) 5 q11EdgeS002G007082P03AtanP5 q11EdgeS002G007082P03AtanP6 q11EdgeS002G007082P03AtanP5_exact hBridge19
def q11EdgeS002G007082P03AtanSeries : QI := ⟨((2698546124423221929652516662835515194717934719731654551940849027516105902123493551241910103124183499719838511266457267170215319953228061681590321647 : Rat) / (5005 * 2 ^ 481)), ((2698546124451716224368722269751809248558173490568209659874161295576135080343278809508443696639172719837053484231588838850887837048164370431605358097 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS002G007082P03AtanShifted : QI := ⟨((2698546124423221929652516662835515194717934719731654551940849027516105902123493551241910103124183499719838511266457267170215319953228061681590321647 : Rat) / (5005 * 2 ^ 481)), ((2698546124451716224368722269751809248558173490568209659874161295576135080343278809508443696639172719837053484231588838850887837048164370431605358097 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS002G007082P03AtanPositive : QI := ⟨((884758028931521632480440038514972125443300558788145830975525656648383564610088651056260735226560816681438584805967587380256104506990995776575308223224702659171571 : Rat) / (95462799072265625 * 2 ^ 481)), ((884758028932065118024119259131496048650028305984108795634950049445861496287340201045880628282341580105439063425036865045150625361894459335266947315341027630934797 : Rat) / (95462799072265625 * 2 ^ 481))⟩
def q11EdgeS002G007082P03AtanValue : QI := ⟨((1632158234373 : Rat) / 1099511627776), ((1632158234375 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_371550309c9ce580 : q11EdgeS002G007082P03AtanSeries.lo = N3.frac (2698546124423221929652516662835515194717934719731654551940849027516105902123493551241910103124183499719838511266457267170215319953228061681590321647) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G007082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3440e0f44ba399b7 : q11EdgeS002G007082P03AtanSeries.hi = N3.frac (2698546124451716224368722269751809248558173490568209659874161295576135080343278809508443696639172719837053484231588838850887837048164370431605358097) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G007082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P03AtanSeries_exact : atser q11EdgeS002G007082P03AtanRatio = q11EdgeS002G007082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G007082P03AtanRatio q11EdgeS002G007082P03AtanDown q11EdgeS002G007082P03AtanUp q11EdgeS002G007082P03AtanH0 q11EdgeS002G007082P03AtanP6 q11EdgeS002G007082P03AtanSeries
    q11EdgeS002G007082P03AtanDown_exact q11EdgeS002G007082P03AtanUp_exact q11EdgeS002G007082P03AtanH0_exact q11EdgeS002G007082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P03AtanDown = N3.frac (11898416337) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G007082P03AtanUp = N3.frac (95187330697) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G007082P03AtanH0 = N3.frac (923586663007921217280162896753284353626440202727543755985314822558079005053434050812953835062679314063604751694973) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_057375e564d08161
  have hBridge7 : q11EdgeS002G007082P03AtanP6 = N3.frac (8051372776357389052964189389589187567237465042122748122527532189439467434688515217818500031264089840330260370202860678081) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_5e490da97d530cca
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (11898416337 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11898416337 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G007082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (11898416337 : Int) * (923586663007921217280162896753284353626440202727543755985314822558079005053434050812953835062679314063604751694973 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (10989218639768763372095216916750522811595321303286998586098011416813303365064485268144938042336586969446348634678295183973901 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G007082P03AtanDown * q11EdgeS002G007082P03AtanH0) = N3.frac (10989218639768763372095216916750522811595321303286998586098011416813303365064485268144938042336586969446348634678295183973901) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11898416337 : Int) * (8051372776357389052964189389589187567237465042122748122527532189439467434688515217818500031264089840330260370202860678081 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (95798585377487805258454069309050047068575540015659699420417666735119938197477309973964754272827657317621291464285385496213868209297 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G007082P03AtanDown * q11EdgeS002G007082P03AtanP6) = N3.frac (95798585377487805258454069309050047068575540015659699420417666735119938197477309973964754272827657317621291464285385496213868209297) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (95798585377487805258454069309050047068575540015659699420417666735119938197477309973964754272827657317621291464285385496213868209297 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (95798585377487805258454069309050047068575540015659699420417666735119938197477309973964754272827657317621291464285385496213868209297 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G007082P03AtanDown * q11EdgeS002G007082P03AtanP6) / (13 : Rat)) = N3.frac (95798585377487805258454069309050047068575540015659699420417666735119938197477309973964754272827657317621291464285385496213868209297) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((10989218639768763372095216916750522811595321303286998586098011416813303365064485268144938042336586969446348634678295183973901 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (95798585377487805258454069309050047068575540015659699420417666735119938197477309973964754272827657317621291464285385496213868209297 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (2698546124423221929652516662835515194717934719731654551940849027516105902123493551241910103124183499719838511266457267170215319953228061681590321647 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G007082P03AtanDown * q11EdgeS002G007082P03AtanH0) - ((q11EdgeS002G007082P03AtanDown * q11EdgeS002G007082P03AtanP6) / (13 : Rat))) = N3.frac (2698546124423221929652516662835515194717934719731654551940849027516105902123493551241910103124183499719838511266457267170215319953228061681590321647) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((10989218639768763372095216916750522811595321303286998586098011416813303365064485268144938042336586969446348634678295183973901 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (95798585377487805258454069309050047068575540015659699420417666735119938197477309973964754272827657317621291464285385496213868209297 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (2698546124423295694563257328445564204351302688267897355106661085484659623726879593594322160652863452580628588562591835564642819700060146360111480337 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G007082P03AtanDown * q11EdgeS002G007082P03AtanH0) + ((q11EdgeS002G007082P03AtanDown * q11EdgeS002G007082P03AtanP6) / (13 : Rat))) = N3.frac (2698546124423295694563257328445564204351302688267897355106661085484659623726879593594322160652863452580628588562591835564642819700060146360111480337) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((95187330697 : Int) * 137438953472 - (11898416337 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS002G007082P03AtanUp - q11EdgeS002G007082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((2698546124423295694563257328445564204351302688267897355106661085484659623726879593594322160652863452580628588562591835564642819700060146360111480337 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 481 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (2698546124451716224368722269751809248558173490568209659874161295576135080343278809508443696639172719837053484231588838850887837048164370431605358097 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G007082P03AtanDown * q11EdgeS002G007082P03AtanH0) + ((q11EdgeS002G007082P03AtanDown * q11EdgeS002G007082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G007082P03AtanUp - q11EdgeS002G007082P03AtanDown)) = N3.frac (2698546124451716224368722269751809248558173490568209659874161295576135080343278809508443696639172719837053484231588838850887837048164370431605358097) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G007082P03AtanSeries.lo = N3.frac (2698546124423221929652516662835515194717934719731654551940849027516105902123493551241910103124183499719838511266457267170215319953228061681590321647) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_371550309c9ce580
  have hBridge52 : q11EdgeS002G007082P03AtanSeries.hi = N3.frac (2698546124451716224368722269751809248558173490568209659874161295576135080343278809508443696639172719837053484231588838850887837048164370431605358097) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3440e0f44ba399b7
  have hInt53 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (2698546124423221929652516662835515194717934719731654551940849027516105902123493551241910103124183499719838511266457267170215319953228061681590321647 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (2698546124423221929652516662835515194717934719731654551940849027516105902123493551241910103124183499719838511266457267170215319953228061681590321647 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G007082P03AtanDown * q11EdgeS002G007082P03AtanH0) - ((q11EdgeS002G007082P03AtanDown * q11EdgeS002G007082P03AtanP6) / (13 : Rat))) = q11EdgeS002G007082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (2698546124451716224368722269751809248558173490568209659874161295576135080343278809508443696639172719837053484231588838850887837048164370431605358097 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (2698546124451716224368722269751809248558173490568209659874161295576135080343278809508443696639172719837053484231588838850887837048164370431605358097 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G007082P03AtanDown * q11EdgeS002G007082P03AtanH0) + ((q11EdgeS002G007082P03AtanDown * q11EdgeS002G007082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G007082P03AtanUp - q11EdgeS002G007082P03AtanDown)) = q11EdgeS002G007082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f67317ece9af3346 : q11EdgeS002G007082P03AtanShifted.lo = N3.frac (2698546124423221929652516662835515194717934719731654551940849027516105902123493551241910103124183499719838511266457267170215319953228061681590321647) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G007082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_09f7f299b80d3a94 : q11EdgeS002G007082P03AtanShifted.hi = N3.frac (2698546124451716224368722269751809248558173490568209659874161295576135080343278809508443696639172719837053484231588838850887837048164370431605358097) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G007082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P03AtanShifted_exact : atanS q11EdgeS002G007082P03AtanReduced = q11EdgeS002G007082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G007082P03AtanReduced q11EdgeS002G007082P03AtanRatio q11EdgeS002G007082P03AtanIndex q11EdgeS002G007082P03AtanSeries q11EdgeS002G007082P03AtanShifted
    q11EdgeS002G007082P03AtanIndex_exact q11EdgeS002G007082P03AtanRatio_exact q11EdgeS002G007082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P03AtanSeries.lo = N3.frac (2698546124423221929652516662835515194717934719731654551940849027516105902123493551241910103124183499719838511266457267170215319953228061681590321647) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_371550309c9ce580
  have hBridge5 : q11EdgeS002G007082P03AtanSeries.hi = N3.frac (2698546124451716224368722269751809248558173490568209659874161295576135080343278809508443696639172719837053484231588838850887837048164370431605358097) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3440e0f44ba399b7
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (2698546124423221929652516662835515194717934719731654551940849027516105902123493551241910103124183499719838511266457267170215319953228061681590321647 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (2698546124423221929652516662835515194717934719731654551940849027516105902123493551241910103124183499719838511266457267170215319953228061681590321647 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G007082P03AtanSeries.lo) = N3.frac (2698546124423221929652516662835515194717934719731654551940849027516105902123493551241910103124183499719838511266457267170215319953228061681590321647) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (2698546124451716224368722269751809248558173490568209659874161295576135080343278809508443696639172719837053484231588838850887837048164370431605358097 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (2698546124451716224368722269751809248558173490568209659874161295576135080343278809508443696639172719837053484231588838850887837048164370431605358097 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G007082P03AtanSeries.hi) = N3.frac (2698546124451716224368722269751809248558173490568209659874161295576135080343278809508443696639172719837053484231588838850887837048164370431605358097) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G007082P03AtanShifted.lo = N3.frac (2698546124423221929652516662835515194717934719731654551940849027516105902123493551241910103124183499719838511266457267170215319953228061681590321647) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f67317ece9af3346
  have hBridge17 : q11EdgeS002G007082P03AtanShifted.hi = N3.frac (2698546124451716224368722269751809248558173490568209659874161295576135080343278809508443696639172719837053484231588838850887837048164370431605358097) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_09f7f299b80d3a94
  have hInt18 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (2698546124423221929652516662835515194717934719731654551940849027516105902123493551241910103124183499719838511266457267170215319953228061681590321647 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (2698546124423221929652516662835515194717934719731654551940849027516105902123493551241910103124183499719838511266457267170215319953228061681590321647 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G007082P03AtanSeries.lo) = q11EdgeS002G007082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (2698546124451716224368722269751809248558173490568209659874161295576135080343278809508443696639172719837053484231588838850887837048164370431605358097 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (2698546124451716224368722269751809248558173490568209659874161295576135080343278809508443696639172719837053484231588838850887837048164370431605358097 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G007082P03AtanSeries.hi) = q11EdgeS002G007082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G007082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_62418b7cdfdc5b4a : q11EdgeS002G007082P03AtanPositive.lo = N3.frac (884758028931521632480440038514972125443300558788145830975525656648383564610088651056260735226560816681438584805967587380256104506990995776575308223224702659171571) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G007082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_41a7daf124854a7e : q11EdgeS002G007082P03AtanPositive.hi = N3.frac (884758028932065118024119259131496048650028305984108795634950049445861496287340201045880628282341580105439063425036865045150625361894459335266947315341027630934797) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G007082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P03AtanPositive_exact : atanP q11EdgeS002G007082P03AtanMagnitude = q11EdgeS002G007082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G007082P03AtanMagnitude q11EdgeS002G007082P03AtanReduced q11EdgeS002G007082P03AtanShifted q11EdgeS002G007082P03AtanPositive
    q11EdgeS002G007082P03AtanReduced_exact q11EdgeS002G007082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P03AtanMagnitude = N3.frac (555593127550829398431) (48099015443750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (48099015443750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48099015443749999999 rfl
  have hInt7 : (1 : Int) * 48099015443750000000 < (555593127550829398431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 507494112107079398430 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G007082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G007082P03AtanShifted.lo = N3.frac (2698546124423221929652516662835515194717934719731654551940849027516105902123493551241910103124183499719838511266457267170215319953228061681590321647) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f67317ece9af3346
  have hBridge24 : q11EdgeS002G007082P03AtanShifted.hi = N3.frac (2698546124451716224368722269751809248558173490568209659874161295576135080343278809508443696639172719837053484231588838850887837048164370431605358097) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_09f7f299b80d3a94
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (2698546124451716224368722269751809248558173490568209659874161295576135080343278809508443696639172719837053484231588838850887837048164370431605358097 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (884758028931521632480440038514972125443300558788145830975525656648383564610088651056260735226560816681438584805967587380256104506990995776575308223224702659171571 : Int) * 100000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G007082P03AtanShifted.hi) = N3.frac (884758028931521632480440038514972125443300558788145830975525656648383564610088651056260735226560816681438584805967587380256104506990995776575308223224702659171571) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (2698546124423221929652516662835515194717934719731654551940849027516105902123493551241910103124183499719838511266457267170215319953228061681590321647 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (884758028932065118024119259131496048650028305984108795634950049445861496287340201045880628282341580105439063425036865045150625361894459335266947315341027630934797 : Int) * 200000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G007082P03AtanShifted.lo) = N3.frac (884758028932065118024119259131496048650028305984108795634950049445861496287340201045880628282341580105439063425036865045150625361894459335266947315341027630934797) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G007082P03AtanPositive.lo = N3.frac (884758028931521632480440038514972125443300558788145830975525656648383564610088651056260735226560816681438584805967587380256104506990995776575308223224702659171571) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_62418b7cdfdc5b4a
  have hBridge46 : q11EdgeS002G007082P03AtanPositive.hi = N3.frac (884758028932065118024119259131496048650028305984108795634950049445861496287340201045880628282341580105439063425036865045150625361894459335266947315341027630934797) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_41a7daf124854a7e
  have hInt47 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (884758028931521632480440038514972125443300558788145830975525656648383564610088651056260735226560816681438584805967587380256104506990995776575308223224702659171571 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (884758028931521632480440038514972125443300558788145830975525656648383564610088651056260735226560816681438584805967587380256104506990995776575308223224702659171571 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G007082P03AtanShifted.hi) = q11EdgeS002G007082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (884758028932065118024119259131496048650028305984108795634950049445861496287340201045880628282341580105439063425036865045150625361894459335266947315341027630934797 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (884758028932065118024119259131496048650028305984108795634950049445861496287340201045880628282341580105439063425036865045150625361894459335266947315341027630934797 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G007082P03AtanShifted.lo) = q11EdgeS002G007082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G007082P03AtanValue_exact : atanI q11EdgeS002G007082P03AtanArgument = q11EdgeS002G007082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G007082P03AtanArgument q11EdgeS002G007082P03AtanMagnitude q11EdgeS002G007082P03AtanPositive q11EdgeS002G007082P03AtanValue
    q11EdgeS002G007082P03AtanMagnitude_exact q11EdgeS002G007082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P03AtanArgument = N3.frac (555593127550829398431) (48099015443750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (48099015443750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48099015443749999999 rfl
  have hInt7 : (0 : Int) * 48099015443750000000 ≤ (555593127550829398431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 555593127550829398431 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G007082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G007082P03AtanPositive.lo = N3.frac (884758028931521632480440038514972125443300558788145830975525656648383564610088651056260735226560816681438584805967587380256104506990995776575308223224702659171571) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_62418b7cdfdc5b4a
  have hBridge10 : q11EdgeS002G007082P03AtanPositive.hi = N3.frac (884758028932065118024119259131496048650028305984108795634950049445861496287340201045880628282341580105439063425036865045150625361894459335266947315341027630934797) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_41a7daf124854a7e
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1632158234373 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) ≤ (884758028931521632480440038514972125443300558788145830975525656648383564610088651056260735226560816681438584805967587380256104506990995776575308223224702659171571 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 253369437126804061577590501813268371892379944023521132295848804959261729733593563345131986997451278398095900885409808536393201855376136209501588599329765873156096 rfl
  have hInt13 : (884758028931521632480440038514972125443300558788145830975525656648383564610088651056260735226560816681438584805967587380256104506990995776575308223224702659171571 : Int) * 1099511627776 < ((1632158234373 : Int)+1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 342652272099100064325153567672006795964665561654204873641730562980686754793724511022472537456008549622188133472143297679721495344439151111893611400670234126843903 rfl
  have hBridge14 : (rdn q11EdgeS002G007082P03AtanPositive.lo) = N3.frac (1632158234373) 1099511627776 := root129_rdn_cert (1632158234373 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1632158234375 : Int)-1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) < (884758028932065118024119259131496048650028305984108795634950049445861496287340201045880628282341580105439063425036865045150625361894459335266947315341027630934797 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 254916402704364143736083520202840277933993366840270710313640402911878844112280006250073421454720962633757985968551578838764833412902659902441667045711621990121471 rfl
  have hInt17 : (884758028932065118024119259131496048650028305984108795634950049445861496287340201045880628282341580105439063425036865045150625361894459335266947315341027630934797 : Int) * 1099511627776 ≤ (1632158234375 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 341105306521539982166660549282434889923052138837455295623938965028069640415038068117531102998738865386526048389001527377349863786912627418953532954288378009878528 rfl
  have hBridge18 : (rup q11EdgeS002G007082P03AtanPositive.hi) = N3.frac (1632158234375) 1099511627776 := root129_rup_cert (1632158234375 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G007082P03AtanValue.lo = N3.frac (1632158234373) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G007082P03AtanValue.hi = N3.frac (1632158234375) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1632158234373 : Int) * 1099511627776 = (1632158234373 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G007082P03AtanPositive.lo) = q11EdgeS002G007082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1632158234375 : Int) * 1099511627776 = (1632158234375 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G007082P03AtanPositive.hi) = q11EdgeS002G007082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G007082P03 : EV := ⟨⟨((-288820511071 : Rat) / 549755813888), ((-577641022135 : Rat) / 1099511627776)⟩, ⟨((315921481411 : Rat) / 549755813888), ((1263685925651 : Rat) / 2199023255552)⟩, ⟨((1632158234373 : Rat) / 1099511627776), ((1632158234375 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G007082P03AtU_exact : edge q11EdgeS002G007082P03U q11EdgeS002G007082Y = q11EdgeS002G007082P03 := by
  refine q11Edge082_exact q11EdgeS002G007082P03U q11EdgeS002G007082Y q11EdgeS002G007082P03LogArgument q11EdgeS002G007082P03AtanArgument q11EdgeS002G007082P03LogValue q11EdgeS002G007082P03AtanValue q11EdgeS002G007082P03
    q11EdgeS002G007082P03LogArgument_exact q11EdgeS002G007082P03AtanArgument_exact q11EdgeS002G007082P03LogValue_exact q11EdgeS002G007082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P03U = N3.frac (555593127550829398431) (313911729165596751250) := rfl
  have hBridge5 : q11EdgeS002G007082Y = N3.frac (38479212355000000) (251129383332477401) := rfl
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
  have hInt17 : 0 < (313911729165596751250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 313911729165596751249 rfl
  have hInt18 : (0 : Int) * 313911729165596751250 ≤ (555593127550829398431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 555593127550829398431 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G007082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251129383332477401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251129383332477400 rfl
  have hInt22 : (0 : Int) * 251129383332477401 ≤ (38479212355000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38479212355000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G007082P03LogValue.lo = N3.frac (315921481411) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G007082P03LogValue.hi = N3.frac (1263685925651) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (315921481411 : Int) * (549755813888 : Int) = (315921481411 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P03LogValue.lo) = N3.frac (315921481411) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1263685925651 : Int) * (2199023255552 : Int) = (1263685925651 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P03LogValue.hi) = N3.frac (1263685925651) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G007082P03AtanValue.lo = N3.frac (1632158234373) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G007082P03AtanValue.hi = N3.frac (1632158234375) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((315921481411 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-233834332477 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P03LogValue.lo) - (1 : Rat)) = N3.frac (-233834332477) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313911729165596751250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172574798156422069112652431360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (555593127550829398431 : Int) * (-233834332477 : Int) * (172574798156422069112652431360000 : Int) = (-129916748109656910269820356143587 : Int) * 313911729165596751250 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G007082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P03LogValue.lo) - (1 : Rat))) = N3.frac (-129916748109656910269820356143587) (172574798156422069112652431360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4314369953910551727816310784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (38479212355000000 : Int) * (1632158234373 : Int) * (4314369953910551727816310784 : Int) = (981315051521883238725234375 : Int) * 251129383332477401 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G007082Y * q11EdgeS002G007082P03AtanValue.lo) = N3.frac (981315051521883238725234375) (4314369953910551727816310784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172574798156422069112652431360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4314369953910551727816310784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172574798156422069112652431360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-129916748109656910269820356143587 : Int) * 4314369953910551727816310784 + (981315051521883238725234375 : Int) * 172574798156422069112652431360000) * (172574798156422069112652431360000 : Int) = (-90664146048781580720810981143587 : Int) * 172574798156422069112652431360000 * 4314369953910551727816310784 := rfl
  have hBridge57 : ((q11EdgeS002G007082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082P03AtanValue.lo)) = N3.frac (-90664146048781580720810981143587) (172574798156422069112652431360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1263685925651 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-935337329901 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P03LogValue.hi) - (1 : Rat)) = N3.frac (-935337329901) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313911729165596751250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (690299192625688276450609725440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (555593127550829398431 : Int) * (-935337329901 : Int) * (690299192625688276450609725440000 : Int) = (-519666992434738489186425618785331 : Int) * 313911729165596751250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G007082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P03LogValue.hi) - (1 : Rat))) = N3.frac (-519666992434738489186425618785331) (690299192625688276450609725440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4314369953910551727816310784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (38479212355000000 : Int) * (1632158234375 : Int) * (4314369953910551727816310784 : Int) = (981315051523085714111328125 : Int) * 251129383332477401 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G007082Y * q11EdgeS002G007082P03AtanValue.hi) = N3.frac (981315051523085714111328125) (4314369953910551727816310784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (690299192625688276450609725440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4314369953910551727816310784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (690299192625688276450609725440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-519666992434738489186425618785331 : Int) * 4314369953910551727816310784 + (981315051523085714111328125 : Int) * 690299192625688276450609725440000) * (690299192625688276450609725440000 : Int) = (-362656584191044774928613118785331 : Int) * 690299192625688276450609725440000 * 4314369953910551727816310784 := rfl
  have hBridge77 : ((q11EdgeS002G007082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082P03AtanValue.hi)) = N3.frac (-362656584191044774928613118785331) (690299192625688276450609725440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172574798156422069112652431360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-577641022142 : Int) * 172574798156422069112652431360000 ≤ (-90664146048781580720810981143587 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8146683973896119570910819647488 rfl
  have hInt80 : (-90664146048781580720810981143587 : Int) * 1099511627776 < ((-577641022142 : Int)+1) * 172574798156422069112652431360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 164428114182525949541741611712511 rfl
  have hBridge81 : (rdn ((q11EdgeS002G007082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082P03AtanValue.lo))) = N3.frac (-577641022142) 1099511627776 := root129_rdn_cert (-577641022142 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (690299192625688276450609725440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-577641022135 : Int)-1) * 690299192625688276450609725440000 < (-362656584191044774928613118785331 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 378501015583375489776590618886143 rfl
  have hInt84 : (-362656584191044774928613118785331 : Int) * 1099511627776 ≤ (-577641022135 : Int) * 690299192625688276450609725440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 311798177042312786674019106553856 rfl
  have hBridge85 : (rup ((q11EdgeS002G007082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082P03AtanValue.hi))) = N3.frac (-577641022135) 1099511627776 := root129_rup_cert (-577641022135 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G007082P03.g.lo = N3.frac (-288820511071) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-577641022142 : Int) * 549755813888 = (-288820511071 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G007082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082P03AtanValue.lo))) = q11EdgeS002G007082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G007082P03.g.hi = N3.frac (-577641022135) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-577641022135 : Int) * 1099511627776 = (-577641022135 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G007082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082P03AtanValue.hi))) = q11EdgeS002G007082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G007082P03.l.lo = N3.frac (315921481411) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (315921481411 : Int) * 549755813888 = (315921481411 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P03LogValue.lo) = q11EdgeS002G007082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G007082P03.l.hi = N3.frac (1263685925651) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1263685925651 : Int) * 2199023255552 = (1263685925651 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P03LogValue.hi) = q11EdgeS002G007082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G007082P03.a.lo = N3.frac (1632158234373) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1632158234373 : Int) * 1099511627776 = (1632158234373 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G007082P03AtanValue.lo = q11EdgeS002G007082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G007082P03.a.hi = N3.frac (1632158234375) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1632158234375 : Int) * 1099511627776 = (1632158234375 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G007082P03AtanValue.hi = q11EdgeS002G007082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G007082P03_exact : edge (q11EdgeS002G007082X - pinnedEdge 3) q11EdgeS002G007082Y = q11EdgeS002G007082P03 := by
  rw [q11EdgeS002G007082P03U_exact]
  exact q11EdgeS002G007082P03AtU_exact

end Li2Lean.P0.Q11Data
end
