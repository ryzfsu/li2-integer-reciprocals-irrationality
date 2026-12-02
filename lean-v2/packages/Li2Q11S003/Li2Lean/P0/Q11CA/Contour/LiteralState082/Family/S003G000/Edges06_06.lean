/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G000.Coordinates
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
def q11EdgeS003G000082P06U : Rat := ((6982594490013814007049 : Rat) / 5042953842797936005000)
def q11EdgeS003G000082P06LogArgument : Rat := ((49882897047054556338113027946810749821688401 : Rat) / 25431383460590469848806464288075360025000000)
def q11EdgeS003G000082P06AtanArgument : Rat := ((6982594490013814007049 : Rat) / 1061259268550000000000)
theorem q11EdgeS003G000082P06U_exact : q11EdgeS003G000082X - pinnedEdge 6 = q11EdgeS003G000082P06U := by
  have hBridge1 : q11EdgeS003G000082X = N3.frac (12025548332811750012049) (5042953842797936005000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025548332811750012049 : Int) * 32 - (32 : Int) * 5042953842797936005000) * (5042953842797936005000 : Int) = (6982594490013814007049 : Int) * 5042953842797936005000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G000082X - pinnedEdge 6) = N3.frac (6982594490013814007049) (5042953842797936005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G000082P06U = N3.frac (6982594490013814007049) (5042953842797936005000) := rfl
  have hInt9 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6982594490013814007049 : Int) * 5042953842797936005000 = (6982594490013814007049 : Int) * 5042953842797936005000 := rfl
  have hBridge12 : (q11EdgeS003G000082X - pinnedEdge 6) = q11EdgeS003G000082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G000082P06LogArgument_exact : q11EdgeS003G000082P06U ^ 2 + q11EdgeS003G000082Y ^ 2 = q11EdgeS003G000082P06LogArgument := by
  have hBridge1 : q11EdgeS003G000082P06U = N3.frac (6982594490013814007049) (5042953842797936005000) := rfl
  have hInt2 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6982594490013814007049 : Int) * (6982594490013814007049 : Int) * (25431383460590469848806464288075360025000000 : Int) = (48756625811971275319010527946810749821688401 : Int) * 5042953842797936005000 * 5042953842797936005000 := rfl
  have hBridge6 : (q11EdgeS003G000082P06U * q11EdgeS003G000082P06U) = N3.frac (48756625811971275319010527946810749821688401) (25431383460590469848806464288075360025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P06U ^ 2) = (q11EdgeS003G000082P06U * q11EdgeS003G000082P06U) := pow_two q11EdgeS003G000082P06U
  have hBridge8 : (q11EdgeS003G000082P06U ^ 2) = N3.frac (48756625811971275319010527946810749821688401) (25431383460590469848806464288075360025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082Y = N3.frac (212251853710000000) (1008590768559587201) := rfl
  have hInt10 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1017255338423618793952258571523014401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (212251853710000000 : Int) * (212251853710000000 : Int) * (1017255338423618793952258571523014401 : Int) = (45050849403331240764100000000000000 : Int) * 1008590768559587201 * 1008590768559587201 := rfl
  have hBridge14 : (q11EdgeS003G000082Y * q11EdgeS003G000082Y) = N3.frac (45050849403331240764100000000000000) (1017255338423618793952258571523014401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G000082Y ^ 2) = (q11EdgeS003G000082Y * q11EdgeS003G000082Y) := pow_two q11EdgeS003G000082Y
  have hBridge16 : (q11EdgeS003G000082Y ^ 2) = N3.frac (45050849403331240764100000000000000) (1017255338423618793952258571523014401) := hBridge15.trans hBridge14
  have hInt17 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1017255338423618793952258571523014401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((48756625811971275319010527946810749821688401 : Int) * 1017255338423618793952258571523014401 + (45050849403331240764100000000000000 : Int) * 25431383460590469848806464288075360025000000) * (25431383460590469848806464288075360025000000 : Int) = (49882897047054556338113027946810749821688401 : Int) * 25431383460590469848806464288075360025000000 * 1017255338423618793952258571523014401 := rfl
  have hBridge21 : ((q11EdgeS003G000082P06U ^ 2) + (q11EdgeS003G000082Y ^ 2)) = N3.frac (49882897047054556338113027946810749821688401) (25431383460590469848806464288075360025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G000082P06LogArgument = N3.frac (49882897047054556338113027946810749821688401) (25431383460590469848806464288075360025000000) := rfl
  have hInt23 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49882897047054556338113027946810749821688401 : Int) * 25431383460590469848806464288075360025000000 = (49882897047054556338113027946810749821688401 : Int) * 25431383460590469848806464288075360025000000 := rfl
  have hBridge26 : ((q11EdgeS003G000082P06U ^ 2) + (q11EdgeS003G000082Y ^ 2)) = q11EdgeS003G000082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G000082P06AtanArgument_exact : q11EdgeS003G000082P06U / q11EdgeS003G000082Y = q11EdgeS003G000082P06AtanArgument := by
  have hBridge1 : q11EdgeS003G000082P06U = N3.frac (6982594490013814007049) (5042953842797936005000) := rfl
  have hBridge2 : q11EdgeS003G000082Y = N3.frac (212251853710000000) (1008590768559587201) := rfl
  have hInt3 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (212251853710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6982594490013814007049 : Int) * 1008590768559587201 * (1061259268550000000000 : Int) = (6982594490013814007049 : Int) * 5042953842797936005000 * (212251853710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G000082P06U / q11EdgeS003G000082Y) = N3.frac (6982594490013814007049) (1061259268550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G000082P06AtanArgument = N3.frac (6982594490013814007049) (1061259268550000000000) := rfl
  have hInt10 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6982594490013814007049 : Int) * 1061259268550000000000 = (6982594490013814007049 : Int) * 1061259268550000000000 := rfl
  have hBridge13 : (q11EdgeS003G000082P06U / q11EdgeS003G000082Y) = q11EdgeS003G000082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G000082P06LogK : Int := 1
def q11EdgeS003G000082P06LogDown : Rat := ((539164782515 : Rat) / 549755813888)
def q11EdgeS003G000082P06LogUp : Rat := ((1078329565031 : Rat) / 1099511627776)
def q11EdgeS003G000082P06LogY : Rat := ((-10591031373 : Rat) / 1088920596403)
theorem q11EdgeS003G000082P06LogK_exact : logRed q11EdgeS003G000082P06LogArgument = q11EdgeS003G000082P06LogK := by
  have hBridge1 : q11EdgeS003G000082P06LogArgument = N3.frac (49882897047054556338113027946810749821688401) (25431383460590469848806464288075360025000000) := rfl
  have hInt2 : (25431383460590469848806464288075360025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5648761958248578095044476091326097943871601 : Int) * 49882897047054556338113027946810749821688401 + (-11079877413797989886281937388123106587292503 : Int) * 25431383460590469848806464288075360025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G000082P06LogArgument.num = (49882897047054556338113027946810749821688401 : Int) ∧ q11EdgeS003G000082P06LogArgument.den = (25431383460590469848806464288075360025000000 : Nat) := N3.canonical hInt2 (5648761958248578095044476091326097943871601) (-11079877413797989886281937388123106587292503) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 49882897047054556338113027946810749821688401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (49882897047054556338113027946810749821688401 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 49882897047054556338113027946810749821688401 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25431383460590469848806464288075360025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25431383460590469848806464288075360025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25431383460590469848806464288075360025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50862766921180939697612928576150720050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49882897047054556338113027946810749821688401 : Int) * 1 * (50862766921180939697612928576150720050000000 : Int) = (49882897047054556338113027946810749821688401 : Int) * 25431383460590469848806464288075360025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G000082P06LogArgument / pow2z (1 : Int)) = N3.frac (49882897047054556338113027946810749821688401) (50862766921180939697612928576150720050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50862766921180939697612928576150720050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50862766921180939697612928576150720049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (49882897047054556338113027946810749821688401 : Int) * 3 ≤ (4 : Int) * 50862766921180939697612928576150720050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53802376543560089776112630464170630734934797 rfl
  have hBridge42 : (q11EdgeS003G000082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50862766921180939697612928576150720050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50862766921180939697612928576150720049999999 rfl
  have hInt45 : (2 : Int) * 50862766921180939697612928576150720050000000 ≤ (49882897047054556338113027946810749821688401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47923157298801789619113226688130809365065203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G000082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G000082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G000082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 49882897047054556338113027946810749821688401 : Int) - (Nat.log2 25431383460590469848806464288075360025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G000082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G000082P06LogDown_exact : rdn (q11EdgeS003G000082P06LogArgument / pow2z q11EdgeS003G000082P06LogK) = q11EdgeS003G000082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G000082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G000082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G000082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P06LogArgument = N3.frac (49882897047054556338113027946810749821688401) (25431383460590469848806464288075360025000000) := rfl
  have hInt10 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50862766921180939697612928576150720050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49882897047054556338113027946810749821688401 : Int) * 1 * (50862766921180939697612928576150720050000000 : Int) = (49882897047054556338113027946810749821688401 : Int) * 25431383460590469848806464288075360025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P06LogArgument / pow2z q11EdgeS003G000082P06LogK) = N3.frac (49882897047054556338113027946810749821688401) (50862766921180939697612928576150720050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50862766921180939697612928576150720050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1078329565030 : Int) * 50862766921180939697612928576150720050000000 ≤ (49882897047054556338113027946810749821688401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50263907542544185245003501021915680668626176 rfl
  have hInt18 : (49882897047054556338113027946810749821688401 : Int) * 1099511627776 < ((1078329565030 : Int)+1) * 50862766921180939697612928576150720050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 598859378636754452609427554235039381373823 rfl
  have hBridge19 : (rdn (q11EdgeS003G000082P06LogArgument / pow2z q11EdgeS003G000082P06LogK)) = N3.frac (1078329565030) 1099511627776 := root129_rdn_cert (1078329565030 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G000082P06LogDown = N3.frac (539164782515) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1078329565030 : Int) * 549755813888 = (539164782515 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G000082P06LogArgument / pow2z q11EdgeS003G000082P06LogK)) = q11EdgeS003G000082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G000082P06LogUp_exact : rup (q11EdgeS003G000082P06LogArgument / pow2z q11EdgeS003G000082P06LogK) = q11EdgeS003G000082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G000082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G000082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G000082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P06LogArgument = N3.frac (49882897047054556338113027946810749821688401) (25431383460590469848806464288075360025000000) := rfl
  have hInt10 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50862766921180939697612928576150720050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49882897047054556338113027946810749821688401 : Int) * 1 * (50862766921180939697612928576150720050000000 : Int) = (49882897047054556338113027946810749821688401 : Int) * 25431383460590469848806464288075360025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P06LogArgument / pow2z q11EdgeS003G000082P06LogK) = N3.frac (49882897047054556338113027946810749821688401) (50862766921180939697612928576150720050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50862766921180939697612928576150720050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1078329565031 : Int)-1) * 50862766921180939697612928576150720050000000 < (49882897047054556338113027946810749821688401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50263907542544185245003501021915680668626175 rfl
  have hInt18 : (49882897047054556338113027946810749821688401 : Int) * 1099511627776 ≤ (1078329565031 : Int) * 50862766921180939697612928576150720050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 598859378636754452609427554235039381373824 rfl
  have hBridge19 : (rup (q11EdgeS003G000082P06LogArgument / pow2z q11EdgeS003G000082P06LogK)) = N3.frac (1078329565031) 1099511627776 := root129_rup_cert (1078329565031 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G000082P06LogUp = N3.frac (1078329565031) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1078329565031 : Int) * 1099511627776 = (1078329565031 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G000082P06LogArgument / pow2z q11EdgeS003G000082P06LogK)) = q11EdgeS003G000082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G000082P06LogY_exact : logCoordinate q11EdgeS003G000082P06LogDown = q11EdgeS003G000082P06LogY := by
  have hBridge1 : q11EdgeS003G000082P06LogDown = N3.frac (539164782515) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((539164782515 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-10591031373 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G000082P06LogDown - (1 : Rat)) = N3.frac (-10591031373) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((539164782515 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1088920596403 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G000082P06LogDown + (1 : Rat)) = N3.frac (1088920596403) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1088920596403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1088920596403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-10591031373 : Int) * 549755813888 * (1088920596403 : Int) = (-10591031373 : Int) * 549755813888 * (1088920596403 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G000082P06LogDown - (1 : Rat)) / (q11EdgeS003G000082P06LogDown + (1 : Rat))) = N3.frac (-10591031373) (1088920596403) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G000082P06LogDown = ((q11EdgeS003G000082P06LogDown - (1 : Rat)) / (q11EdgeS003G000082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G000082P06LogDown = N3.frac (-10591031373) (1088920596403) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G000082P06LogY = N3.frac (-10591031373) (1088920596403) := rfl
  have hInt23 : (1088920596403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1088920596403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-10591031373 : Int) * 1088920596403 = (-10591031373 : Int) * 1088920596403 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G000082P06LogDown = q11EdgeS003G000082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G000082P06LogH0 : Rat := ((902477842826977679307125958256295111726335128056421770229539341452345150035602892179931204173774231586378173398504979932268 : Rat) / 902449384436517264587097441665770959127310925025109382718215360270833223378414223428276053352453941139616259675444998353865)
def q11EdgeS003G000082P06LogH1 : Rat := ((761123409370413524187558130693594458026918381640085243248597272968306398468743737158377745598307521 : Rat) / 2283240624720359949026831309466359796601540680141006818596878455581087881290967471230297260092809955)
def q11EdgeS003G000082P06LogH2 : Rat := ((128379992472062508916691510441529922395303961461952819823385763014829644128 : Rat) / 641856588706633673013886168149886993275488616318415913132271005250341492665)
def q11EdgeS003G000082P06LogH3 : Rat := ((15467121239497402388380621625778469702108459766311 : Rat) / 108261882520570681873717562146173445129648063348637)
def q11EdgeS003G000082P06LogH4 : Rat := ((13044238247487212214308660 : Rat) / 117389058461795856437302491)
def q11EdgeS003G000082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G000082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G000082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G000082P06LogP1 : Rat := ((112169945543870265129 : Rat) / 1185748065270665216538409)
def q11EdgeS003G000082P06LogP2 : Rat := ((12582096683314820749105561101488753386641 : Rat) / 1405998474293125738619708599300953832852572251281)
def q11EdgeS003G000082P06LogP3 : Rat := ((1411333099795134120145172699339284791373082285749137316741689 : Rat) / 1667159970666580968867236800389316865650619782645236138005898714935951929)
def q11EdgeS003G000082P06LogP4 : Rat := ((158309156948281812695220423207858327346804537082270731320679485176435046837262881 : Rat) / 1976831709714597358464789012524986836884450805316889020430197797039902927524647161238352606140961)
def q11EdgeS003G000082P06LogP5 : Rat := ((17757529513984781936333678645660441787436554020645823121225089943603710423147155578741241006140376649 : Rat) / 2344024375159785102823629718612392101629379026039245149917442494209956424359517463450067671045334912050951323832324671049)
def q11EdgeS003G000082P06LogP6 : Rat := ((1991861118577342005442488100316454047199690075725760140462321432341209274874964813719032456082720893093667670083550572721 : Rat) / 2779422367792995116562877064295883104646729508910208795650196592268350430703433597434570849444530508618150718105826830881116026369844625398821041)
theorem q11EdgeS003G000082P06LogH6_exact : hsum (q11EdgeS003G000082P06LogY ^ 2) 6 0 = q11EdgeS003G000082P06LogH6 := by
  have hBridge1 : q11EdgeS003G000082P06LogY = N3.frac (-10591031373) (1088920596403) := rfl
  have hInt2 : (1088920596403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1088920596403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1185748065270665216538409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10591031373 : Int) * (-10591031373 : Int) * (1185748065270665216538409 : Int) = (112169945543870265129 : Int) * 1088920596403 * 1088920596403 := rfl
  have hBridge6 : (q11EdgeS003G000082P06LogY * q11EdgeS003G000082P06LogY) = N3.frac (112169945543870265129) (1185748065270665216538409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P06LogY ^ 2) = (q11EdgeS003G000082P06LogY * q11EdgeS003G000082P06LogY) := pow_two q11EdgeS003G000082P06LogY
  have hBridge8 : (q11EdgeS003G000082P06LogY ^ 2) = N3.frac (112169945543870265129) (1185748065270665216538409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G000082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G000082P06LogH5_exact : hsum (q11EdgeS003G000082P06LogY ^ 2) 5 1 = q11EdgeS003G000082P06LogH5 := by
  have hBridge1 : q11EdgeS003G000082P06LogY = N3.frac (-10591031373) (1088920596403) := rfl
  have hInt2 : (1088920596403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1088920596403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1185748065270665216538409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10591031373 : Int) * (-10591031373 : Int) * (1185748065270665216538409 : Int) = (112169945543870265129 : Int) * 1088920596403 * 1088920596403 := rfl
  have hBridge6 : (q11EdgeS003G000082P06LogY * q11EdgeS003G000082P06LogY) = N3.frac (112169945543870265129) (1185748065270665216538409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P06LogY ^ 2) = (q11EdgeS003G000082P06LogY * q11EdgeS003G000082P06LogY) := pow_two q11EdgeS003G000082P06LogY
  have hBridge8 : (q11EdgeS003G000082P06LogY ^ 2) = N3.frac (112169945543870265129) (1185748065270665216538409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1185748065270665216538409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (112169945543870265129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1185748065270665216538409 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G000082P06LogY ^ 2) * q11EdgeS003G000082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G000082P06LogY ^ 2) * q11EdgeS003G000082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G000082P06LogY ^ 2) * q11EdgeS003G000082P06LogH6)) = q11EdgeS003G000082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082P06LogY ^ 2) 5 0 q11EdgeS003G000082P06LogH6 q11EdgeS003G000082P06LogH5 q11EdgeS003G000082P06LogH6_exact hBridge32
theorem q11EdgeS003G000082P06LogH4_exact : hsum (q11EdgeS003G000082P06LogY ^ 2) 4 2 = q11EdgeS003G000082P06LogH4 := by
  have hBridge1 : q11EdgeS003G000082P06LogY = N3.frac (-10591031373) (1088920596403) := rfl
  have hInt2 : (1088920596403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1088920596403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1185748065270665216538409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10591031373 : Int) * (-10591031373 : Int) * (1185748065270665216538409 : Int) = (112169945543870265129 : Int) * 1088920596403 * 1088920596403 := rfl
  have hBridge6 : (q11EdgeS003G000082P06LogY * q11EdgeS003G000082P06LogY) = N3.frac (112169945543870265129) (1185748065270665216538409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P06LogY ^ 2) = (q11EdgeS003G000082P06LogY * q11EdgeS003G000082P06LogY) := pow_two q11EdgeS003G000082P06LogY
  have hBridge8 : (q11EdgeS003G000082P06LogY ^ 2) = N3.frac (112169945543870265129) (1185748065270665216538409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P06LogH4 = N3.frac (13044238247487212214308660) (117389058461795856437302491) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1185748065270665216538409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13043228717977317381922499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (112169945543870265129 : Int) * (1 : Int) * (13043228717977317381922499 : Int) = (112169945543870265129 : Int) * 1185748065270665216538409 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G000082P06LogY ^ 2) * q11EdgeS003G000082P06LogH5) = N3.frac (112169945543870265129) (13043228717977317381922499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13043228717977317381922499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (117389058461795856437302491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13043228717977317381922499 + (112169945543870265129 : Int) * 9) * (117389058461795856437302491 : Int) = (13044238247487212214308660 : Int) * 9 * 13043228717977317381922499 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G000082P06LogY ^ 2) * q11EdgeS003G000082P06LogH5)) = N3.frac (13044238247487212214308660) (117389058461795856437302491) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (117389058461795856437302491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (117389058461795856437302491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13044238247487212214308660 : Int) * 117389058461795856437302491 = (13044238247487212214308660 : Int) * 117389058461795856437302491 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G000082P06LogY ^ 2) * q11EdgeS003G000082P06LogH5)) = q11EdgeS003G000082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082P06LogY ^ 2) 4 1 q11EdgeS003G000082P06LogH5 q11EdgeS003G000082P06LogH4 q11EdgeS003G000082P06LogH5_exact hBridge32
theorem q11EdgeS003G000082P06LogH3_exact : hsum (q11EdgeS003G000082P06LogY ^ 2) 3 3 = q11EdgeS003G000082P06LogH3 := by
  have hBridge1 : q11EdgeS003G000082P06LogY = N3.frac (-10591031373) (1088920596403) := rfl
  have hInt2 : (1088920596403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1088920596403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1185748065270665216538409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10591031373 : Int) * (-10591031373 : Int) * (1185748065270665216538409 : Int) = (112169945543870265129 : Int) * 1088920596403 * 1088920596403 := rfl
  have hBridge6 : (q11EdgeS003G000082P06LogY * q11EdgeS003G000082P06LogY) = N3.frac (112169945543870265129) (1185748065270665216538409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P06LogY ^ 2) = (q11EdgeS003G000082P06LogY * q11EdgeS003G000082P06LogY) := pow_two q11EdgeS003G000082P06LogY
  have hBridge8 : (q11EdgeS003G000082P06LogY ^ 2) = N3.frac (112169945543870265129) (1185748065270665216538409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P06LogH3 = N3.frac (15467121239497402388380621625778469702108459766311) (108261882520570681873717562146173445129648063348637) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082P06LogH4 = N3.frac (13044238247487212214308660) (117389058461795856437302491) := rfl
  have hInt19 : (1185748065270665216538409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (117389058461795856437302491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15465983217224383124816794592310492161378294764091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (112169945543870265129 : Int) * (13044238247487212214308660 : Int) * (15465983217224383124816794592310492161378294764091 : Int) = (162574610431323366261004781139648675737857460 : Int) * 1185748065270665216538409 * 117389058461795856437302491 := rfl
  have hBridge23 : ((q11EdgeS003G000082P06LogY ^ 2) * q11EdgeS003G000082P06LogH4) = N3.frac (162574610431323366261004781139648675737857460) (15465983217224383124816794592310492161378294764091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15465983217224383124816794592310492161378294764091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (108261882520570681873717562146173445129648063348637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15465983217224383124816794592310492161378294764091 + (162574610431323366261004781139648675737857460 : Int) * 7) * (108261882520570681873717562146173445129648063348637 : Int) = (15467121239497402388380621625778469702108459766311 : Int) * 7 * 15465983217224383124816794592310492161378294764091 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G000082P06LogY ^ 2) * q11EdgeS003G000082P06LogH4)) = N3.frac (15467121239497402388380621625778469702108459766311) (108261882520570681873717562146173445129648063348637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (108261882520570681873717562146173445129648063348637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (108261882520570681873717562146173445129648063348637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15467121239497402388380621625778469702108459766311 : Int) * 108261882520570681873717562146173445129648063348637 = (15467121239497402388380621625778469702108459766311 : Int) * 108261882520570681873717562146173445129648063348637 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G000082P06LogY ^ 2) * q11EdgeS003G000082P06LogH4)) = q11EdgeS003G000082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082P06LogY ^ 2) 3 2 q11EdgeS003G000082P06LogH4 q11EdgeS003G000082P06LogH3 q11EdgeS003G000082P06LogH4_exact hBridge32
theorem q11EdgeS003G000082P06LogH2_exact : hsum (q11EdgeS003G000082P06LogY ^ 2) 2 4 = q11EdgeS003G000082P06LogH2 := by
  have hBridge1 : q11EdgeS003G000082P06LogY = N3.frac (-10591031373) (1088920596403) := rfl
  have hInt2 : (1088920596403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1088920596403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1185748065270665216538409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10591031373 : Int) * (-10591031373 : Int) * (1185748065270665216538409 : Int) = (112169945543870265129 : Int) * 1088920596403 * 1088920596403 := rfl
  have hBridge6 : (q11EdgeS003G000082P06LogY * q11EdgeS003G000082P06LogY) = N3.frac (112169945543870265129) (1185748065270665216538409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P06LogY ^ 2) = (q11EdgeS003G000082P06LogY * q11EdgeS003G000082P06LogY) := pow_two q11EdgeS003G000082P06LogY
  have hBridge8 : (q11EdgeS003G000082P06LogY ^ 2) = N3.frac (112169945543870265129) (1185748065270665216538409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P06LogH2 = N3.frac (128379992472062508916691510441529922395303961461952819823385763014829644128) (641856588706633673013886168149886993275488616318415913132271005250341492665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082P06LogH3 = N3.frac (15467121239497402388380621625778469702108459766311) (108261882520570681873717562146173445129648063348637) := rfl
  have hInt19 : (1185748065270665216538409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (108261882520570681873717562146173445129648063348637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (128371317741326734602777233629977398655097723263683182626454201050068298533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (112169945543870265129 : Int) * (15467121239497402388380621625778469702108459766311 : Int) * (128371317741326734602777233629977398655097723263683182626454201050068298533 : Int) = (1734946147154862782855362310504748041247639653927439386312392952269119 : Int) * 1185748065270665216538409 * 108261882520570681873717562146173445129648063348637 := rfl
  have hBridge23 : ((q11EdgeS003G000082P06LogY ^ 2) * q11EdgeS003G000082P06LogH3) = N3.frac (1734946147154862782855362310504748041247639653927439386312392952269119) (128371317741326734602777233629977398655097723263683182626454201050068298533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (128371317741326734602777233629977398655097723263683182626454201050068298533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (641856588706633673013886168149886993275488616318415913132271005250341492665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 128371317741326734602777233629977398655097723263683182626454201050068298533 + (1734946147154862782855362310504748041247639653927439386312392952269119 : Int) * 5) * (641856588706633673013886168149886993275488616318415913132271005250341492665 : Int) = (128379992472062508916691510441529922395303961461952819823385763014829644128 : Int) * 5 * 128371317741326734602777233629977398655097723263683182626454201050068298533 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G000082P06LogY ^ 2) * q11EdgeS003G000082P06LogH3)) = N3.frac (128379992472062508916691510441529922395303961461952819823385763014829644128) (641856588706633673013886168149886993275488616318415913132271005250341492665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (641856588706633673013886168149886993275488616318415913132271005250341492665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (641856588706633673013886168149886993275488616318415913132271005250341492665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (128379992472062508916691510441529922395303961461952819823385763014829644128 : Int) * 641856588706633673013886168149886993275488616318415913132271005250341492665 = (128379992472062508916691510441529922395303961461952819823385763014829644128 : Int) * 641856588706633673013886168149886993275488616318415913132271005250341492665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G000082P06LogY ^ 2) * q11EdgeS003G000082P06LogH3)) = q11EdgeS003G000082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082P06LogY ^ 2) 2 3 q11EdgeS003G000082P06LogH3 q11EdgeS003G000082P06LogH2 q11EdgeS003G000082P06LogH3_exact hBridge32
theorem q11EdgeS003G000082P06LogH1_exact : hsum (q11EdgeS003G000082P06LogY ^ 2) 1 5 = q11EdgeS003G000082P06LogH1 := by
  have hBridge1 : q11EdgeS003G000082P06LogY = N3.frac (-10591031373) (1088920596403) := rfl
  have hInt2 : (1088920596403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1088920596403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1185748065270665216538409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10591031373 : Int) * (-10591031373 : Int) * (1185748065270665216538409 : Int) = (112169945543870265129 : Int) * 1088920596403 * 1088920596403 := rfl
  have hBridge6 : (q11EdgeS003G000082P06LogY * q11EdgeS003G000082P06LogY) = N3.frac (112169945543870265129) (1185748065270665216538409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P06LogY ^ 2) = (q11EdgeS003G000082P06LogY * q11EdgeS003G000082P06LogY) := pow_two q11EdgeS003G000082P06LogY
  have hBridge8 : (q11EdgeS003G000082P06LogY ^ 2) = N3.frac (112169945543870265129) (1185748065270665216538409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P06LogH1 = N3.frac (761123409370413524187558130693594458026918381640085243248597272968306398468743737158377745598307521) (2283240624720359949026831309466359796601540680141006818596878455581087881290967471230297260092809955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082P06LogH2 = N3.frac (128379992472062508916691510441529922395303961461952819823385763014829644128) (641856588706633673013886168149886993275488616318415913132271005250341492665) := rfl
  have hInt19 : (1185748065270665216538409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (641856588706633673013886168149886993275488616318415913132271005250341492665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (761080208240119983008943769822119932200513560047002272865626151860362627096989157076765753364269985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (112169945543870265129 : Int) * (128379992472062508916691510441529922395303961461952819823385763014829644128 : Int) * (761080208240119983008943769822119932200513560047002272865626151860362627096989157076765753364269985 : Int) = (14400376764513726204786957158175275468273864360990127657040369314590457251526693870664078012512 : Int) * 1185748065270665216538409 * 641856588706633673013886168149886993275488616318415913132271005250341492665 := rfl
  have hBridge23 : ((q11EdgeS003G000082P06LogY ^ 2) * q11EdgeS003G000082P06LogH2) = N3.frac (14400376764513726204786957158175275468273864360990127657040369314590457251526693870664078012512) (761080208240119983008943769822119932200513560047002272865626151860362627096989157076765753364269985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (761080208240119983008943769822119932200513560047002272865626151860362627096989157076765753364269985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2283240624720359949026831309466359796601540680141006818596878455581087881290967471230297260092809955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 761080208240119983008943769822119932200513560047002272865626151860362627096989157076765753364269985 + (14400376764513726204786957158175275468273864360990127657040369314590457251526693870664078012512 : Int) * 3) * (2283240624720359949026831309466359796601540680141006818596878455581087881290967471230297260092809955 : Int) = (761123409370413524187558130693594458026918381640085243248597272968306398468743737158377745598307521 : Int) * 3 * 761080208240119983008943769822119932200513560047002272865626151860362627096989157076765753364269985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G000082P06LogY ^ 2) * q11EdgeS003G000082P06LogH2)) = N3.frac (761123409370413524187558130693594458026918381640085243248597272968306398468743737158377745598307521) (2283240624720359949026831309466359796601540680141006818596878455581087881290967471230297260092809955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2283240624720359949026831309466359796601540680141006818596878455581087881290967471230297260092809955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2283240624720359949026831309466359796601540680141006818596878455581087881290967471230297260092809955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (761123409370413524187558130693594458026918381640085243248597272968306398468743737158377745598307521 : Int) * 2283240624720359949026831309466359796601540680141006818596878455581087881290967471230297260092809955 = (761123409370413524187558130693594458026918381640085243248597272968306398468743737158377745598307521 : Int) * 2283240624720359949026831309466359796601540680141006818596878455581087881290967471230297260092809955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G000082P06LogY ^ 2) * q11EdgeS003G000082P06LogH2)) = q11EdgeS003G000082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082P06LogY ^ 2) 1 4 q11EdgeS003G000082P06LogH2 q11EdgeS003G000082P06LogH1 q11EdgeS003G000082P06LogH2_exact hBridge32
theorem q11EdgeS003G000082P06LogH0_exact : hsum (q11EdgeS003G000082P06LogY ^ 2) 0 6 = q11EdgeS003G000082P06LogH0 := by
  have hBridge1 : q11EdgeS003G000082P06LogY = N3.frac (-10591031373) (1088920596403) := rfl
  have hInt2 : (1088920596403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1088920596403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1185748065270665216538409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10591031373 : Int) * (-10591031373 : Int) * (1185748065270665216538409 : Int) = (112169945543870265129 : Int) * 1088920596403 * 1088920596403 := rfl
  have hBridge6 : (q11EdgeS003G000082P06LogY * q11EdgeS003G000082P06LogY) = N3.frac (112169945543870265129) (1185748065270665216538409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P06LogY ^ 2) = (q11EdgeS003G000082P06LogY * q11EdgeS003G000082P06LogY) := pow_two q11EdgeS003G000082P06LogY
  have hBridge8 : (q11EdgeS003G000082P06LogY ^ 2) = N3.frac (112169945543870265129) (1185748065270665216538409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P06LogH0 = N3.frac (902477842826977679307125958256295111726335128056421770229539341452345150035602892179931204173774231586378173398504979932268) (902449384436517264587097441665770959127310925025109382718215360270833223378414223428276053352453941139616259675444998353865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082P06LogH1 = N3.frac (761123409370413524187558130693594458026918381640085243248597272968306398468743737158377745598307521) (2283240624720359949026831309466359796601540680141006818596878455581087881290967471230297260092809955) := rfl
  have hInt19 : (1185748065270665216538409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2283240624720359949026831309466359796601540680141006818596878455581087881290967471230297260092809955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (902449384436517264587097441665770959127310925025109382718215360270833223378414223428276053352453941139616259675444998353865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (112169945543870265129 : Int) * (761123409370413524187558130693594458026918381640085243248597272968306398468743737158377745598307521 : Int) * (902449384436517264587097441665770959127310925025109382718215360270833223378414223428276053352453941139616259675444998353865 : Int) = (28458390460414720028516590524152599024203031312387511323981181511926657188668751655150821320290446761913723059981578403 : Int) * 1185748065270665216538409 * 2283240624720359949026831309466359796601540680141006818596878455581087881290967471230297260092809955 := rfl
  have hBridge23 : ((q11EdgeS003G000082P06LogY ^ 2) * q11EdgeS003G000082P06LogH1) = N3.frac (28458390460414720028516590524152599024203031312387511323981181511926657188668751655150821320290446761913723059981578403) (902449384436517264587097441665770959127310925025109382718215360270833223378414223428276053352453941139616259675444998353865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (902449384436517264587097441665770959127310925025109382718215360270833223378414223428276053352453941139616259675444998353865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (902449384436517264587097441665770959127310925025109382718215360270833223378414223428276053352453941139616259675444998353865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 902449384436517264587097441665770959127310925025109382718215360270833223378414223428276053352453941139616259675444998353865 + (28458390460414720028516590524152599024203031312387511323981181511926657188668751655150821320290446761913723059981578403 : Int) * 1) * (902449384436517264587097441665770959127310925025109382718215360270833223378414223428276053352453941139616259675444998353865 : Int) = (902477842826977679307125958256295111726335128056421770229539341452345150035602892179931204173774231586378173398504979932268 : Int) * 1 * 902449384436517264587097441665770959127310925025109382718215360270833223378414223428276053352453941139616259675444998353865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G000082P06LogY ^ 2) * q11EdgeS003G000082P06LogH1)) = N3.frac (902477842826977679307125958256295111726335128056421770229539341452345150035602892179931204173774231586378173398504979932268) (902449384436517264587097441665770959127310925025109382718215360270833223378414223428276053352453941139616259675444998353865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (902449384436517264587097441665770959127310925025109382718215360270833223378414223428276053352453941139616259675444998353865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (902449384436517264587097441665770959127310925025109382718215360270833223378414223428276053352453941139616259675444998353865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (902477842826977679307125958256295111726335128056421770229539341452345150035602892179931204173774231586378173398504979932268 : Int) * 902449384436517264587097441665770959127310925025109382718215360270833223378414223428276053352453941139616259675444998353865 = (902477842826977679307125958256295111726335128056421770229539341452345150035602892179931204173774231586378173398504979932268 : Int) * 902449384436517264587097441665770959127310925025109382718215360270833223378414223428276053352453941139616259675444998353865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G000082P06LogY ^ 2) * q11EdgeS003G000082P06LogH1)) = q11EdgeS003G000082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082P06LogY ^ 2) 0 5 q11EdgeS003G000082P06LogH1 q11EdgeS003G000082P06LogH0 q11EdgeS003G000082P06LogH1_exact hBridge32
theorem q11EdgeS003G000082P06LogP0_exact : (q11EdgeS003G000082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G000082P06LogP0 := by
  have hBridge1 : q11EdgeS003G000082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G000082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G000082P06LogP1_exact : (q11EdgeS003G000082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G000082P06LogP1 := by
  have hBridge1 : q11EdgeS003G000082P06LogP1 = N3.frac (112169945543870265129) (1185748065270665216538409) := rfl
  have hBridge2 : q11EdgeS003G000082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G000082P06LogY = N3.frac (-10591031373) (1088920596403) := rfl
  have hInt4 : (1088920596403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1088920596403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1185748065270665216538409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10591031373 : Int) * (-10591031373 : Int) * (1185748065270665216538409 : Int) = (112169945543870265129 : Int) * 1088920596403 * 1088920596403 := rfl
  have hBridge8 : (q11EdgeS003G000082P06LogY * q11EdgeS003G000082P06LogY) = N3.frac (112169945543870265129) (1185748065270665216538409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P06LogY ^ 2) = (q11EdgeS003G000082P06LogY * q11EdgeS003G000082P06LogY) := pow_two q11EdgeS003G000082P06LogY
  have hBridge10 : (q11EdgeS003G000082P06LogY ^ 2) = N3.frac (112169945543870265129) (1185748065270665216538409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1185748065270665216538409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1185748065270665216538409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (112169945543870265129 : Int) * (1185748065270665216538409 : Int) = (112169945543870265129 : Int) * 1 * 1185748065270665216538409 := rfl
  have hBridge15 : (q11EdgeS003G000082P06LogP0 * (q11EdgeS003G000082P06LogY ^ 2)) = N3.frac (112169945543870265129) (1185748065270665216538409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1185748065270665216538409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1185748065270665216538409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (112169945543870265129 : Int) * 1185748065270665216538409 = (112169945543870265129 : Int) * 1185748065270665216538409 := rfl
  have hBridge19 : (q11EdgeS003G000082P06LogP0 * (q11EdgeS003G000082P06LogY ^ 2)) = q11EdgeS003G000082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P06LogY ^ 2) 0 q11EdgeS003G000082P06LogP0 q11EdgeS003G000082P06LogP1 q11EdgeS003G000082P06LogP0_exact hBridge19
theorem q11EdgeS003G000082P06LogP2_exact : (q11EdgeS003G000082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G000082P06LogP2 := by
  have hBridge1 : q11EdgeS003G000082P06LogP2 = N3.frac (12582096683314820749105561101488753386641) (1405998474293125738619708599300953832852572251281) := rfl
  have hBridge2 : q11EdgeS003G000082P06LogP1 = N3.frac (112169945543870265129) (1185748065270665216538409) := rfl
  have hBridge3 : q11EdgeS003G000082P06LogY = N3.frac (-10591031373) (1088920596403) := rfl
  have hInt4 : (1088920596403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1088920596403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1185748065270665216538409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10591031373 : Int) * (-10591031373 : Int) * (1185748065270665216538409 : Int) = (112169945543870265129 : Int) * 1088920596403 * 1088920596403 := rfl
  have hBridge8 : (q11EdgeS003G000082P06LogY * q11EdgeS003G000082P06LogY) = N3.frac (112169945543870265129) (1185748065270665216538409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P06LogY ^ 2) = (q11EdgeS003G000082P06LogY * q11EdgeS003G000082P06LogY) := pow_two q11EdgeS003G000082P06LogY
  have hBridge10 : (q11EdgeS003G000082P06LogY ^ 2) = N3.frac (112169945543870265129) (1185748065270665216538409) := hBridge9.trans hBridge8
  have hInt11 : (1185748065270665216538409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1185748065270665216538409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1405998474293125738619708599300953832852572251281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (112169945543870265129 : Int) * (112169945543870265129 : Int) * (1405998474293125738619708599300953832852572251281 : Int) = (12582096683314820749105561101488753386641 : Int) * 1185748065270665216538409 * 1185748065270665216538409 := rfl
  have hBridge15 : (q11EdgeS003G000082P06LogP1 * (q11EdgeS003G000082P06LogY ^ 2)) = N3.frac (12582096683314820749105561101488753386641) (1405998474293125738619708599300953832852572251281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1405998474293125738619708599300953832852572251281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1405998474293125738619708599300953832852572251281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12582096683314820749105561101488753386641 : Int) * 1405998474293125738619708599300953832852572251281 = (12582096683314820749105561101488753386641 : Int) * 1405998474293125738619708599300953832852572251281 := rfl
  have hBridge19 : (q11EdgeS003G000082P06LogP1 * (q11EdgeS003G000082P06LogY ^ 2)) = q11EdgeS003G000082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P06LogY ^ 2) 1 q11EdgeS003G000082P06LogP1 q11EdgeS003G000082P06LogP2 q11EdgeS003G000082P06LogP1_exact hBridge19
theorem q11EdgeS003G000082P06LogP3_exact : (q11EdgeS003G000082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G000082P06LogP3 := by
  have hBridge1 : q11EdgeS003G000082P06LogP3 = N3.frac (1411333099795134120145172699339284791373082285749137316741689) (1667159970666580968867236800389316865650619782645236138005898714935951929) := rfl
  have hBridge2 : q11EdgeS003G000082P06LogP2 = N3.frac (12582096683314820749105561101488753386641) (1405998474293125738619708599300953832852572251281) := rfl
  have hBridge3 : q11EdgeS003G000082P06LogY = N3.frac (-10591031373) (1088920596403) := rfl
  have hInt4 : (1088920596403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1088920596403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1185748065270665216538409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10591031373 : Int) * (-10591031373 : Int) * (1185748065270665216538409 : Int) = (112169945543870265129 : Int) * 1088920596403 * 1088920596403 := rfl
  have hBridge8 : (q11EdgeS003G000082P06LogY * q11EdgeS003G000082P06LogY) = N3.frac (112169945543870265129) (1185748065270665216538409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P06LogY ^ 2) = (q11EdgeS003G000082P06LogY * q11EdgeS003G000082P06LogY) := pow_two q11EdgeS003G000082P06LogY
  have hBridge10 : (q11EdgeS003G000082P06LogY ^ 2) = N3.frac (112169945543870265129) (1185748065270665216538409) := hBridge9.trans hBridge8
  have hInt11 : (1405998474293125738619708599300953832852572251281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1185748065270665216538409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1667159970666580968867236800389316865650619782645236138005898714935951929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12582096683314820749105561101488753386641 : Int) * (112169945543870265129 : Int) * (1667159970666580968867236800389316865650619782645236138005898714935951929 : Int) = (1411333099795134120145172699339284791373082285749137316741689 : Int) * 1405998474293125738619708599300953832852572251281 * 1185748065270665216538409 := rfl
  have hBridge15 : (q11EdgeS003G000082P06LogP2 * (q11EdgeS003G000082P06LogY ^ 2)) = N3.frac (1411333099795134120145172699339284791373082285749137316741689) (1667159970666580968867236800389316865650619782645236138005898714935951929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1667159970666580968867236800389316865650619782645236138005898714935951929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1667159970666580968867236800389316865650619782645236138005898714935951929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1411333099795134120145172699339284791373082285749137316741689 : Int) * 1667159970666580968867236800389316865650619782645236138005898714935951929 = (1411333099795134120145172699339284791373082285749137316741689 : Int) * 1667159970666580968867236800389316865650619782645236138005898714935951929 := rfl
  have hBridge19 : (q11EdgeS003G000082P06LogP2 * (q11EdgeS003G000082P06LogY ^ 2)) = q11EdgeS003G000082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P06LogY ^ 2) 2 q11EdgeS003G000082P06LogP2 q11EdgeS003G000082P06LogP3 q11EdgeS003G000082P06LogP2_exact hBridge19
theorem q11EdgeS003G000082P06LogP4_exact : (q11EdgeS003G000082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G000082P06LogP4 := by
  have hBridge1 : q11EdgeS003G000082P06LogP4 = N3.frac (158309156948281812695220423207858327346804537082270731320679485176435046837262881) (1976831709714597358464789012524986836884450805316889020430197797039902927524647161238352606140961) := rfl
  have hBridge2 : q11EdgeS003G000082P06LogP3 = N3.frac (1411333099795134120145172699339284791373082285749137316741689) (1667159970666580968867236800389316865650619782645236138005898714935951929) := rfl
  have hBridge3 : q11EdgeS003G000082P06LogY = N3.frac (-10591031373) (1088920596403) := rfl
  have hInt4 : (1088920596403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1088920596403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1185748065270665216538409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10591031373 : Int) * (-10591031373 : Int) * (1185748065270665216538409 : Int) = (112169945543870265129 : Int) * 1088920596403 * 1088920596403 := rfl
  have hBridge8 : (q11EdgeS003G000082P06LogY * q11EdgeS003G000082P06LogY) = N3.frac (112169945543870265129) (1185748065270665216538409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P06LogY ^ 2) = (q11EdgeS003G000082P06LogY * q11EdgeS003G000082P06LogY) := pow_two q11EdgeS003G000082P06LogY
  have hBridge10 : (q11EdgeS003G000082P06LogY ^ 2) = N3.frac (112169945543870265129) (1185748065270665216538409) := hBridge9.trans hBridge8
  have hInt11 : (1667159970666580968867236800389316865650619782645236138005898714935951929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1185748065270665216538409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1976831709714597358464789012524986836884450805316889020430197797039902927524647161238352606140961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1411333099795134120145172699339284791373082285749137316741689 : Int) * (112169945543870265129 : Int) * (1976831709714597358464789012524986836884450805316889020430197797039902927524647161238352606140961 : Int) = (158309156948281812695220423207858327346804537082270731320679485176435046837262881 : Int) * 1667159970666580968867236800389316865650619782645236138005898714935951929 * 1185748065270665216538409 := rfl
  have hBridge15 : (q11EdgeS003G000082P06LogP3 * (q11EdgeS003G000082P06LogY ^ 2)) = N3.frac (158309156948281812695220423207858327346804537082270731320679485176435046837262881) (1976831709714597358464789012524986836884450805316889020430197797039902927524647161238352606140961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1976831709714597358464789012524986836884450805316889020430197797039902927524647161238352606140961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1976831709714597358464789012524986836884450805316889020430197797039902927524647161238352606140961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (158309156948281812695220423207858327346804537082270731320679485176435046837262881 : Int) * 1976831709714597358464789012524986836884450805316889020430197797039902927524647161238352606140961 = (158309156948281812695220423207858327346804537082270731320679485176435046837262881 : Int) * 1976831709714597358464789012524986836884450805316889020430197797039902927524647161238352606140961 := rfl
  have hBridge19 : (q11EdgeS003G000082P06LogP3 * (q11EdgeS003G000082P06LogY ^ 2)) = q11EdgeS003G000082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P06LogY ^ 2) 3 q11EdgeS003G000082P06LogP3 q11EdgeS003G000082P06LogP4 q11EdgeS003G000082P06LogP3_exact hBridge19
theorem q11EdgeS003G000082P06LogP5_exact : (q11EdgeS003G000082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G000082P06LogP5 := by
  have hBridge1 : q11EdgeS003G000082P06LogP5 = N3.frac (17757529513984781936333678645660441787436554020645823121225089943603710423147155578741241006140376649) (2344024375159785102823629718612392101629379026039245149917442494209956424359517463450067671045334912050951323832324671049) := rfl
  have hBridge2 : q11EdgeS003G000082P06LogP4 = N3.frac (158309156948281812695220423207858327346804537082270731320679485176435046837262881) (1976831709714597358464789012524986836884450805316889020430197797039902927524647161238352606140961) := rfl
  have hBridge3 : q11EdgeS003G000082P06LogY = N3.frac (-10591031373) (1088920596403) := rfl
  have hInt4 : (1088920596403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1088920596403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1185748065270665216538409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10591031373 : Int) * (-10591031373 : Int) * (1185748065270665216538409 : Int) = (112169945543870265129 : Int) * 1088920596403 * 1088920596403 := rfl
  have hBridge8 : (q11EdgeS003G000082P06LogY * q11EdgeS003G000082P06LogY) = N3.frac (112169945543870265129) (1185748065270665216538409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P06LogY ^ 2) = (q11EdgeS003G000082P06LogY * q11EdgeS003G000082P06LogY) := pow_two q11EdgeS003G000082P06LogY
  have hBridge10 : (q11EdgeS003G000082P06LogY ^ 2) = N3.frac (112169945543870265129) (1185748065270665216538409) := hBridge9.trans hBridge8
  have hInt11 : (1976831709714597358464789012524986836884450805316889020430197797039902927524647161238352606140961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1185748065270665216538409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2344024375159785102823629718612392101629379026039245149917442494209956424359517463450067671045334912050951323832324671049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (158309156948281812695220423207858327346804537082270731320679485176435046837262881 : Int) * (112169945543870265129 : Int) * (2344024375159785102823629718612392101629379026039245149917442494209956424359517463450067671045334912050951323832324671049 : Int) = (17757529513984781936333678645660441787436554020645823121225089943603710423147155578741241006140376649 : Int) * 1976831709714597358464789012524986836884450805316889020430197797039902927524647161238352606140961 * 1185748065270665216538409 := rfl
  have hBridge15 : (q11EdgeS003G000082P06LogP4 * (q11EdgeS003G000082P06LogY ^ 2)) = N3.frac (17757529513984781936333678645660441787436554020645823121225089943603710423147155578741241006140376649) (2344024375159785102823629718612392101629379026039245149917442494209956424359517463450067671045334912050951323832324671049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2344024375159785102823629718612392101629379026039245149917442494209956424359517463450067671045334912050951323832324671049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2344024375159785102823629718612392101629379026039245149917442494209956424359517463450067671045334912050951323832324671049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17757529513984781936333678645660441787436554020645823121225089943603710423147155578741241006140376649 : Int) * 2344024375159785102823629718612392101629379026039245149917442494209956424359517463450067671045334912050951323832324671049 = (17757529513984781936333678645660441787436554020645823121225089943603710423147155578741241006140376649 : Int) * 2344024375159785102823629718612392101629379026039245149917442494209956424359517463450067671045334912050951323832324671049 := rfl
  have hBridge19 : (q11EdgeS003G000082P06LogP4 * (q11EdgeS003G000082P06LogY ^ 2)) = q11EdgeS003G000082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P06LogY ^ 2) 4 q11EdgeS003G000082P06LogP4 q11EdgeS003G000082P06LogP5 q11EdgeS003G000082P06LogP4_exact hBridge19
theorem q11EdgeS003G000082P06LogP6_exact : (q11EdgeS003G000082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G000082P06LogP6 := by
  have hBridge1 : q11EdgeS003G000082P06LogP6 = N3.frac (1991861118577342005442488100316454047199690075725760140462321432341209274874964813719032456082720893093667670083550572721) (2779422367792995116562877064295883104646729508910208795650196592268350430703433597434570849444530508618150718105826830881116026369844625398821041) := rfl
  have hBridge2 : q11EdgeS003G000082P06LogP5 = N3.frac (17757529513984781936333678645660441787436554020645823121225089943603710423147155578741241006140376649) (2344024375159785102823629718612392101629379026039245149917442494209956424359517463450067671045334912050951323832324671049) := rfl
  have hBridge3 : q11EdgeS003G000082P06LogY = N3.frac (-10591031373) (1088920596403) := rfl
  have hInt4 : (1088920596403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1088920596403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1185748065270665216538409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10591031373 : Int) * (-10591031373 : Int) * (1185748065270665216538409 : Int) = (112169945543870265129 : Int) * 1088920596403 * 1088920596403 := rfl
  have hBridge8 : (q11EdgeS003G000082P06LogY * q11EdgeS003G000082P06LogY) = N3.frac (112169945543870265129) (1185748065270665216538409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P06LogY ^ 2) = (q11EdgeS003G000082P06LogY * q11EdgeS003G000082P06LogY) := pow_two q11EdgeS003G000082P06LogY
  have hBridge10 : (q11EdgeS003G000082P06LogY ^ 2) = N3.frac (112169945543870265129) (1185748065270665216538409) := hBridge9.trans hBridge8
  have hInt11 : (2344024375159785102823629718612392101629379026039245149917442494209956424359517463450067671045334912050951323832324671049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1185748065270665216538409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2779422367792995116562877064295883104646729508910208795650196592268350430703433597434570849444530508618150718105826830881116026369844625398821041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17757529513984781936333678645660441787436554020645823121225089943603710423147155578741241006140376649 : Int) * (112169945543870265129 : Int) * (2779422367792995116562877064295883104646729508910208795650196592268350430703433597434570849444530508618150718105826830881116026369844625398821041 : Int) = (1991861118577342005442488100316454047199690075725760140462321432341209274874964813719032456082720893093667670083550572721 : Int) * 2344024375159785102823629718612392101629379026039245149917442494209956424359517463450067671045334912050951323832324671049 * 1185748065270665216538409 := rfl
  have hBridge15 : (q11EdgeS003G000082P06LogP5 * (q11EdgeS003G000082P06LogY ^ 2)) = N3.frac (1991861118577342005442488100316454047199690075725760140462321432341209274874964813719032456082720893093667670083550572721) (2779422367792995116562877064295883104646729508910208795650196592268350430703433597434570849444530508618150718105826830881116026369844625398821041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2779422367792995116562877064295883104646729508910208795650196592268350430703433597434570849444530508618150718105826830881116026369844625398821041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2779422367792995116562877064295883104646729508910208795650196592268350430703433597434570849444530508618150718105826830881116026369844625398821041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1991861118577342005442488100316454047199690075725760140462321432341209274874964813719032456082720893093667670083550572721 : Int) * 2779422367792995116562877064295883104646729508910208795650196592268350430703433597434570849444530508618150718105826830881116026369844625398821041 = (1991861118577342005442488100316454047199690075725760140462321432341209274874964813719032456082720893093667670083550572721 : Int) * 2779422367792995116562877064295883104646729508910208795650196592268350430703433597434570849444530508618150718105826830881116026369844625398821041 := rfl
  have hBridge19 : (q11EdgeS003G000082P06LogP5 * (q11EdgeS003G000082P06LogY ^ 2)) = q11EdgeS003G000082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P06LogY ^ 2) 5 q11EdgeS003G000082P06LogP5 q11EdgeS003G000082P06LogP6 q11EdgeS003G000082P06LogP5_exact hBridge19
def q11EdgeS003G000082P06LogPositive : QI := ⟨((740734627143 : Rat) / 1099511627776), ((740734627145 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G000082P06LogPositive_exact : logPos q11EdgeS003G000082P06LogArgument q11EdgeS003G000082P06LogK = q11EdgeS003G000082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G000082P06LogArgument q11EdgeS003G000082P06LogK q11EdgeS003G000082P06LogDown q11EdgeS003G000082P06LogUp q11EdgeS003G000082P06LogY q11EdgeS003G000082P06LogH0 q11EdgeS003G000082P06LogP6 q11EdgeS003G000082P06LogPositive
    q11EdgeS003G000082P06LogDown_exact q11EdgeS003G000082P06LogUp_exact q11EdgeS003G000082P06LogY_exact q11EdgeS003G000082P06LogH0_exact q11EdgeS003G000082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P06LogDown = N3.frac (539164782515) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G000082P06LogUp = N3.frac (1078329565031) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G000082P06LogY = N3.frac (-10591031373) (1088920596403) := rfl
  have hBridge7 : q11EdgeS003G000082P06LogH0 = N3.frac (902477842826977679307125958256295111726335128056421770229539341452345150035602892179931204173774231586378173398504979932268) (902449384436517264587097441665770959127310925025109382718215360270833223378414223428276053352453941139616259675444998353865) := rfl
  have hBridge8 : q11EdgeS003G000082P06LogP6 = N3.frac (1991861118577342005442488100316454047199690075725760140462321432341209274874964813719032456082720893093667670083550572721) (2779422367792995116562877064295883104646729508910208795650196592268350430703433597434570849444530508618150718105826830881116026369844625398821041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (539164782515 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 539164782514 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G000082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1088920596403 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1088920596402 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-10591031373 : Int) * 1 < (0 : Int) * 1088920596403 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10591031372 rfl
  have hBridge16 : q11EdgeS003G000082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G000082P06LogY) = N3.frac (10591031373) (1088920596403) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-10591031373) (1088920596403))
  have hInt18 : (1088920596403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (902449384436517264587097441665770959127310925025109382718215360270833223378414223428276053352453941139616259675444998353865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (982695721924132605846388297717366814603708748883959726779830251397911225206969738731896455310677193149338794976341686821914029040147595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-10591031373 : Int) * (902477842826977679307125958256295111726335128056421770229539341452345150035602892179931204173774231586378173398504979932268 : Int) * (982695721924132605846388297717366814603708748883959726779830251397911225206969738731896455310677193149338794976341686821914029040147595 : Int) = (-9558171146817883612312503926355109903040155531557535482621248576659546868451462298047187744386111430550298793906000273759385803043964 : Int) * 1088920596403 * 902449384436517264587097441665770959127310925025109382718215360270833223378414223428276053352453941139616259675444998353865 := rfl
  have hBridge22 : (q11EdgeS003G000082P06LogY * q11EdgeS003G000082P06LogH0) = N3.frac (-9558171146817883612312503926355109903040155531557535482621248576659546868451462298047187744386111430550298793906000273759385803043964) (982695721924132605846388297717366814603708748883959726779830251397911225206969738731896455310677193149338794976341686821914029040147595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (982695721924132605846388297717366814603708748883959726779830251397911225206969738731896455310677193149338794976341686821914029040147595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (982695721924132605846388297717366814603708748883959726779830251397911225206969738731896455310677193149338794976341686821914029040147595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-9558171146817883612312503926355109903040155531557535482621248576659546868451462298047187744386111430550298793906000273759385803043964 : Int) * (982695721924132605846388297717366814603708748883959726779830251397911225206969738731896455310677193149338794976341686821914029040147595 : Int) = (-19116342293635767224625007852710219806080311063115070965242497153319093736902924596094375488772222861100597587812000547518771606087928 : Int) * 1 * 982695721924132605846388297717366814603708748883959726779830251397911225206969738731896455310677193149338794976341686821914029040147595 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G000082P06LogY * q11EdgeS003G000082P06LogH0)) = N3.frac (-19116342293635767224625007852710219806080311063115070965242497153319093736902924596094375488772222861100597587812000547518771606087928) (982695721924132605846388297717366814603708748883959726779830251397911225206969738731896455310677193149338794976341686821914029040147595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1088920596403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2779422367792995116562877064295883104646729508910208795650196592268350430703433597434570849444530508618150718105826830881116026369844625398821041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3026570262392986661173314596302642807569487957465923864334668425417050369622584835738360700147496482710805611350739683152504281424892684543728329698785315523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10591031373 : Int) * (1991861118577342005442488100316454047199690075725760140462321432341209274874964813719032456082720893093667670083550572721 : Int) * (3026570262392986661173314596302642807569487957465923864334668425417050369622584835738360700147496482710805611350739683152504281424892684543728329698785315523 : Int) = (21095863597511502306592128217630736042004740387888271391909333014336044270959332994369373549577341661957613321490697646920228975933 : Int) * 1088920596403 * 2779422367792995116562877064295883104646729508910208795650196592268350430703433597434570849444530508618150718105826830881116026369844625398821041 := rfl
  have hBridge32 : ((-q11EdgeS003G000082P06LogY) * q11EdgeS003G000082P06LogP6) = N3.frac (21095863597511502306592128217630736042004740387888271391909333014336044270959332994369373549577341661957613321490697646920228975933) (3026570262392986661173314596302642807569487957465923864334668425417050369622584835738360700147496482710805611350739683152504281424892684543728329698785315523) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1088920596403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1088920596403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1185748065270665216538409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-10591031373 : Int) * (-10591031373 : Int) * (1185748065270665216538409 : Int) = (112169945543870265129 : Int) * 1088920596403 * 1088920596403 := rfl
  have hBridge37 : (q11EdgeS003G000082P06LogY * q11EdgeS003G000082P06LogY) = N3.frac (112169945543870265129) (1185748065270665216538409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G000082P06LogY ^ 2) = (q11EdgeS003G000082P06LogY * q11EdgeS003G000082P06LogY) := pow_two q11EdgeS003G000082P06LogY
  have hBridge39 : (q11EdgeS003G000082P06LogY ^ 2) = N3.frac (112169945543870265129) (1185748065270665216538409) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1185748065270665216538409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1185748065270665216538409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1185748065270665216538409 - (112169945543870265129 : Int) * 1) * (1185748065270665216538409 : Int) = (1185635895325121346273280 : Int) * 1 * 1185748065270665216538409 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G000082P06LogY ^ 2)) = N3.frac (1185635895325121346273280) (1185748065270665216538409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3026570262392986661173314596302642807569487957465923864334668425417050369622584835738360700147496482710805611350739683152504281424892684543728329698785315523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1185748065270665216538409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3026283953495286857974887302504802211413473540629236597217116932830380903244704978309424749355702482700241691832501950798668308313395304733587181769232220160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1185635895325121346273280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (21095863597511502306592128217630736042004740387888271391909333014336044270959332994369373549577341661957613321490697646920228975933 : Int) * 1185748065270665216538409 * (3026283953495286857974887302504802211413473540629236597217116932830380903244704978309424749355702482700241691832501950798668308313395304733587181769232220160 : Int) = (21095863597511502306592128217630736042004740387888271391909333014336044270959332994369373549577341661957613321490697646920228975933 : Int) * 3026570262392986661173314596302642807569487957465923864334668425417050369622584835738360700147496482710805611350739683152504281424892684543728329698785315523 * (1185635895325121346273280 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G000082P06LogY) * q11EdgeS003G000082P06LogP6) / ((1 : Rat) - (q11EdgeS003G000082P06LogY ^ 2))) = N3.frac (21095863597511502306592128217630736042004740387888271391909333014336044270959332994369373549577341661957613321490697646920228975933) (3026283953495286857974887302504802211413473540629236597217116932830380903244704978309424749355702482700241691832501950798668308313395304733587181769232220160) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3026283953495286857974887302504802211413473540629236597217116932830380903244704978309424749355702482700241691832501950798668308313395304733587181769232220160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1513141976747643428987443651252401105706736770314618298608558466415190451622352489154712374677851241350120845916250975399334154156697652366793590884616110080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (21095863597511502306592128217630736042004740387888271391909333014336044270959332994369373549577341661957613321490697646920228975933 : Int) * (1513141976747643428987443651252401105706736770314618298608558466415190451622352489154712374677851241350120845916250975399334154156697652366793590884616110080 : Int) = (21095863597511502306592128217630736042004740387888271391909333014336044270959332994369373549577341661957613321490697646920228975933 : Int) * 1 * 3026283953495286857974887302504802211413473540629236597217116932830380903244704978309424749355702482700241691832501950798668308313395304733587181769232220160 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G000082P06LogY) * q11EdgeS003G000082P06LogP6) / ((1 : Rat) - (q11EdgeS003G000082P06LogY ^ 2)))) = N3.frac (21095863597511502306592128217630736042004740387888271391909333014336044270959332994369373549577341661957613321490697646920228975933) (1513141976747643428987443651252401105706736770314618298608558466415190451622352489154712374677851241350120845916250975399334154156697652366793590884616110080) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G000082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G000082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G000082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G000082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1078329565031 : Int) * 549755813888 - (539164782515 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G000082P06LogUp - q11EdgeS003G000082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1078329565030 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (539164782515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1078329565030 : Int) = (1 : Int) * 1099511627776 * (539164782515 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G000082P06LogUp - q11EdgeS003G000082P06LogDown) / q11EdgeS003G000082P06LogDown) = N3.frac (1) (1078329565030) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (982695721924132605846388297717366814603708748883959726779830251397911225206969738731896455310677193149338794976341686821914029040147595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1513141976747643428987443651252401105706736770314618298608558466415190451622352489154712374677851241350120845916250975399334154156697652366793590884616110080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (23302386441913708806406632229286977027883746262845121798571800382793932954984228332982570570038909116791861027110265021149745974013143846448621299623088095232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-19116342293635767224625007852710219806080311063115070965242497153319093736902924596094375488772222861100597587812000547518771606087928 : Int) * 1513141976747643428987443651252401105706736770314618298608558466415190451622352489154712374677851241350120845916250975399334154156697652366793590884616110080 - (21095863597511502306592128217630736042004740387888271391909333014336044270959332994369373549577341661957613321490697646920228975933 : Int) * 982695721924132605846388297717366814603708748883959726779830251397911225206969738731896455310677193149338794976341686821914029040147595) * (23302386441913708806406632229286977027883746262845121798571800382793932954984228332982570570038909116791861027110265021149745974013143846448621299623088095232 : Int) = (-453300432213126532394153107289252581695295413648618096261496891609875621631610140941907601565802929546131545761252518561727012632124180105531339575982168645 : Int) * 982695721924132605846388297717366814603708748883959726779830251397911225206969738731896455310677193149338794976341686821914029040147595 * 1513141976747643428987443651252401105706736770314618298608558466415190451622352489154712374677851241350120845916250975399334154156697652366793590884616110080 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G000082P06LogY * q11EdgeS003G000082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G000082P06LogY) * q11EdgeS003G000082P06LogP6) / ((1 : Rat) - (q11EdgeS003G000082P06LogY ^ 2))))) = N3.frac (-453300432213126532394153107289252581695295413648618096261496891609875621631610140941907601565802929546131545761252518561727012632124180105531339575982168645) (23302386441913708806406632229286977027883746262845121798571800382793932954984228332982570570038909116791861027110265021149745974013143846448621299623088095232) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G000082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (23302386441913708806406632229286977027883746262845121798571800382793932954984228332982570570038909116791861027110265021149745974013143846448621299623088095232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (11111443730313162234500232805865753663961289531157074832235241118809668042652239004603657994288878019710474504046566496443627345091411517357168817340416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-453300432213126532394153107289252581695295413648618096261496891609875621631610140941907601565802929546131545761252518561727012632124180105531339575982168645 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 23302386441913708806406632229286977027883746262845121798571800382793932954984228332982570570038909116791861027110265021149745974013143846448621299623088095232) * (11111443730313162234500232805865753663961289531157074832235241118809668042652239004603657994288878019710474504046566496443627345091411517357168817340416000000000000000000000 : Int) = (7485715403708294161071609178045047946670592077944255920900823453663348122243443729386357805478364467307525924331327458912554044540408286335193348632001494248933303223481847 : Int) * 23302386441913708806406632229286977027883746262845121798571800382793932954984228332982570570038909116791861027110265021149745974013143846448621299623088095232 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G000082P06LogY * q11EdgeS003G000082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G000082P06LogY) * q11EdgeS003G000082P06LogP6) / ((1 : Rat) - (q11EdgeS003G000082P06LogY ^ 2))))) + ((q11EdgeS003G000082P06LogK : Rat) * L2.lo)) = N3.frac (7485715403708294161071609178045047946670592077944255920900823453663348122243443729386357805478364467307525924331327458912554044540408286335193348632001494248933303223481847) (11111443730313162234500232805865753663961289531157074832235241118809668042652239004603657994288878019710474504046566496443627345091411517357168817340416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (982695721924132605846388297717366814603708748883959726779830251397911225206969738731896455310677193149338794976341686821914029040147595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1513141976747643428987443651252401105706736770314618298608558466415190451622352489154712374677851241350120845916250975399334154156697652366793590884616110080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (116511932209568544032033161146434885139418731314225608992859001913969664774921141664912852850194545583959305135551325105748729870065719232243106498115440476160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-19116342293635767224625007852710219806080311063115070965242497153319093736902924596094375488772222861100597587812000547518771606087928 : Int) * 1513141976747643428987443651252401105706736770314618298608558466415190451622352489154712374677851241350120845916250975399334154156697652366793590884616110080 + (21095863597511502306592128217630736042004740387888271391909333014336044270959332994369373549577341661957613321490697646920228975933 : Int) * 982695721924132605846388297717366814603708748883959726779830251397911225206969738731896455310677193149338794976341686821914029040147595) * (116511932209568544032033161146434885139418731314225608992859001913969664774921141664912852850194545583959305135551325105748729870065719232243106498115440476160 : Int) = (-2266502161065632661970762287683268891705121853055344966174133989319358373364256350672253800078196919993376595922735957898019121688169390960219072164648549543 : Int) * 982695721924132605846388297717366814603708748883959726779830251397911225206969738731896455310677193149338794976341686821914029040147595 * 1513141976747643428987443651252401105706736770314618298608558466415190451622352489154712374677851241350120845916250975399334154156697652366793590884616110080 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G000082P06LogY * q11EdgeS003G000082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G000082P06LogY) * q11EdgeS003G000082P06LogP6) / ((1 : Rat) - (q11EdgeS003G000082P06LogY ^ 2))))) = N3.frac (-2266502161065632661970762287683268891705121853055344966174133989319358373364256350672253800078196919993376595922735957898019121688169390960219072164648549543) (116511932209568544032033161146434885139418731314225608992859001913969664774921141664912852850194545583959305135551325105748729870065719232243106498115440476160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (116511932209568544032033161146434885139418731314225608992859001913969664774921141664912852850194545583959305135551325105748729870065719232243106498115440476160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1078329565030 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (116511932209568544032033161146434885139418731314225608992859001913969664774921141664912852850194545583959305135551325105748729870065719232243106498115440476160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2266502161065632661970762287683268891705121853055344966174133989319358373364256350672253800078196919993376595922735957898019121688169390960219072164648549543 : Int) * 1078329565030 + (1 : Int) * 116511932209568544032033161146434885139418731314225608992859001913969664774921141664912852850194545583959305135551325105748729870065719232243106498115440476160) * (116511932209568544032033161146434885139418731314225608992859001913969664774921141664912852850194545583959305135551325105748729870065719232243106498115440476160 : Int) = (-2266502160957584124688630838460164990561743883904404184688932491066546435516307883600888018084848829430363883879485132465764743739456560730432750461274389671 : Int) * 116511932209568544032033161146434885139418731314225608992859001913969664774921141664912852850194545583959305135551325105748729870065719232243106498115440476160 * 1078329565030 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G000082P06LogY * q11EdgeS003G000082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G000082P06LogY) * q11EdgeS003G000082P06LogP6) / ((1 : Rat) - (q11EdgeS003G000082P06LogY ^ 2))))) + ((q11EdgeS003G000082P06LogUp - q11EdgeS003G000082P06LogDown) / q11EdgeS003G000082P06LogDown)) = N3.frac (-2266502160957584124688630838460164990561743883904404184688932491066546435516307883600888018084848829430363883879485132465764743739456560730432750461274389671) (116511932209568544032033161146434885139418731314225608992859001913969664774921141664912852850194545583959305135551325105748729870065719232243106498115440476160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G000082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (116511932209568544032033161146434885139418731314225608992859001913969664774921141664912852850194545583959305135551325105748729870065719232243106498115440476160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (11111443730313162234500232805865753663961289531157074832235241118809668042652239004603657994288878019710474504046566496443627345091411517357168817340416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2266502160957584124688630838460164990561743883904404184688932491066546435516307883600888018084848829430363883879485132465764743739456560730432750461274389671 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 116511932209568544032033161146434885139418731314225608992859001913969664774921141664912852850194545583959305135551325105748729870065719232243106498115440476160) * (11111443730313162234500232805865753663961289531157074832235241118809668042652239004603657994288878019710474504046566496443627345091411517357168817340416000000000000000000000 : Int) = (7485715403718598472575844124314623681948413270255077566805170939996914528649331507003108489693823047321297620210021230840085251105952001326092689956683937179750249872853513 : Int) * 116511932209568544032033161146434885139418731314225608992859001913969664774921141664912852850194545583959305135551325105748729870065719232243106498115440476160 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G000082P06LogY * q11EdgeS003G000082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G000082P06LogY) * q11EdgeS003G000082P06LogP6) / ((1 : Rat) - (q11EdgeS003G000082P06LogY ^ 2))))) + ((q11EdgeS003G000082P06LogUp - q11EdgeS003G000082P06LogDown) / q11EdgeS003G000082P06LogDown)) + ((q11EdgeS003G000082P06LogK : Rat) * L2.hi)) = N3.frac (7485715403718598472575844124314623681948413270255077566805170939996914528649331507003108489693823047321297620210021230840085251105952001326092689956683937179750249872853513) (11111443730313162234500232805865753663961289531157074832235241118809668042652239004603657994288878019710474504046566496443627345091411517357168817340416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (11111443730313162234500232805865753663961289531157074832235241118809668042652239004603657994288878019710474504046566496443627345091411517357168817340416000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (740734627143 : Int) * 11111443730313162234500232805865753663961289531157074832235241118809668042652239004603657994288878019710474504046566496443627345091411517357168817340416000000000000000000000 ≤ (7485715403708294161071609178045047946670592077944255920900823453663348122243443729386357805478364467307525924331327458912554044540408286335193348632001494248933303223481847 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5238225314282661452346325712697218043073988156469688390004382640432967952242251416016402437450428470315580247301919369471019154908819639300907081997470778907113501356982272 rfl
  have hInt115 : (7485715403708294161071609178045047946670592077944255920900823453663348122243443729386357805478364467307525924331327458912554044540408286335193348632001494248933303223481847 : Int) * 1099511627776 < ((740734627143 : Int)+1) * 11111443730313162234500232805865753663961289531157074832235241118809668042652239004603657994288878019710474504046566496443627345091411517357168817340416000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5873218416030500782153907093168535620887301374687386442230858478376700090409987588587255556838449549394894256744647126972608190182591878056261735342945221092886498643017727 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G000082P06LogY * q11EdgeS003G000082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G000082P06LogY) * q11EdgeS003G000082P06LogP6) / ((1 : Rat) - (q11EdgeS003G000082P06LogY ^ 2))))) + ((q11EdgeS003G000082P06LogK : Rat) * L2.lo))) = N3.frac (740734627143) 1099511627776 := root129_rdn_cert (740734627143 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (11111443730313162234500232805865753663961289531157074832235241118809668042652239004603657994288878019710474504046566496443627345091411517357168817340416000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((740734627145 : Int)-1) * 11111443730313162234500232805865753663961289531157074832235241118809668042652239004603657994288878019710474504046566496443627345091411517357168817340416000000000000000000000 < (7485715403718598472575844124314623681948413270255077566805170939996914528649331507003108489693823047321297620210021230840085251105952001326092689956683937179750249872853513 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5456491899101828108251208507060711127453341453617201851522655136351724027366655097113357256409208283423725551928482912945660313947355928011555217807819942843903112629977087 rfl
  have hInt119 : (7485715403718598472575844124314623681948413270255077566805170939996914528649331507003108489693823047321297620210021230840085251105952001326092689956683937179750249872853513 : Int) * 1099511627776 ≤ (740734627145 : Int) * 11111443730313162234500232805865753663961289531157074832235241118809668042652239004603657994288878019710474504046566496443627345091411517357168817340416000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5654951831211334126249024298805042536507948077539872980712585982457944015285583907490300737879669736286748952118083583497967031144055589345613599532596057156096887370022912 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G000082P06LogY * q11EdgeS003G000082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G000082P06LogY) * q11EdgeS003G000082P06LogP6) / ((1 : Rat) - (q11EdgeS003G000082P06LogY ^ 2))))) + ((q11EdgeS003G000082P06LogUp - q11EdgeS003G000082P06LogDown) / q11EdgeS003G000082P06LogDown)) + ((q11EdgeS003G000082P06LogK : Rat) * L2.hi))) = N3.frac (740734627145) 1099511627776 := root129_rup_cert (740734627145 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G000082P06LogPositive.lo = N3.frac (740734627143) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G000082P06LogPositive.hi = N3.frac (740734627145) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (740734627143 : Int) * 1099511627776 = (740734627143 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G000082P06LogY * q11EdgeS003G000082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G000082P06LogY) * q11EdgeS003G000082P06LogP6) / ((1 : Rat) - (q11EdgeS003G000082P06LogY ^ 2))))) + ((q11EdgeS003G000082P06LogK : Rat) * L2.lo))) = q11EdgeS003G000082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (740734627145 : Int) * 1099511627776 = (740734627145 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G000082P06LogY * q11EdgeS003G000082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G000082P06LogY) * q11EdgeS003G000082P06LogP6) / ((1 : Rat) - (q11EdgeS003G000082P06LogY ^ 2))))) + ((q11EdgeS003G000082P06LogUp - q11EdgeS003G000082P06LogDown) / q11EdgeS003G000082P06LogDown)) + ((q11EdgeS003G000082P06LogK : Rat) * L2.hi))) = q11EdgeS003G000082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G000082P06LogValue : QI := ⟨((740734627143 : Rat) / 1099511627776), ((740734627145 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G000082P06LogValue_exact : logI q11EdgeS003G000082P06LogArgument = q11EdgeS003G000082P06LogValue := by
  refine q11LogI082_exact q11EdgeS003G000082P06LogArgument q11EdgeS003G000082P06LogK q11EdgeS003G000082P06LogPositive q11EdgeS003G000082P06LogValue q11EdgeS003G000082P06LogK_exact q11EdgeS003G000082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P06LogArgument = N3.frac (49882897047054556338113027946810749821688401) (25431383460590469848806464288075360025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25431383460590469848806464288075360025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25431383460590469848806464288075360024999999 rfl
  have hInt7 : (0 : Int) * 25431383460590469848806464288075360025000000 < (49882897047054556338113027946810749821688401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49882897047054556338113027946810749821688400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G000082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G000082P06LogPositive.lo = N3.frac (740734627143) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G000082P06LogPositive.hi = N3.frac (740734627145) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G000082P06LogValue.lo = N3.frac (740734627143) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G000082P06LogValue.hi = N3.frac (740734627145) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (740734627143 : Int) * 1099511627776 = (740734627143 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G000082P06LogPositive.lo = q11EdgeS003G000082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (740734627145 : Int) * 1099511627776 = (740734627145 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G000082P06LogPositive.hi = q11EdgeS003G000082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G000082P06AtanMagnitude : Rat := ((6982594490013814007049 : Rat) / 1061259268550000000000)
def q11EdgeS003G000082P06AtanReduced : Rat := ((1061259268550000000000 : Rat) / 6982594490013814007049)
def q11EdgeS003G000082P06AtanRatio : Rat := ((-2737557415813814007049 : Rat) / 28991637228605256028196)
def q11EdgeS003G000082P06AtanDown : Rat := ((-6488888905 : Rat) / 68719476736)
def q11EdgeS003G000082P06AtanUp : Rat := ((-103822222479 : Rat) / 1099511627776)
def q11EdgeS003G000082P06AtanIndex : Nat := 1
theorem q11EdgeS003G000082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G000082P06AtanArgument = q11EdgeS003G000082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS003G000082P06AtanArgument = N3.frac (6982594490013814007049) (1061259268550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1061259268550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061259268549999999999 rfl
  have hInt5 : (0 : Int) * 1061259268550000000000 ≤ (6982594490013814007049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6982594490013814007049 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G000082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G000082P06AtanMagnitude = N3.frac (6982594490013814007049) (1061259268550000000000) := rfl
  have hInt8 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6982594490013814007049 : Int) * 1061259268550000000000 = (6982594490013814007049 : Int) * 1061259268550000000000 := rfl
  have hBridge11 : q11EdgeS003G000082P06AtanArgument = q11EdgeS003G000082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G000082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS003G000082P06AtanMagnitude = q11EdgeS003G000082P06AtanReduced := by
  have hBridge1 : q11EdgeS003G000082P06AtanMagnitude = N3.frac (6982594490013814007049) (1061259268550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1061259268550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061259268549999999999 rfl
  have hInt5 : (1 : Int) * 1061259268550000000000 < (6982594490013814007049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5921335221463814007048 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G000082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6982594490013814007049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6982594490013814007049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1061259268550000000000 * (6982594490013814007049 : Int) = (1061259268550000000000 : Int) * 1 * (6982594490013814007049 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G000082P06AtanMagnitude) = N3.frac (1061259268550000000000) (6982594490013814007049) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G000082P06AtanReduced = N3.frac (1061259268550000000000) (6982594490013814007049) := rfl
  have hInt14 : (6982594490013814007049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6982594490013814007049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1061259268550000000000 : Int) * 6982594490013814007049 = (1061259268550000000000 : Int) * 6982594490013814007049 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G000082P06AtanMagnitude) = q11EdgeS003G000082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G000082P06AtanIndex_exact : atIdx q11EdgeS003G000082P06AtanReduced = q11EdgeS003G000082P06AtanIndex := by
  have hBridge1 : q11EdgeS003G000082P06AtanReduced = N3.frac (1061259268550000000000) (6982594490013814007049) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (6982594490013814007049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6982594490013814007048 rfl
  have hInt12 : (1 : Int) * 6982594490013814007049 ≤ (1061259268550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1507479658386185992951 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G000082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (6982594490013814007049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6982594490013814007048 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1061259268550000000000 : Int) * 8 < (3 : Int) * 6982594490013814007049 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12457709321641442021146 rfl
  have hBridge25 : q11EdgeS003G000082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G000082P06AtanIndex]
theorem q11EdgeS003G000082P06AtanRatio_exact : (q11EdgeS003G000082P06AtanReduced - (q11EdgeS003G000082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS003G000082P06AtanReduced * ((q11EdgeS003G000082P06AtanIndex : Rat) / 4)) = q11EdgeS003G000082P06AtanRatio := by
  have hBridge1 : q11EdgeS003G000082P06AtanReduced = N3.frac (1061259268550000000000) (6982594490013814007049) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G000082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G000082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G000082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G000082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6982594490013814007049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27930377960055256028196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1061259268550000000000 : Int) * 4 - (1 : Int) * 6982594490013814007049) * (27930377960055256028196 : Int) = (-2737557415813814007049 : Int) * 6982594490013814007049 * 4 := rfl
  have hBridge16 : (q11EdgeS003G000082P06AtanReduced - ((q11EdgeS003G000082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-2737557415813814007049) (27930377960055256028196) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6982594490013814007049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6982594490013814007049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1061259268550000000000 : Int) * (1 : Int) * (6982594490013814007049 : Int) = (265314817137500000000 : Int) * 6982594490013814007049 * 4 := rfl
  have hBridge22 : (q11EdgeS003G000082P06AtanReduced * ((q11EdgeS003G000082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (265314817137500000000) (6982594490013814007049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6982594490013814007049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6982594490013814007049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 6982594490013814007049 + (265314817137500000000 : Int) * 1) * (6982594490013814007049 : Int) = (7247909307151314007049 : Int) * 1 * 6982594490013814007049 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G000082P06AtanReduced * ((q11EdgeS003G000082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (7247909307151314007049) (6982594490013814007049) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (27930377960055256028196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6982594490013814007049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28991637228605256028196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7247909307151314007049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-2737557415813814007049 : Int) * 6982594490013814007049 * (28991637228605256028196 : Int) = (-2737557415813814007049 : Int) * 27930377960055256028196 * (7247909307151314007049 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G000082P06AtanReduced - ((q11EdgeS003G000082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G000082P06AtanReduced * ((q11EdgeS003G000082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2737557415813814007049) (28991637228605256028196) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G000082P06AtanRatio = N3.frac (-2737557415813814007049) (28991637228605256028196) := rfl
  have hInt35 : (28991637228605256028196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (28991637228605256028196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-2737557415813814007049 : Int) * 28991637228605256028196 = (-2737557415813814007049 : Int) * 28991637228605256028196 := rfl
  have hBridge38 : ((q11EdgeS003G000082P06AtanReduced - ((q11EdgeS003G000082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G000082P06AtanReduced * ((q11EdgeS003G000082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G000082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G000082P06AtanDown_exact : rdn q11EdgeS003G000082P06AtanRatio = q11EdgeS003G000082P06AtanDown := by
  have hBridge1 : q11EdgeS003G000082P06AtanRatio = N3.frac (-2737557415813814007049) (28991637228605256028196) := rfl
  have hInt2 : 0 < (28991637228605256028196 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-103822222480 : Int) * 28991637228605256028196 ≤ (-2737557415813814007049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15998788819371136853056 rfl
  have hInt4 : (-2737557415813814007049 : Int) * 1099511627776 < ((-103822222480 : Int)+1) * 28991637228605256028196 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12992848409234119175139 rfl
  have hBridge5 : (rdn q11EdgeS003G000082P06AtanRatio) = N3.frac (-103822222480) 1099511627776 := root129_rdn_cert (-103822222480 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G000082P06AtanDown = N3.frac (-6488888905) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-103822222480 : Int) * 68719476736 = (-6488888905 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G000082P06AtanRatio) = q11EdgeS003G000082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G000082P06AtanUp_exact : rup q11EdgeS003G000082P06AtanRatio = q11EdgeS003G000082P06AtanUp := by
  have hBridge1 : q11EdgeS003G000082P06AtanRatio = N3.frac (-2737557415813814007049) (28991637228605256028196) := rfl
  have hInt2 : 0 < (28991637228605256028196 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-103822222479 : Int)-1) * 28991637228605256028196 < (-2737557415813814007049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15998788819371136853055 rfl
  have hInt4 : (-2737557415813814007049 : Int) * 1099511627776 ≤ (-103822222479 : Int) * 28991637228605256028196 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12992848409234119175140 rfl
  have hBridge5 : (rup q11EdgeS003G000082P06AtanRatio) = N3.frac (-103822222479) 1099511627776 := root129_rup_cert (-103822222479 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G000082P06AtanUp = N3.frac (-103822222479) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-103822222479 : Int) * 1099511627776 = (-103822222479 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G000082P06AtanRatio) = q11EdgeS003G000082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G000082P06AtanH0 : Rat := ((1622728553123978320265367527502958292162216893891958946028715073273250527733331573564643295566918741818358192593 : Rat) / (693 * 2 ^ 360))
def q11EdgeS003G000082P06AtanH1 : Rat := ((114270968364738786884758340943227339813132672410241987994778107929283351378631585443452671 : Rat) / (693 * 2 ^ 288))
def q11EdgeS003G000082P06AtanH2 : Rat := ((72519818847985364569293259096543718671123706892380659559643829507573 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS003G000082P06AtanH3 : Rat := ((2192574906093942784935561850016539938881977759 : Rat) / (693 * 2 ^ 144))
def q11EdgeS003G000082P06AtanH4 : Rat := ((51567080198573208459431 : Rat) / (99 * 2 ^ 72))
def q11EdgeS003G000082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G000082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G000082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G000082P06AtanP1 : Rat := ((42105679221432099025 : Rat) / (1 * 2 ^ 72))
def q11EdgeS003G000082P06AtanP2 : Rat := ((1772888222698138812717900428617405950625 : Rat) / (1 * 2 ^ 144))
def q11EdgeS003G000082P06AtanP3 : Rat := ((74648662800382707234491559262272965869405477672419260640625 : Rat) / (1 * 2 ^ 216))
def q11EdgeS003G000082P06AtanP4 : Rat := ((3143132650181765441264656758752261157365426288691191491788058842867159937890625 : Rat) / (1 * 2 ^ 288))
def q11EdgeS003G000082P06AtanP5 : Rat := ((132343735118963167566942360968641445452863353050194821149565293725726995992770467646884724619140625 : Rat) / (1 * 2 ^ 360))
def q11EdgeS003G000082P06AtanP6 : Rat := ((5572422857885241006597508338458594958809781443632747989190282679488881390884270998206541940897469486734777285400390625 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS003G000082P06AtanH6_exact : hsum (-q11EdgeS003G000082P06AtanDown ^ 2) 6 0 = q11EdgeS003G000082P06AtanH6 := by
  have hBridge1 : q11EdgeS003G000082P06AtanDown = N3.frac (-6488888905) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6488888905 : Int) * (-6488888905 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (42105679221432099025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G000082P06AtanDown * q11EdgeS003G000082P06AtanDown) = N3.frac (42105679221432099025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P06AtanDown ^ 2) = (q11EdgeS003G000082P06AtanDown * q11EdgeS003G000082P06AtanDown) := pow_two q11EdgeS003G000082P06AtanDown
  have hBridge8 : (q11EdgeS003G000082P06AtanDown ^ 2) = N3.frac (42105679221432099025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P06AtanDown ^ 2)) = N3.frac (-42105679221432099025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (42105679221432099025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G000082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G000082P06AtanH5_exact : hsum (-q11EdgeS003G000082P06AtanDown ^ 2) 5 1 = q11EdgeS003G000082P06AtanH5 := by
  have hBridge1 : q11EdgeS003G000082P06AtanDown = N3.frac (-6488888905) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6488888905 : Int) * (-6488888905 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (42105679221432099025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G000082P06AtanDown * q11EdgeS003G000082P06AtanDown) = N3.frac (42105679221432099025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P06AtanDown ^ 2) = (q11EdgeS003G000082P06AtanDown * q11EdgeS003G000082P06AtanDown) := pow_two q11EdgeS003G000082P06AtanDown
  have hBridge8 : (q11EdgeS003G000082P06AtanDown ^ 2) = N3.frac (42105679221432099025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P06AtanDown ^ 2)) = N3.frac (-42105679221432099025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (42105679221432099025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-42105679221432099025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G000082P06AtanDown ^ 2)) * q11EdgeS003G000082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G000082P06AtanDown ^ 2)) * q11EdgeS003G000082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G000082P06AtanDown ^ 2)) * q11EdgeS003G000082P06AtanH6)) = q11EdgeS003G000082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082P06AtanDown ^ 2) 5 0 q11EdgeS003G000082P06AtanH6 q11EdgeS003G000082P06AtanH5 q11EdgeS003G000082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_00d9e73dd21f658a : q11EdgeS003G000082P06AtanH4 = N3.frac (51567080198573208459431) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS003G000082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P06AtanH4_exact : hsum (-q11EdgeS003G000082P06AtanDown ^ 2) 4 2 = q11EdgeS003G000082P06AtanH4 := by
  have hBridge1 : q11EdgeS003G000082P06AtanDown = N3.frac (-6488888905) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6488888905 : Int) * (-6488888905 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (42105679221432099025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G000082P06AtanDown * q11EdgeS003G000082P06AtanDown) = N3.frac (42105679221432099025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P06AtanDown ^ 2) = (q11EdgeS003G000082P06AtanDown * q11EdgeS003G000082P06AtanDown) := pow_two q11EdgeS003G000082P06AtanDown
  have hBridge8 : (q11EdgeS003G000082P06AtanDown ^ 2) = N3.frac (42105679221432099025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P06AtanDown ^ 2)) = N3.frac (-42105679221432099025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (42105679221432099025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P06AtanH4 = N3.frac (51567080198573208459431) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_00d9e73dd21f658a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-42105679221432099025 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-42105679221432099025 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G000082P06AtanDown ^ 2)) * q11EdgeS003G000082P06AtanH5) = N3.frac (-42105679221432099025) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-42105679221432099025 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51567080198573208459431 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G000082P06AtanDown ^ 2)) * q11EdgeS003G000082P06AtanH5)) = N3.frac (51567080198573208459431) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51567080198573208459431 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51567080198573208459431 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G000082P06AtanDown ^ 2)) * q11EdgeS003G000082P06AtanH5)) = q11EdgeS003G000082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082P06AtanDown ^ 2) 4 1 q11EdgeS003G000082P06AtanH5 q11EdgeS003G000082P06AtanH4 q11EdgeS003G000082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3375c135d123d3c3 : q11EdgeS003G000082P06AtanH3 = N3.frac (2192574906093942784935561850016539938881977759) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS003G000082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P06AtanH3_exact : hsum (-q11EdgeS003G000082P06AtanDown ^ 2) 3 3 = q11EdgeS003G000082P06AtanH3 := by
  have hBridge1 : q11EdgeS003G000082P06AtanDown = N3.frac (-6488888905) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6488888905 : Int) * (-6488888905 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (42105679221432099025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G000082P06AtanDown * q11EdgeS003G000082P06AtanDown) = N3.frac (42105679221432099025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P06AtanDown ^ 2) = (q11EdgeS003G000082P06AtanDown * q11EdgeS003G000082P06AtanDown) := pow_two q11EdgeS003G000082P06AtanDown
  have hBridge8 : (q11EdgeS003G000082P06AtanDown ^ 2) = N3.frac (42105679221432099025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P06AtanDown ^ 2)) = N3.frac (-42105679221432099025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (42105679221432099025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P06AtanH3 = N3.frac (2192574906093942784935561850016539938881977759) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_3375c135d123d3c3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082P06AtanH4 = N3.frac (51567080198573208459431) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_00d9e73dd21f658a
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-42105679221432099025 : Int) * (51567080198573208459431 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-2171266937226986582353465567949692887154775 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082P06AtanDown ^ 2)) * q11EdgeS003G000082P06AtanH4) = N3.frac (-2171266937226986582353465567949692887154775) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-2171266937226986582353465567949692887154775 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2192574906093942784935561850016539938881977759 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G000082P06AtanDown ^ 2)) * q11EdgeS003G000082P06AtanH4)) = N3.frac (2192574906093942784935561850016539938881977759) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2192574906093942784935561850016539938881977759 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2192574906093942784935561850016539938881977759 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G000082P06AtanDown ^ 2)) * q11EdgeS003G000082P06AtanH4)) = q11EdgeS003G000082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082P06AtanDown ^ 2) 3 2 q11EdgeS003G000082P06AtanH4 q11EdgeS003G000082P06AtanH3 q11EdgeS003G000082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9643cac1b18e4407 : q11EdgeS003G000082P06AtanH2 = N3.frac (72519818847985364569293259096543718671123706892380659559643829507573) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS003G000082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P06AtanH2_exact : hsum (-q11EdgeS003G000082P06AtanDown ^ 2) 2 4 = q11EdgeS003G000082P06AtanH2 := by
  have hBridge1 : q11EdgeS003G000082P06AtanDown = N3.frac (-6488888905) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6488888905 : Int) * (-6488888905 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (42105679221432099025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G000082P06AtanDown * q11EdgeS003G000082P06AtanDown) = N3.frac (42105679221432099025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P06AtanDown ^ 2) = (q11EdgeS003G000082P06AtanDown * q11EdgeS003G000082P06AtanDown) := pow_two q11EdgeS003G000082P06AtanDown
  have hBridge8 : (q11EdgeS003G000082P06AtanDown ^ 2) = N3.frac (42105679221432099025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P06AtanDown ^ 2)) = N3.frac (-42105679221432099025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (42105679221432099025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P06AtanH2 = N3.frac (72519818847985364569293259096543718671123706892380659559643829507573) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_9643cac1b18e4407
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082P06AtanH3 = N3.frac (2192574906093942784935561850016539938881977759) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_3375c135d123d3c3
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-42105679221432099025 : Int) * (2192574906093942784935561850016539938881977759 : Int) * (((693 * 2 ^ 216 : Nat) : Int) : Int) = (-92319855664953162472786817647978185174118844039974907918735584975 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082P06AtanDown ^ 2)) * q11EdgeS003G000082P06AtanH3) = N3.frac (-92319855664953162472786817647978185174118844039974907918735584975) (((693 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 216 : Nat) : Int) + (-92319855664953162472786817647978185174118844039974907918735584975 : Int) * 5) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (72519818847985364569293259096543718671123706892380659559643829507573 : Int) * 5 * ((693 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G000082P06AtanDown ^ 2)) * q11EdgeS003G000082P06AtanH3)) = N3.frac (72519818847985364569293259096543718671123706892380659559643829507573) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (72519818847985364569293259096543718671123706892380659559643829507573 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (72519818847985364569293259096543718671123706892380659559643829507573 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G000082P06AtanDown ^ 2)) * q11EdgeS003G000082P06AtanH3)) = q11EdgeS003G000082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082P06AtanDown ^ 2) 2 3 q11EdgeS003G000082P06AtanH3 q11EdgeS003G000082P06AtanH2 q11EdgeS003G000082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1186d606eb85ec5e : q11EdgeS003G000082P06AtanH1 = N3.frac (114270968364738786884758340943227339813132672410241987994778107929283351378631585443452671) (((693 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS003G000082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P06AtanH1_exact : hsum (-q11EdgeS003G000082P06AtanDown ^ 2) 1 5 = q11EdgeS003G000082P06AtanH1 := by
  have hBridge1 : q11EdgeS003G000082P06AtanDown = N3.frac (-6488888905) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6488888905 : Int) * (-6488888905 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (42105679221432099025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G000082P06AtanDown * q11EdgeS003G000082P06AtanDown) = N3.frac (42105679221432099025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P06AtanDown ^ 2) = (q11EdgeS003G000082P06AtanDown * q11EdgeS003G000082P06AtanDown) := pow_two q11EdgeS003G000082P06AtanDown
  have hBridge8 : (q11EdgeS003G000082P06AtanDown ^ 2) = N3.frac (42105679221432099025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P06AtanDown ^ 2)) = N3.frac (-42105679221432099025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (42105679221432099025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P06AtanH1 = N3.frac (114270968364738786884758340943227339813132672410241987994778107929283351378631585443452671) (((693 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_1186d606eb85ec5e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082P06AtanH2 = N3.frac (72519818847985364569293259096543718671123706892380659559643829507573) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_9643cac1b18e4407
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-42105679221432099025 : Int) * (72519818847985364569293259096543718671123706892380659559643829507573 : Int) * (((693 * 2 ^ 288 : Nat) : Int) : Int) = (-610699245921927453134958378688274250072698423945334733969070733036492431263624304683265 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082P06AtanDown ^ 2)) * q11EdgeS003G000082P06AtanH2) = N3.frac (-610699245921927453134958378688274250072698423945334733969070733036492431263624304683265) (((693 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 288 : Nat) : Int) + (-610699245921927453134958378688274250072698423945334733969070733036492431263624304683265 : Int) * 3) * (((693 * 2 ^ 288 : Nat) : Int) : Int) = (114270968364738786884758340943227339813132672410241987994778107929283351378631585443452671 : Int) * 3 * ((693 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G000082P06AtanDown ^ 2)) * q11EdgeS003G000082P06AtanH2)) = N3.frac (114270968364738786884758340943227339813132672410241987994778107929283351378631585443452671) (((693 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (114270968364738786884758340943227339813132672410241987994778107929283351378631585443452671 : Int) * ((693 * 2 ^ 288 : Nat) : Int) = (114270968364738786884758340943227339813132672410241987994778107929283351378631585443452671 : Int) * ((693 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G000082P06AtanDown ^ 2)) * q11EdgeS003G000082P06AtanH2)) = q11EdgeS003G000082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082P06AtanDown ^ 2) 1 4 q11EdgeS003G000082P06AtanH2 q11EdgeS003G000082P06AtanH1 q11EdgeS003G000082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_77e64fafcc9c7d4c : q11EdgeS003G000082P06AtanH0 = N3.frac (1622728553123978320265367527502958292162216893891958946028715073273250527733331573564643295566918741818358192593) (((693 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS003G000082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P06AtanH0_exact : hsum (-q11EdgeS003G000082P06AtanDown ^ 2) 0 6 = q11EdgeS003G000082P06AtanH0 := by
  have hBridge1 : q11EdgeS003G000082P06AtanDown = N3.frac (-6488888905) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6488888905 : Int) * (-6488888905 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (42105679221432099025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G000082P06AtanDown * q11EdgeS003G000082P06AtanDown) = N3.frac (42105679221432099025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P06AtanDown ^ 2) = (q11EdgeS003G000082P06AtanDown * q11EdgeS003G000082P06AtanDown) := pow_two q11EdgeS003G000082P06AtanDown
  have hBridge8 : (q11EdgeS003G000082P06AtanDown ^ 2) = N3.frac (42105679221432099025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P06AtanDown ^ 2)) = N3.frac (-42105679221432099025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (42105679221432099025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P06AtanH0 = N3.frac (1622728553123978320265367527502958292162216893891958946028715073273250527733331573564643295566918741818358192593) (((693 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_77e64fafcc9c7d4c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082P06AtanH1 = N3.frac (114270968364738786884758340943227339813132672410241987994778107929283351378631585443452671) (((693 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_1186d606eb85ec5e
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-42105679221432099025 : Int) * (114270968364738786884758340943227339813132672410241987994778107929283351378631585443452671 : Int) * (((693 * 2 ^ 360 : Nat) : Int) : Int) = (-4811456738288106662042526072052267809131112501506724371437569998570326671092077755700110313725969382772745775 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082P06AtanDown ^ 2)) * q11EdgeS003G000082P06AtanH1) = N3.frac (-4811456738288106662042526072052267809131112501506724371437569998570326671092077755700110313725969382772745775) (((693 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 360 : Nat) : Int) + (-4811456738288106662042526072052267809131112501506724371437569998570326671092077755700110313725969382772745775 : Int) * 1) * (((693 * 2 ^ 360 : Nat) : Int) : Int) = (1622728553123978320265367527502958292162216893891958946028715073273250527733331573564643295566918741818358192593 : Int) * 1 * ((693 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G000082P06AtanDown ^ 2)) * q11EdgeS003G000082P06AtanH1)) = N3.frac (1622728553123978320265367527502958292162216893891958946028715073273250527733331573564643295566918741818358192593) (((693 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1622728553123978320265367527502958292162216893891958946028715073273250527733331573564643295566918741818358192593 : Int) * ((693 * 2 ^ 360 : Nat) : Int) = (1622728553123978320265367527502958292162216893891958946028715073273250527733331573564643295566918741818358192593 : Int) * ((693 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G000082P06AtanDown ^ 2)) * q11EdgeS003G000082P06AtanH1)) = q11EdgeS003G000082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082P06AtanDown ^ 2) 0 5 q11EdgeS003G000082P06AtanH1 q11EdgeS003G000082P06AtanH0 q11EdgeS003G000082P06AtanH1_exact hBridge33
theorem q11EdgeS003G000082P06AtanP0_exact : (q11EdgeS003G000082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G000082P06AtanP0 := by
  have hBridge1 : q11EdgeS003G000082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G000082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0f551d1d8671d63c : q11EdgeS003G000082P06AtanP1 = N3.frac (42105679221432099025) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS003G000082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P06AtanP1_exact : (q11EdgeS003G000082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G000082P06AtanP1 := by
  have hBridge1 : q11EdgeS003G000082P06AtanP1 = N3.frac (42105679221432099025) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_0f551d1d8671d63c
  have hBridge2 : q11EdgeS003G000082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G000082P06AtanDown = N3.frac (-6488888905) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6488888905 : Int) * (-6488888905 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (42105679221432099025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G000082P06AtanDown * q11EdgeS003G000082P06AtanDown) = N3.frac (42105679221432099025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P06AtanDown ^ 2) = (q11EdgeS003G000082P06AtanDown * q11EdgeS003G000082P06AtanDown) := pow_two q11EdgeS003G000082P06AtanDown
  have hBridge10 : (q11EdgeS003G000082P06AtanDown ^ 2) = N3.frac (42105679221432099025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (42105679221432099025 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (42105679221432099025 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P06AtanP0 * (q11EdgeS003G000082P06AtanDown ^ 2)) = N3.frac (42105679221432099025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42105679221432099025 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (42105679221432099025 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082P06AtanP0 * (q11EdgeS003G000082P06AtanDown ^ 2)) = q11EdgeS003G000082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P06AtanDown ^ 2) 0 q11EdgeS003G000082P06AtanP0 q11EdgeS003G000082P06AtanP1 q11EdgeS003G000082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_494c8a5b0c336ecb : q11EdgeS003G000082P06AtanP2 = N3.frac (1772888222698138812717900428617405950625) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS003G000082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P06AtanP2_exact : (q11EdgeS003G000082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G000082P06AtanP2 := by
  have hBridge1 : q11EdgeS003G000082P06AtanP2 = N3.frac (1772888222698138812717900428617405950625) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_494c8a5b0c336ecb
  have hBridge2 : q11EdgeS003G000082P06AtanP1 = N3.frac (42105679221432099025) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_0f551d1d8671d63c
  have hBridge3 : q11EdgeS003G000082P06AtanDown = N3.frac (-6488888905) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6488888905 : Int) * (-6488888905 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (42105679221432099025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G000082P06AtanDown * q11EdgeS003G000082P06AtanDown) = N3.frac (42105679221432099025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P06AtanDown ^ 2) = (q11EdgeS003G000082P06AtanDown * q11EdgeS003G000082P06AtanDown) := pow_two q11EdgeS003G000082P06AtanDown
  have hBridge10 : (q11EdgeS003G000082P06AtanDown ^ 2) = N3.frac (42105679221432099025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42105679221432099025 : Int) * (42105679221432099025 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (1772888222698138812717900428617405950625 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P06AtanP1 * (q11EdgeS003G000082P06AtanDown ^ 2)) = N3.frac (1772888222698138812717900428617405950625) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1772888222698138812717900428617405950625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (1772888222698138812717900428617405950625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082P06AtanP1 * (q11EdgeS003G000082P06AtanDown ^ 2)) = q11EdgeS003G000082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P06AtanDown ^ 2) 1 q11EdgeS003G000082P06AtanP1 q11EdgeS003G000082P06AtanP2 q11EdgeS003G000082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a59b6b0c59f0b88d : q11EdgeS003G000082P06AtanP3 = N3.frac (74648662800382707234491559262272965869405477672419260640625) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS003G000082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P06AtanP3_exact : (q11EdgeS003G000082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G000082P06AtanP3 := by
  have hBridge1 : q11EdgeS003G000082P06AtanP3 = N3.frac (74648662800382707234491559262272965869405477672419260640625) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_a59b6b0c59f0b88d
  have hBridge2 : q11EdgeS003G000082P06AtanP2 = N3.frac (1772888222698138812717900428617405950625) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_494c8a5b0c336ecb
  have hBridge3 : q11EdgeS003G000082P06AtanDown = N3.frac (-6488888905) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6488888905 : Int) * (-6488888905 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (42105679221432099025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G000082P06AtanDown * q11EdgeS003G000082P06AtanDown) = N3.frac (42105679221432099025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P06AtanDown ^ 2) = (q11EdgeS003G000082P06AtanDown * q11EdgeS003G000082P06AtanDown) := pow_two q11EdgeS003G000082P06AtanDown
  have hBridge10 : (q11EdgeS003G000082P06AtanDown ^ 2) = N3.frac (42105679221432099025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1772888222698138812717900428617405950625 : Int) * (42105679221432099025 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (74648662800382707234491559262272965869405477672419260640625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P06AtanP2 * (q11EdgeS003G000082P06AtanDown ^ 2)) = N3.frac (74648662800382707234491559262272965869405477672419260640625) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74648662800382707234491559262272965869405477672419260640625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (74648662800382707234491559262272965869405477672419260640625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082P06AtanP2 * (q11EdgeS003G000082P06AtanDown ^ 2)) = q11EdgeS003G000082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P06AtanDown ^ 2) 2 q11EdgeS003G000082P06AtanP2 q11EdgeS003G000082P06AtanP3 q11EdgeS003G000082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e4b68b1f7e0e4c5f : q11EdgeS003G000082P06AtanP4 = N3.frac (3143132650181765441264656758752261157365426288691191491788058842867159937890625) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS003G000082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P06AtanP4_exact : (q11EdgeS003G000082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G000082P06AtanP4 := by
  have hBridge1 : q11EdgeS003G000082P06AtanP4 = N3.frac (3143132650181765441264656758752261157365426288691191491788058842867159937890625) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_e4b68b1f7e0e4c5f
  have hBridge2 : q11EdgeS003G000082P06AtanP3 = N3.frac (74648662800382707234491559262272965869405477672419260640625) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_a59b6b0c59f0b88d
  have hBridge3 : q11EdgeS003G000082P06AtanDown = N3.frac (-6488888905) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6488888905 : Int) * (-6488888905 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (42105679221432099025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G000082P06AtanDown * q11EdgeS003G000082P06AtanDown) = N3.frac (42105679221432099025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P06AtanDown ^ 2) = (q11EdgeS003G000082P06AtanDown * q11EdgeS003G000082P06AtanDown) := pow_two q11EdgeS003G000082P06AtanDown
  have hBridge10 : (q11EdgeS003G000082P06AtanDown ^ 2) = N3.frac (42105679221432099025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (74648662800382707234491559262272965869405477672419260640625 : Int) * (42105679221432099025 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (3143132650181765441264656758752261157365426288691191491788058842867159937890625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P06AtanP3 * (q11EdgeS003G000082P06AtanDown ^ 2)) = N3.frac (3143132650181765441264656758752261157365426288691191491788058842867159937890625) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3143132650181765441264656758752261157365426288691191491788058842867159937890625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (3143132650181765441264656758752261157365426288691191491788058842867159937890625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082P06AtanP3 * (q11EdgeS003G000082P06AtanDown ^ 2)) = q11EdgeS003G000082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P06AtanDown ^ 2) 3 q11EdgeS003G000082P06AtanP3 q11EdgeS003G000082P06AtanP4 q11EdgeS003G000082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7891f8cabffa9646 : q11EdgeS003G000082P06AtanP5 = N3.frac (132343735118963167566942360968641445452863353050194821149565293725726995992770467646884724619140625) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS003G000082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P06AtanP5_exact : (q11EdgeS003G000082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G000082P06AtanP5 := by
  have hBridge1 : q11EdgeS003G000082P06AtanP5 = N3.frac (132343735118963167566942360968641445452863353050194821149565293725726995992770467646884724619140625) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_7891f8cabffa9646
  have hBridge2 : q11EdgeS003G000082P06AtanP4 = N3.frac (3143132650181765441264656758752261157365426288691191491788058842867159937890625) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_e4b68b1f7e0e4c5f
  have hBridge3 : q11EdgeS003G000082P06AtanDown = N3.frac (-6488888905) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6488888905 : Int) * (-6488888905 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (42105679221432099025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G000082P06AtanDown * q11EdgeS003G000082P06AtanDown) = N3.frac (42105679221432099025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P06AtanDown ^ 2) = (q11EdgeS003G000082P06AtanDown * q11EdgeS003G000082P06AtanDown) := pow_two q11EdgeS003G000082P06AtanDown
  have hBridge10 : (q11EdgeS003G000082P06AtanDown ^ 2) = N3.frac (42105679221432099025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3143132650181765441264656758752261157365426288691191491788058842867159937890625 : Int) * (42105679221432099025 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (132343735118963167566942360968641445452863353050194821149565293725726995992770467646884724619140625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P06AtanP4 * (q11EdgeS003G000082P06AtanDown ^ 2)) = N3.frac (132343735118963167566942360968641445452863353050194821149565293725726995992770467646884724619140625) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (132343735118963167566942360968641445452863353050194821149565293725726995992770467646884724619140625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (132343735118963167566942360968641445452863353050194821149565293725726995992770467646884724619140625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082P06AtanP4 * (q11EdgeS003G000082P06AtanDown ^ 2)) = q11EdgeS003G000082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P06AtanDown ^ 2) 4 q11EdgeS003G000082P06AtanP4 q11EdgeS003G000082P06AtanP5 q11EdgeS003G000082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_28fdc4eb172d313a : q11EdgeS003G000082P06AtanP6 = N3.frac (5572422857885241006597508338458594958809781443632747989190282679488881390884270998206541940897469486734777285400390625) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS003G000082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P06AtanP6_exact : (q11EdgeS003G000082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G000082P06AtanP6 := by
  have hBridge1 : q11EdgeS003G000082P06AtanP6 = N3.frac (5572422857885241006597508338458594958809781443632747989190282679488881390884270998206541940897469486734777285400390625) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_28fdc4eb172d313a
  have hBridge2 : q11EdgeS003G000082P06AtanP5 = N3.frac (132343735118963167566942360968641445452863353050194821149565293725726995992770467646884724619140625) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_7891f8cabffa9646
  have hBridge3 : q11EdgeS003G000082P06AtanDown = N3.frac (-6488888905) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6488888905 : Int) * (-6488888905 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (42105679221432099025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G000082P06AtanDown * q11EdgeS003G000082P06AtanDown) = N3.frac (42105679221432099025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P06AtanDown ^ 2) = (q11EdgeS003G000082P06AtanDown * q11EdgeS003G000082P06AtanDown) := pow_two q11EdgeS003G000082P06AtanDown
  have hBridge10 : (q11EdgeS003G000082P06AtanDown ^ 2) = N3.frac (42105679221432099025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (132343735118963167566942360968641445452863353050194821149565293725726995992770467646884724619140625 : Int) * (42105679221432099025 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (5572422857885241006597508338458594958809781443632747989190282679488881390884270998206541940897469486734777285400390625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P06AtanP5 * (q11EdgeS003G000082P06AtanDown ^ 2)) = N3.frac (5572422857885241006597508338458594958809781443632747989190282679488881390884270998206541940897469486734777285400390625) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5572422857885241006597508338458594958809781443632747989190282679488881390884270998206541940897469486734777285400390625 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (5572422857885241006597508338458594958809781443632747989190282679488881390884270998206541940897469486734777285400390625 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082P06AtanP5 * (q11EdgeS003G000082P06AtanDown ^ 2)) = q11EdgeS003G000082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P06AtanDown ^ 2) 5 q11EdgeS003G000082P06AtanP5 q11EdgeS003G000082P06AtanP6 q11EdgeS003G000082P06AtanP5_exact hBridge19
def q11EdgeS003G000082P06AtanSeries : QI := ⟨((-646426656239222746270132891118464771174609454222608775663219716085727359439886710459069981680231327278415049604801889872049260143691946275970045 : Rat) / (9009 * 2 ^ 468)), ((-646426656232927884809210176945045775045703110370724728184382855302347745815542559402654717869631628795277393676915902130528674419132148506354691 : Rat) / (9009 * 2 ^ 468))⟩
def q11EdgeS003G000082P06AtanShifted : QI := ⟨((493830925598060399857694319225088670397741868956369339200343317999022219103012130231901519545190003192508889158721076812774221094844971834739256936818858705119 : Rat) / (4295825958251953125 * 2 ^ 468)), ((493830925601062023714551168110617152448497163380819635290594854003181393450482404057428556638404566045638878864423716477952486607386657576561803239368098922273 : Rat) / (4295825958251953125 * 2 ^ 468))⟩
def q11EdgeS003G000082P06AtanPositive : QI := ⟨((4649026986922494690048059897058832491377137783251860710808066191374964436011431292689639046471574506879806591556223702542997048012988773196248578374737090494687 : Rat) / (4295825958251953125 * 2 ^ 468)), ((4649026986925496313921286971112308779620290223139468589023297614925203731371591429526212031931323074461050719201627082113517587418407588930579157742466804301601 : Rat) / (4295825958251953125 * 2 ^ 468))⟩
def q11EdgeS003G000082P06AtanValue : QI := ⟨((780633616447 : Rat) / 549755813888), ((12197400257 : Rat) / 8589934592)⟩
private theorem root158SharedFracBridge_f55eda2979808d6f : q11EdgeS003G000082P06AtanSeries.lo = N3.frac (-646426656239222746270132891118464771174609454222608775663219716085727359439886710459069981680231327278415049604801889872049260143691946275970045) (((9009 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G000082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e3aced17916013f9 : q11EdgeS003G000082P06AtanSeries.hi = N3.frac (-646426656232927884809210176945045775045703110370724728184382855302347745815542559402654717869631628795277393676915902130528674419132148506354691) (((9009 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G000082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P06AtanSeries_exact : atser q11EdgeS003G000082P06AtanRatio = q11EdgeS003G000082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G000082P06AtanRatio q11EdgeS003G000082P06AtanDown q11EdgeS003G000082P06AtanUp q11EdgeS003G000082P06AtanH0 q11EdgeS003G000082P06AtanP6 q11EdgeS003G000082P06AtanSeries
    q11EdgeS003G000082P06AtanDown_exact q11EdgeS003G000082P06AtanUp_exact q11EdgeS003G000082P06AtanH0_exact q11EdgeS003G000082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P06AtanDown = N3.frac (-6488888905) (68719476736) := rfl
  have hBridge5 : q11EdgeS003G000082P06AtanUp = N3.frac (-103822222479) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G000082P06AtanH0 = N3.frac (1622728553123978320265367527502958292162216893891958946028715073273250527733331573564643295566918741818358192593) (((693 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_77e64fafcc9c7d4c
  have hBridge7 : q11EdgeS003G000082P06AtanP6 = N3.frac (5572422857885241006597508338458594958809781443632747989190282679488881390884270998206541940897469486734777285400390625) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_28fdc4eb172d313a
  have hInt8 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-6488888905 : Int) * 1 < (0 : Int) * 68719476736 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6488888904 rfl
  have hBridge11 : q11EdgeS003G000082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-6488888905 : Int) * (1622728553123978320265367527502958292162216893891958946028715073273250527733331573564643295566918741818358192593 : Int) * (((693 * 2 ^ 396 : Nat) : Int) : Int) = (-10529705304192886011830480004961228416689157662979094673601223050369057382694210046389805180886814708821704001232570880665 : Int) * 68719476736 * ((693 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G000082P06AtanDown * q11EdgeS003G000082P06AtanH0) = N3.frac (-10529705304192886011830480004961228416689157662979094673601223050369057382694210046389805180886814708821704001232570880665) (((693 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G000082P06AtanDown) = N3.frac (6488888905) (68719476736) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-6488888905) (68719476736))
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (6488888905 : Int) * (5572422857885241006597508338458594958809781443632747989190282679488881390884270998206541940897469486734777285400390625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (36158832856499932130961603658068961630109722815063421321717885212749073528169914219275704898706755495049341004880613209228515625 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G000082P06AtanDown) * q11EdgeS003G000082P06AtanP6) = N3.frac (36158832856499932130961603658068961630109722815063421321717885212749073528169914219275704898706755495049341004880613209228515625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (36158832856499932130961603658068961630109722815063421321717885212749073528169914219275704898706755495049341004880613209228515625 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (36158832856499932130961603658068961630109722815063421321717885212749073528169914219275704898706755495049341004880613209228515625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G000082P06AtanDown) * q11EdgeS003G000082P06AtanP6) / (13 : Rat)) = N3.frac (36158832856499932130961603658068961630109722815063421321717885212749073528169914219275704898706755495049341004880613209228515625) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-10529705304192886011830480004961228416689157662979094673601223050369057382694210046389805180886814708821704001232570880665 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (36158832856499932130961603658068961630109722815063421321717885212749073528169914219275704898706755495049341004880613209228515625 : Int) * ((693 * 2 ^ 396 : Nat) : Int)) * (((9009 * 2 ^ 468 : Nat) : Int) : Int) = (-646426656239222746270132891118464771174609454222608775663219716085727359439886710459069981680231327278415049604801889872049260143691946275970045 : Int) * ((693 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G000082P06AtanDown * q11EdgeS003G000082P06AtanH0) - (((-q11EdgeS003G000082P06AtanDown) * q11EdgeS003G000082P06AtanP6) / (13 : Rat))) = N3.frac (-646426656239222746270132891118464771174609454222608775663219716085727359439886710459069981680231327278415049604801889872049260143691946275970045) (((9009 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-10529705304192886011830480004961228416689157662979094673601223050369057382694210046389805180886814708821704001232570880665 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (36158832856499932130961603658068961630109722815063421321717885212749073528169914219275704898706755495049341004880613209228515625 : Int) * ((693 * 2 ^ 396 : Nat) : Int)) * (((9009 * 2 ^ 468 : Nat) : Int) : Int) = (-646426656239172630127793782212531258391939370641789443587398038183775458450981840243159938179123411151425442041685751485416495613783955553313795 : Int) * ((693 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G000082P06AtanDown * q11EdgeS003G000082P06AtanH0) + (((-q11EdgeS003G000082P06AtanDown) * q11EdgeS003G000082P06AtanP6) / (13 : Rat))) = N3.frac (-646426656239172630127793782212531258391939370641789443587398038183775458450981840243159938179123411151425442041685751485416495613783955553313795) (((9009 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-103822222479 : Int) * 68719476736 - (-6488888905 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge44 : (q11EdgeS003G000082P06AtanUp - q11EdgeS003G000082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-646426656239172630127793782212531258391939370641789443587398038183775458450981840243159938179123411151425442041685751485416495613783955553313795 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 468 : Nat) : Int)) * (((9009 * 2 ^ 468 : Nat) : Int) : Int) = (-646426656232927884809210176945045775045703110370724728184382855302347745815542559402654717869631628795277393676915902130528674419132148506354691 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G000082P06AtanDown * q11EdgeS003G000082P06AtanH0) + (((-q11EdgeS003G000082P06AtanDown) * q11EdgeS003G000082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G000082P06AtanUp - q11EdgeS003G000082P06AtanDown)) = N3.frac (-646426656232927884809210176945045775045703110370724728184382855302347745815542559402654717869631628795277393676915902130528674419132148506354691) (((9009 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G000082P06AtanSeries.lo = N3.frac (-646426656239222746270132891118464771174609454222608775663219716085727359439886710459069981680231327278415049604801889872049260143691946275970045) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f55eda2979808d6f
  have hBridge53 : q11EdgeS003G000082P06AtanSeries.hi = N3.frac (-646426656232927884809210176945045775045703110370724728184382855302347745815542559402654717869631628795277393676915902130528674419132148506354691) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e3aced17916013f9
  have hInt54 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-646426656239222746270132891118464771174609454222608775663219716085727359439886710459069981680231327278415049604801889872049260143691946275970045 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) = (-646426656239222746270132891118464771174609454222608775663219716085727359439886710459069981680231327278415049604801889872049260143691946275970045 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G000082P06AtanDown * q11EdgeS003G000082P06AtanH0) - (((-q11EdgeS003G000082P06AtanDown) * q11EdgeS003G000082P06AtanP6) / (13 : Rat))) = q11EdgeS003G000082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-646426656232927884809210176945045775045703110370724728184382855302347745815542559402654717869631628795277393676915902130528674419132148506354691 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) = (-646426656232927884809210176945045775045703110370724728184382855302347745815542559402654717869631628795277393676915902130528674419132148506354691 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G000082P06AtanDown * q11EdgeS003G000082P06AtanH0) + (((-q11EdgeS003G000082P06AtanDown) * q11EdgeS003G000082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G000082P06AtanUp - q11EdgeS003G000082P06AtanDown)) = q11EdgeS003G000082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_c6ac98a795e380a9 : q11EdgeS003G000082P06AtanShifted.lo = N3.frac (493830925598060399857694319225088670397741868956369339200343317999022219103012130231901519545190003192508889158721076812774221094844971834739256936818858705119) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G000082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_95f267cc47c1a70f : q11EdgeS003G000082P06AtanShifted.hi = N3.frac (493830925601062023714551168110617152448497163380819635290594854003181393450482404057428556638404566045638878864423716477952486607386657576561803239368098922273) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G000082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P06AtanShifted_exact : atanS q11EdgeS003G000082P06AtanReduced = q11EdgeS003G000082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G000082P06AtanReduced q11EdgeS003G000082P06AtanRatio q11EdgeS003G000082P06AtanIndex q11EdgeS003G000082P06AtanSeries q11EdgeS003G000082P06AtanShifted
    q11EdgeS003G000082P06AtanIndex_exact q11EdgeS003G000082P06AtanRatio_exact q11EdgeS003G000082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G000082P06AtanSeries.lo = N3.frac (-646426656239222746270132891118464771174609454222608775663219716085727359439886710459069981680231327278415049604801889872049260143691946275970045) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f55eda2979808d6f
  have hBridge9 : q11EdgeS003G000082P06AtanSeries.hi = N3.frac (-646426656232927884809210176945045775045703110370724728184382855302347745815542559402654717869631628795277393676915902130528674419132148506354691) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e3aced17916013f9
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) + (-646426656239222746270132891118464771174609454222608775663219716085727359439886710459069981680231327278415049604801889872049260143691946275970045 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (493830925598060399857694319225088670397741868956369339200343317999022219103012130231901519545190003192508889158721076812774221094844971834739256936818858705119 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G000082P06AtanSeries.lo) = N3.frac (493830925598060399857694319225088670397741868956369339200343317999022219103012130231901519545190003192508889158721076812774221094844971834739256936818858705119) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) + (-646426656232927884809210176945045775045703110370724728184382855302347745815542559402654717869631628795277393676915902130528674419132148506354691 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (493830925601062023714551168110617152448497163380819635290594854003181393450482404057428556638404566045638878864423716477952486607386657576561803239368098922273 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G000082P06AtanSeries.hi) = N3.frac (493830925601062023714551168110617152448497163380819635290594854003181393450482404057428556638404566045638878864423716477952486607386657576561803239368098922273) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G000082P06AtanShifted.lo = N3.frac (493830925598060399857694319225088670397741868956369339200343317999022219103012130231901519545190003192508889158721076812774221094844971834739256936818858705119) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c6ac98a795e380a9
  have hBridge21 : q11EdgeS003G000082P06AtanShifted.hi = N3.frac (493830925601062023714551168110617152448497163380819635290594854003181393450482404057428556638404566045638878864423716477952486607386657576561803239368098922273) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_95f267cc47c1a70f
  have hInt22 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (493830925598060399857694319225088670397741868956369339200343317999022219103012130231901519545190003192508889158721076812774221094844971834739256936818858705119 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (493830925598060399857694319225088670397741868956369339200343317999022219103012130231901519545190003192508889158721076812774221094844971834739256936818858705119 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G000082P06AtanSeries.lo) = q11EdgeS003G000082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (493830925601062023714551168110617152448497163380819635290594854003181393450482404057428556638404566045638878864423716477952486607386657576561803239368098922273 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (493830925601062023714551168110617152448497163380819635290594854003181393450482404057428556638404566045638878864423716477952486607386657576561803239368098922273 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G000082P06AtanSeries.hi) = q11EdgeS003G000082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G000082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c3b8c5a84a186475 : q11EdgeS003G000082P06AtanPositive.lo = N3.frac (4649026986922494690048059897058832491377137783251860710808066191374964436011431292689639046471574506879806591556223702542997048012988773196248578374737090494687) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G000082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2adf1d88eaf19475 : q11EdgeS003G000082P06AtanPositive.hi = N3.frac (4649026986925496313921286971112308779620290223139468589023297614925203731371591429526212031931323074461050719201627082113517587418407588930579157742466804301601) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G000082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P06AtanPositive_exact : atanP q11EdgeS003G000082P06AtanMagnitude = q11EdgeS003G000082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G000082P06AtanMagnitude q11EdgeS003G000082P06AtanReduced q11EdgeS003G000082P06AtanShifted q11EdgeS003G000082P06AtanPositive
    q11EdgeS003G000082P06AtanReduced_exact q11EdgeS003G000082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P06AtanMagnitude = N3.frac (6982594490013814007049) (1061259268550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1061259268550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061259268549999999999 rfl
  have hInt7 : (1 : Int) * 1061259268550000000000 < (6982594490013814007049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5921335221463814007048 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G000082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G000082P06AtanShifted.lo = N3.frac (493830925598060399857694319225088670397741868956369339200343317999022219103012130231901519545190003192508889158721076812774221094844971834739256936818858705119) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c6ac98a795e380a9
  have hBridge24 : q11EdgeS003G000082P06AtanShifted.hi = N3.frac (493830925601062023714551168110617152448497163380819635290594854003181393450482404057428556638404566045638878864423716477952486607386657576561803239368098922273) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_95f267cc47c1a70f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) - (493830925601062023714551168110617152448497163380819635290594854003181393450482404057428556638404566045638878864423716477952486607386657576561803239368098922273 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (4649026986922494690048059897058832491377137783251860710808066191374964436011431292689639046471574506879806591556223702542997048012988773196248578374737090494687 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G000082P06AtanShifted.hi) = N3.frac (4649026986922494690048059897058832491377137783251860710808066191374964436011431292689639046471574506879806591556223702542997048012988773196248578374737090494687) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) - (493830925598060399857694319225088670397741868956369339200343317999022219103012130231901519545190003192508889158721076812774221094844971834739256936818858705119 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (4649026986925496313921286971112308779620290223139468589023297614925203731371591429526212031931323074461050719201627082113517587418407588930579157742466804301601 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G000082P06AtanShifted.lo) = N3.frac (4649026986925496313921286971112308779620290223139468589023297614925203731371591429526212031931323074461050719201627082113517587418407588930579157742466804301601) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G000082P06AtanPositive.lo = N3.frac (4649026986922494690048059897058832491377137783251860710808066191374964436011431292689639046471574506879806591556223702542997048012988773196248578374737090494687) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c3b8c5a84a186475
  have hBridge46 : q11EdgeS003G000082P06AtanPositive.hi = N3.frac (4649026986925496313921286971112308779620290223139468589023297614925203731371591429526212031931323074461050719201627082113517587418407588930579157742466804301601) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2adf1d88eaf19475
  have hInt47 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (4649026986922494690048059897058832491377137783251860710808066191374964436011431292689639046471574506879806591556223702542997048012988773196248578374737090494687 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (4649026986922494690048059897058832491377137783251860710808066191374964436011431292689639046471574506879806591556223702542997048012988773196248578374737090494687 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G000082P06AtanShifted.hi) = q11EdgeS003G000082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (4649026986925496313921286971112308779620290223139468589023297614925203731371591429526212031931323074461050719201627082113517587418407588930579157742466804301601 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (4649026986925496313921286971112308779620290223139468589023297614925203731371591429526212031931323074461050719201627082113517587418407588930579157742466804301601 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G000082P06AtanShifted.lo) = q11EdgeS003G000082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G000082P06AtanValue_exact : atanI q11EdgeS003G000082P06AtanArgument = q11EdgeS003G000082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G000082P06AtanArgument q11EdgeS003G000082P06AtanMagnitude q11EdgeS003G000082P06AtanPositive q11EdgeS003G000082P06AtanValue
    q11EdgeS003G000082P06AtanMagnitude_exact q11EdgeS003G000082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P06AtanArgument = N3.frac (6982594490013814007049) (1061259268550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1061259268550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061259268549999999999 rfl
  have hInt7 : (0 : Int) * 1061259268550000000000 ≤ (6982594490013814007049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6982594490013814007049 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G000082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G000082P06AtanPositive.lo = N3.frac (4649026986922494690048059897058832491377137783251860710808066191374964436011431292689639046471574506879806591556223702542997048012988773196248578374737090494687) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c3b8c5a84a186475
  have hBridge10 : q11EdgeS003G000082P06AtanPositive.hi = N3.frac (4649026986925496313921286971112308779620290223139468589023297614925203731371591429526212031931323074461050719201627082113517587418407588930579157742466804301601) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2adf1d88eaf19475
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1561267232894 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) ≤ (4649026986922494690048059897058832491377137783251860710808066191374964436011431292689639046471574506879806591556223702542997048012988773196248578374737090494687 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2987242481121029492215053803613147080725150740803757777513726031329646484954327532490111681453566527211076258773967942129083966812125992445090885855520449626112 rfl
  have hInt13 : (4649026986922494690048059897058832491377137783251860710808066191374964436011431292689639046471574506879806591556223702542997048012988773196248578374737090494687 : Int) * 1099511627776 < ((1561267232894 : Int)+1) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 286802552468531746264375289018369344270826768412266425024246570879543188352473413132715906486581453857378519801458056372522646223968725506909114144479550373887 rfl
  have hBridge14 : (rdn q11EdgeS003G000082P06AtanPositive.lo) = N3.frac (1561267232894) 1099511627776 := root129_rdn_cert (1561267232894 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1561267232896 : Int)-1) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) < (4649026986925496313921286971112308779620290223139468589023297614925203731371591429526212031931323074461050719201627082113517587418407588930579157742466804301601 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3013517798354670312347032868628741122258901898818405759245061984889373044854789119143411362451492460781213475913164008921070636848047360798749399298154352869375 rfl
  have hInt17 : (4649026986925496313921286971112308779620290223139468589023297614925203731371591429526212031931323074461050719201627082113517587418407588930579157742466804301601 : Int) * 1099511627776 ≤ (1561267232896 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 260527235234890926132396224002775302737075610397618443292910617319816628452011826479416225488655520287241302662261989580535976188047357153250600701845647130624 rfl
  have hBridge18 : (rup q11EdgeS003G000082P06AtanPositive.hi) = N3.frac (1561267232896) 1099511627776 := root129_rup_cert (1561267232896 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G000082P06AtanValue.lo = N3.frac (780633616447) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G000082P06AtanValue.hi = N3.frac (12197400257) (8589934592) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1561267232894 : Int) * 549755813888 = (780633616447 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G000082P06AtanPositive.lo) = q11EdgeS003G000082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1561267232896 : Int) * 8589934592 = (12197400257 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G000082P06AtanPositive.hi) = q11EdgeS003G000082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G000082P06 : EV := ⟨⟨((-85128920873 : Rat) / 137438953472), ((-340515683491 : Rat) / 549755813888)⟩, ⟨((740734627143 : Rat) / 2199023255552), ((740734627145 : Rat) / 2199023255552)⟩, ⟨((780633616447 : Rat) / 549755813888), ((12197400257 : Rat) / 8589934592)⟩⟩
theorem q11EdgeS003G000082P06AtU_exact : edge q11EdgeS003G000082P06U q11EdgeS003G000082Y = q11EdgeS003G000082P06 := by
  refine q11Edge082_exact q11EdgeS003G000082P06U q11EdgeS003G000082Y q11EdgeS003G000082P06LogArgument q11EdgeS003G000082P06AtanArgument q11EdgeS003G000082P06LogValue q11EdgeS003G000082P06AtanValue q11EdgeS003G000082P06
    q11EdgeS003G000082P06LogArgument_exact q11EdgeS003G000082P06AtanArgument_exact q11EdgeS003G000082P06LogValue_exact q11EdgeS003G000082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P06U = N3.frac (6982594490013814007049) (5042953842797936005000) := rfl
  have hBridge5 : q11EdgeS003G000082Y = N3.frac (212251853710000000) (1008590768559587201) := rfl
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
  have hInt17 : 0 < (5042953842797936005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5042953842797936004999 rfl
  have hInt18 : (0 : Int) * 5042953842797936005000 ≤ (6982594490013814007049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6982594490013814007049 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G000082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008590768559587201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008590768559587200 rfl
  have hInt22 : (0 : Int) * 1008590768559587201 ≤ (212251853710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 212251853710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G000082P06LogValue.lo = N3.frac (740734627143) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G000082P06LogValue.hi = N3.frac (740734627145) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (740734627143 : Int) * (2199023255552 : Int) = (740734627143 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P06LogValue.lo) = N3.frac (740734627143) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (740734627145 : Int) * (2199023255552 : Int) = (740734627145 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P06LogValue.hi) = N3.frac (740734627145) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G000082P06AtanValue.lo = N3.frac (780633616447) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G000082P06AtanValue.hi = N3.frac (12197400257) (8589934592) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((740734627143 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1458288628409 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1458288628409) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11089572776987986062221256949760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6982594490013814007049 : Int) * (-1458288628409 : Int) * (11089572776987986062221256949760000 : Int) = (-10182638141578485675802318467655041 : Int) * 5042953842797936005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G000082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P06LogValue.lo) - (1 : Rat))) = N3.frac (-10182638141578485675802318467655041) (11089572776987986062221256949760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4331864366010932055555178496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (212251853710000000 : Int) * (780633616447 : Int) * (4331864366010932055555178496 : Int) = (1294460407493881984127890625 : Int) * 1008590768559587201 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G000082Y * q11EdgeS003G000082P06AtanValue.lo) = N3.frac (1294460407493881984127890625) (4331864366010932055555178496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11089572776987986062221256949760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4331864366010932055555178496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11089572776987986062221256949760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10182638141578485675802318467655041 : Int) * 4331864366010932055555178496 + (1294460407493881984127890625 : Int) * 11089572776987986062221256949760000) * (11089572776987986062221256949760000 : Int) = (-6868819498394147796434918467655041 : Int) * 11089572776987986062221256949760000 * 4331864366010932055555178496 := rfl
  have hBridge57 : ((q11EdgeS003G000082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082P06AtanValue.lo)) = N3.frac (-6868819498394147796434918467655041) (11089572776987986062221256949760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((740734627145 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1458288628407 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1458288628407) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (270477384804585025907835535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6982594490013814007049 : Int) * (-1458288628407 : Int) * (270477384804585025907835535360000 : Int) = (-248357027843037085044446118040023 : Int) * 5042953842797936005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G000082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P06LogValue.hi) - (1 : Rat))) = N3.frac (-248357027843037085044446118040023) (270477384804585025907835535360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (67685380718920813368049664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (212251853710000000 : Int) * (12197400257 : Int) * (67685380718920813368049664 : Int) = (20225943867117815652109375 : Int) * 1008590768559587201 * 8589934592 := rfl
  have hBridge72 : (q11EdgeS003G000082Y * q11EdgeS003G000082P06AtanValue.hi) = N3.frac (20225943867117815652109375) (67685380718920813368049664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (270477384804585025907835535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (67685380718920813368049664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11089572776987986062221256949760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-248357027843037085044446118040023 : Int) * 67685380718920813368049664 + (20225943867117815652109375 : Int) * 270477384804585025907835535360000) * (11089572776987986062221256949760000 : Int) = (-6868819498375937570380690839640943 : Int) * 270477384804585025907835535360000 * 67685380718920813368049664 := rfl
  have hBridge77 : ((q11EdgeS003G000082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082P06AtanValue.hi)) = N3.frac (-6868819498375937570380690839640943) (11089572776987986062221256949760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11089572776987986062221256949760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-681031366984 : Int) * 11089572776987986062221256949760000 ≤ (-6868819498394147796434918467655041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1803864409201205940525275161821184 rfl
  have hInt80 : (-6868819498394147796434918467655041 : Int) * 1099511627776 < ((-681031366984 : Int)+1) * 11089572776987986062221256949760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9285708367786780121695981787938815 rfl
  have hBridge81 : (rdn ((q11EdgeS003G000082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082P06AtanValue.lo))) = N3.frac (-681031366984) 1099511627776 := root129_rdn_cert (-681031366984 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11089572776987986062221256949760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-681031366982 : Int)-1) * 11089572776987986062221256949760000 < (-6868819498375937570380690839640943 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10736646923265964802516328468447231 rfl
  have hInt84 : (-6868819498375937570380690839640943 : Int) * 1099511627776 ≤ (-681031366982 : Int) * 11089572776987986062221256949760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 352925853722021259704928481312768 rfl
  have hBridge85 : (rup ((q11EdgeS003G000082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082P06AtanValue.hi))) = N3.frac (-681031366982) 1099511627776 := root129_rup_cert (-681031366982 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G000082P06.g.lo = N3.frac (-85128920873) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-681031366984 : Int) * 137438953472 = (-85128920873 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G000082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082P06AtanValue.lo))) = q11EdgeS003G000082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G000082P06.g.hi = N3.frac (-340515683491) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-681031366982 : Int) * 549755813888 = (-340515683491 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G000082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082P06AtanValue.hi))) = q11EdgeS003G000082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G000082P06.l.lo = N3.frac (740734627143) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (740734627143 : Int) * 2199023255552 = (740734627143 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P06LogValue.lo) = q11EdgeS003G000082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G000082P06.l.hi = N3.frac (740734627145) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (740734627145 : Int) * 2199023255552 = (740734627145 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P06LogValue.hi) = q11EdgeS003G000082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G000082P06.a.lo = N3.frac (780633616447) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (780633616447 : Int) * 549755813888 = (780633616447 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G000082P06AtanValue.lo = q11EdgeS003G000082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G000082P06.a.hi = N3.frac (12197400257) (8589934592) := rfl
  have hInt112 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (12197400257 : Int) * 8589934592 = (12197400257 : Int) * 8589934592 := rfl
  have hBridge115 : q11EdgeS003G000082P06AtanValue.hi = q11EdgeS003G000082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G000082P06_exact : edge (q11EdgeS003G000082X - pinnedEdge 6) q11EdgeS003G000082Y = q11EdgeS003G000082P06 := by
  rw [q11EdgeS003G000082P06U_exact]
  exact q11EdgeS003G000082P06AtU_exact

end Li2Lean.P0.Q11Data
end
