/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G002.Coordinates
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
def q11EdgeS004G002082P00U : Rat := ((425580291962423135511 : Rat) / 214242149019432445000)
def q11EdgeS004G002082P00LogArgument : Rat := ((196056035641382455042965919168824669231121 : Rat) / 45899698416464698554626229918678025000000)
def q11EdgeS004G002082P00AtanArgument : Rat := ((425580291962423135511 : Rat) / 122218864070000000000)
theorem q11EdgeS004G002082P00U_exact : q11EdgeS004G002082X - pinnedEdge 0 = q11EdgeS004G002082P00U := by
  have hBridge1 : q11EdgeS004G002082X = N3.frac (479140829217281246761) (214242149019432445000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((479140829217281246761 : Int) * 32 - (8 : Int) * 214242149019432445000) * (214242149019432445000 : Int) = (425580291962423135511 : Int) * 214242149019432445000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G002082X - pinnedEdge 0) = N3.frac (425580291962423135511) (214242149019432445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G002082P00U = N3.frac (425580291962423135511) (214242149019432445000) := rfl
  have hInt9 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (425580291962423135511 : Int) * 214242149019432445000 = (425580291962423135511 : Int) * 214242149019432445000 := rfl
  have hBridge12 : (q11EdgeS004G002082X - pinnedEdge 0) = q11EdgeS004G002082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G002082P00LogArgument_exact : q11EdgeS004G002082P00U ^ 2 + q11EdgeS004G002082Y ^ 2 = q11EdgeS004G002082P00LogArgument := by
  have hBridge1 : q11EdgeS004G002082P00U = N3.frac (425580291962423135511) (214242149019432445000) := rfl
  have hInt2 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (425580291962423135511 : Int) * (425580291962423135511 : Int) * (45899698416464698554626229918678025000000 : Int) = (181118584906821318078065919168824669231121 : Int) * 214242149019432445000 * 214242149019432445000 := rfl
  have hBridge6 : (q11EdgeS004G002082P00U * q11EdgeS004G002082P00U) = N3.frac (181118584906821318078065919168824669231121) (45899698416464698554626229918678025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P00U ^ 2) = (q11EdgeS004G002082P00U * q11EdgeS004G002082P00U) := pow_two q11EdgeS004G002082P00U
  have hBridge8 : (q11EdgeS004G002082P00U ^ 2) = N3.frac (181118584906821318078065919168824669231121) (45899698416464698554626229918678025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082Y = N3.frac (24443772814000000) (42848429803886489) := rfl
  have hInt10 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1835987936658587942185049196747121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24443772814000000 : Int) * (24443772814000000 : Int) * (1835987936658587942185049196747121 : Int) = (597498029382445478596000000000000 : Int) * 42848429803886489 * 42848429803886489 := rfl
  have hBridge14 : (q11EdgeS004G002082Y * q11EdgeS004G002082Y) = N3.frac (597498029382445478596000000000000) (1835987936658587942185049196747121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G002082Y ^ 2) = (q11EdgeS004G002082Y * q11EdgeS004G002082Y) := pow_two q11EdgeS004G002082Y
  have hBridge16 : (q11EdgeS004G002082Y ^ 2) = N3.frac (597498029382445478596000000000000) (1835987936658587942185049196747121) := hBridge15.trans hBridge14
  have hInt17 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1835987936658587942185049196747121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((181118584906821318078065919168824669231121 : Int) * 1835987936658587942185049196747121 + (597498029382445478596000000000000 : Int) * 45899698416464698554626229918678025000000) * (45899698416464698554626229918678025000000 : Int) = (196056035641382455042965919168824669231121 : Int) * 45899698416464698554626229918678025000000 * 1835987936658587942185049196747121 := rfl
  have hBridge21 : ((q11EdgeS004G002082P00U ^ 2) + (q11EdgeS004G002082Y ^ 2)) = N3.frac (196056035641382455042965919168824669231121) (45899698416464698554626229918678025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G002082P00LogArgument = N3.frac (196056035641382455042965919168824669231121) (45899698416464698554626229918678025000000) := rfl
  have hInt23 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (196056035641382455042965919168824669231121 : Int) * 45899698416464698554626229918678025000000 = (196056035641382455042965919168824669231121 : Int) * 45899698416464698554626229918678025000000 := rfl
  have hBridge26 : ((q11EdgeS004G002082P00U ^ 2) + (q11EdgeS004G002082Y ^ 2)) = q11EdgeS004G002082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G002082P00AtanArgument_exact : q11EdgeS004G002082P00U / q11EdgeS004G002082Y = q11EdgeS004G002082P00AtanArgument := by
  have hBridge1 : q11EdgeS004G002082P00U = N3.frac (425580291962423135511) (214242149019432445000) := rfl
  have hBridge2 : q11EdgeS004G002082Y = N3.frac (24443772814000000) (42848429803886489) := rfl
  have hInt3 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (24443772814000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (425580291962423135511 : Int) * 42848429803886489 * (122218864070000000000 : Int) = (425580291962423135511 : Int) * 214242149019432445000 * (24443772814000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G002082P00U / q11EdgeS004G002082Y) = N3.frac (425580291962423135511) (122218864070000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G002082P00AtanArgument = N3.frac (425580291962423135511) (122218864070000000000) := rfl
  have hInt10 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (425580291962423135511 : Int) * 122218864070000000000 = (425580291962423135511 : Int) * 122218864070000000000 := rfl
  have hBridge13 : (q11EdgeS004G002082P00U / q11EdgeS004G002082Y) = q11EdgeS004G002082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G002082P00LogK : Int := 2
def q11EdgeS004G002082P00LogDown : Rat := ((293528468487 : Rat) / 274877906944)
def q11EdgeS004G002082P00LogUp : Rat := ((1174113873949 : Rat) / 1099511627776)
def q11EdgeS004G002082P00LogY : Rat := ((18650561543 : Rat) / 568406375431)
theorem q11EdgeS004G002082P00LogK_exact : logRed q11EdgeS004G002082P00LogArgument = q11EdgeS004G002082P00LogK := by
  have hBridge1 : q11EdgeS004G002082P00LogArgument = N3.frac (196056035641382455042965919168824669231121) (45899698416464698554626229918678025000000) := rfl
  have hInt2 : (45899698416464698554626229918678025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (7642940695214560302643451762388641455281 : Int) * 196056035641382455042965919168824669231121 + (-32646067513342322385456566022545421444431 : Int) * 45899698416464698554626229918678025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G002082P00LogArgument.num = (196056035641382455042965919168824669231121 : Int) ∧ q11EdgeS004G002082P00LogArgument.den = (45899698416464698554626229918678025000000 : Nat) := N3.canonical hInt2 (7642940695214560302643451762388641455281) (-32646067513342322385456566022545421444431) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 196056035641382455042965919168824669231121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (196056035641382455042965919168824669231121 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 196056035641382455042965919168824669231121 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 45899698416464698554626229918678025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (45899698416464698554626229918678025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 45899698416464698554626229918678025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (183598793665858794218504919674712100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (196056035641382455042965919168824669231121 : Int) * 1 * (183598793665858794218504919674712100000000 : Int) = (196056035641382455042965919168824669231121 : Int) * 45899698416464698554626229918678025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G002082P00LogArgument / pow2z (2 : Int)) = N3.frac (196056035641382455042965919168824669231121) (183598793665858794218504919674712100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (183598793665858794218504919674712100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183598793665858794218504919674712099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (196056035641382455042965919168824669231121 : Int) * 3 ≤ (4 : Int) * 183598793665858794218504919674712100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 146227067739287811745121921192374392306637 rfl
  have hBridge42 : (q11EdgeS004G002082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (183598793665858794218504919674712100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183598793665858794218504919674712099999999 rfl
  have hInt45 : (2 : Int) * 183598793665858794218504919674712100000000 ≤ (196056035641382455042965919168824669231121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 220970519592429776691887918157049807693363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G002082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 135 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G002082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G002082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 196056035641382455042965919168824669231121 : Int) - (Nat.log2 45899698416464698554626229918678025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G002082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G002082P00LogDown_exact : rdn (q11EdgeS004G002082P00LogArgument / pow2z q11EdgeS004G002082P00LogK) = q11EdgeS004G002082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G002082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G002082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G002082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P00LogArgument = N3.frac (196056035641382455042965919168824669231121) (45899698416464698554626229918678025000000) := rfl
  have hInt10 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (183598793665858794218504919674712100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (196056035641382455042965919168824669231121 : Int) * 1 * (183598793665858794218504919674712100000000 : Int) = (196056035641382455042965919168824669231121 : Int) * 45899698416464698554626229918678025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P00LogArgument / pow2z q11EdgeS004G002082P00LogK) = N3.frac (196056035641382455042965919168824669231121) (183598793665858794218504919674712100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (183598793665858794218504919674712100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1174113873948 : Int) * 183598793665858794218504919674712100000000 ≤ (196056035641382455042965919168824669231121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 164902185025641376233665276464262267216896 rfl
  have hInt18 : (196056035641382455042965919168824669231121 : Int) * 1099511627776 < ((1174113873948 : Int)+1) * 183598793665858794218504919674712100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18696608640217417984839643210449832783103 rfl
  have hBridge19 : (rdn (q11EdgeS004G002082P00LogArgument / pow2z q11EdgeS004G002082P00LogK)) = N3.frac (1174113873948) 1099511627776 := root129_rdn_cert (1174113873948 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G002082P00LogDown = N3.frac (293528468487) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1174113873948 : Int) * 274877906944 = (293528468487 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G002082P00LogArgument / pow2z q11EdgeS004G002082P00LogK)) = q11EdgeS004G002082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G002082P00LogUp_exact : rup (q11EdgeS004G002082P00LogArgument / pow2z q11EdgeS004G002082P00LogK) = q11EdgeS004G002082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G002082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G002082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G002082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P00LogArgument = N3.frac (196056035641382455042965919168824669231121) (45899698416464698554626229918678025000000) := rfl
  have hInt10 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (183598793665858794218504919674712100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (196056035641382455042965919168824669231121 : Int) * 1 * (183598793665858794218504919674712100000000 : Int) = (196056035641382455042965919168824669231121 : Int) * 45899698416464698554626229918678025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P00LogArgument / pow2z q11EdgeS004G002082P00LogK) = N3.frac (196056035641382455042965919168824669231121) (183598793665858794218504919674712100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (183598793665858794218504919674712100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1174113873949 : Int)-1) * 183598793665858794218504919674712100000000 < (196056035641382455042965919168824669231121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 164902185025641376233665276464262267216895 rfl
  have hInt18 : (196056035641382455042965919168824669231121 : Int) * 1099511627776 ≤ (1174113873949 : Int) * 183598793665858794218504919674712100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18696608640217417984839643210449832783104 rfl
  have hBridge19 : (rup (q11EdgeS004G002082P00LogArgument / pow2z q11EdgeS004G002082P00LogK)) = N3.frac (1174113873949) 1099511627776 := root129_rup_cert (1174113873949 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G002082P00LogUp = N3.frac (1174113873949) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1174113873949 : Int) * 1099511627776 = (1174113873949 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G002082P00LogArgument / pow2z q11EdgeS004G002082P00LogK)) = q11EdgeS004G002082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G002082P00LogY_exact : logCoordinate q11EdgeS004G002082P00LogDown = q11EdgeS004G002082P00LogY := by
  have hBridge1 : q11EdgeS004G002082P00LogDown = N3.frac (293528468487) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((293528468487 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (18650561543 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G002082P00LogDown - (1 : Rat)) = N3.frac (18650561543) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((293528468487 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (568406375431 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G002082P00LogDown + (1 : Rat)) = N3.frac (568406375431) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (568406375431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (568406375431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18650561543 : Int) * 274877906944 * (568406375431 : Int) = (18650561543 : Int) * 274877906944 * (568406375431 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G002082P00LogDown - (1 : Rat)) / (q11EdgeS004G002082P00LogDown + (1 : Rat))) = N3.frac (18650561543) (568406375431) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G002082P00LogDown = ((q11EdgeS004G002082P00LogDown - (1 : Rat)) / (q11EdgeS004G002082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G002082P00LogDown = N3.frac (18650561543) (568406375431) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G002082P00LogY = N3.frac (18650561543) (568406375431) := rfl
  have hInt23 : (568406375431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (568406375431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18650561543 : Int) * 568406375431 = (18650561543 : Int) * 568406375431 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G002082P00LogDown = q11EdgeS004G002082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G002082P00LogH0 : Rat := ((12202493202045147955865814389503723851653406240211877827207949886822317790513027906230727943790948657784993492799357994668 : Rat) / 12198112759360268970759404458973819642042888247885706517619491539264353413996245729579522188265194864749178455972887785465)
def q11EdgeS004G002082P00LogH1 : Rat := ((12593144234564027884470769464020704432639463900359360498305694927102481885665807769579329165555747 : Rat) / 37755025046803398872361142689015090121936555799434934456605499508880992843781655547409549031701065)
def q11EdgeS004G002082P00LogH2 : Rat := ((23389503887965238410619146581591273240390971294319186227061404027410861408 : Rat) / 116857578250449736785448054064283808595471455569290226341534421966154720665)
def q11EdgeS004G002082P00LogH3 : Rat := ((10342720605437891980952172808145937846578168017295 : Rat) / 72338416290978827895820777255281645595234460840853)
def q11EdgeS004G002082P00LogH4 : Rat := ((3557074474949499199661012 : Rat) / 31985494955430085123140339)
def q11EdgeS004G002082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G002082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G002082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G002082P00LogP1 : Rat := ((347843445869230540849 : Rat) / 323085807630606920435761)
def q11EdgeS004G002082P00LogP2 : Rat := ((120995062834180317411820502754645057640801 : Rat) / 104384439092321540975210356789728204322127649121)
def q11EdgeS004G002082P00LogP3 : Rat := ((42087339589405349267134423507274954077127010199583233199580049 : Rat) / 33725130808210602246882555285507592668245730323027482349649183828616081)
def q11EdgeS004G002082P00LogP4 : Rat := ((14639805230247243144702604484624503314019082748985918136230370025891863751939921601 : Rat) / 10896111124618585533148958929008684017874907878624800708977056135319189853905239696222092072641)
def q11EdgeS004G002082P00LogP5 : Rat := ((5092360298143585075417817577065289229591404459470132202802266551271327684610790625409111871191887979249 : Rat) / 3520378862730236355197519324379168727862305410645225546210531468763161158440474958031608135141470379436992339386114801)
def q11EdgeS004G002082P00LogP6 : Rat := ((1771344153713926833437241826153217222706150164792804693614912565605833659303529047156554437051643844444931883269029958842401 : Rat) / 1137384448030915909513190127740462679595011050427136629422772313933556265067856384226417032034568493642314868448756132293445171228255691798561)
theorem q11EdgeS004G002082P00LogH6_exact : hsum (q11EdgeS004G002082P00LogY ^ 2) 6 0 = q11EdgeS004G002082P00LogH6 := by
  have hBridge1 : q11EdgeS004G002082P00LogY = N3.frac (18650561543) (568406375431) := rfl
  have hInt2 : (568406375431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (568406375431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (323085807630606920435761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (18650561543 : Int) * (18650561543 : Int) * (323085807630606920435761 : Int) = (347843445869230540849 : Int) * 568406375431 * 568406375431 := rfl
  have hBridge6 : (q11EdgeS004G002082P00LogY * q11EdgeS004G002082P00LogY) = N3.frac (347843445869230540849) (323085807630606920435761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P00LogY ^ 2) = (q11EdgeS004G002082P00LogY * q11EdgeS004G002082P00LogY) := pow_two q11EdgeS004G002082P00LogY
  have hBridge8 : (q11EdgeS004G002082P00LogY ^ 2) = N3.frac (347843445869230540849) (323085807630606920435761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G002082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G002082P00LogH5_exact : hsum (q11EdgeS004G002082P00LogY ^ 2) 5 1 = q11EdgeS004G002082P00LogH5 := by
  have hBridge1 : q11EdgeS004G002082P00LogY = N3.frac (18650561543) (568406375431) := rfl
  have hInt2 : (568406375431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (568406375431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (323085807630606920435761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (18650561543 : Int) * (18650561543 : Int) * (323085807630606920435761 : Int) = (347843445869230540849 : Int) * 568406375431 * 568406375431 := rfl
  have hBridge6 : (q11EdgeS004G002082P00LogY * q11EdgeS004G002082P00LogY) = N3.frac (347843445869230540849) (323085807630606920435761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P00LogY ^ 2) = (q11EdgeS004G002082P00LogY * q11EdgeS004G002082P00LogY) := pow_two q11EdgeS004G002082P00LogY
  have hBridge8 : (q11EdgeS004G002082P00LogY ^ 2) = N3.frac (347843445869230540849) (323085807630606920435761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (323085807630606920435761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (347843445869230540849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 323085807630606920435761 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G002082P00LogY ^ 2) * q11EdgeS004G002082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G002082P00LogY ^ 2) * q11EdgeS004G002082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G002082P00LogY ^ 2) * q11EdgeS004G002082P00LogH6)) = q11EdgeS004G002082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082P00LogY ^ 2) 5 0 q11EdgeS004G002082P00LogH6 q11EdgeS004G002082P00LogH5 q11EdgeS004G002082P00LogH6_exact hBridge32
theorem q11EdgeS004G002082P00LogH4_exact : hsum (q11EdgeS004G002082P00LogY ^ 2) 4 2 = q11EdgeS004G002082P00LogH4 := by
  have hBridge1 : q11EdgeS004G002082P00LogY = N3.frac (18650561543) (568406375431) := rfl
  have hInt2 : (568406375431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (568406375431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (323085807630606920435761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (18650561543 : Int) * (18650561543 : Int) * (323085807630606920435761 : Int) = (347843445869230540849 : Int) * 568406375431 * 568406375431 := rfl
  have hBridge6 : (q11EdgeS004G002082P00LogY * q11EdgeS004G002082P00LogY) = N3.frac (347843445869230540849) (323085807630606920435761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P00LogY ^ 2) = (q11EdgeS004G002082P00LogY * q11EdgeS004G002082P00LogY) := pow_two q11EdgeS004G002082P00LogY
  have hBridge8 : (q11EdgeS004G002082P00LogY ^ 2) = N3.frac (347843445869230540849) (323085807630606920435761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P00LogH4 = N3.frac (3557074474949499199661012) (31985494955430085123140339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (323085807630606920435761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3553943883936676124793371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (347843445869230540849 : Int) * (1 : Int) * (3553943883936676124793371 : Int) = (347843445869230540849 : Int) * 323085807630606920435761 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G002082P00LogY ^ 2) * q11EdgeS004G002082P00LogH5) = N3.frac (347843445869230540849) (3553943883936676124793371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3553943883936676124793371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31985494955430085123140339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3553943883936676124793371 + (347843445869230540849 : Int) * 9) * (31985494955430085123140339 : Int) = (3557074474949499199661012 : Int) * 9 * 3553943883936676124793371 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G002082P00LogY ^ 2) * q11EdgeS004G002082P00LogH5)) = N3.frac (3557074474949499199661012) (31985494955430085123140339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31985494955430085123140339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31985494955430085123140339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3557074474949499199661012 : Int) * 31985494955430085123140339 = (3557074474949499199661012 : Int) * 31985494955430085123140339 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G002082P00LogY ^ 2) * q11EdgeS004G002082P00LogH5)) = q11EdgeS004G002082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082P00LogY ^ 2) 4 1 q11EdgeS004G002082P00LogH5 q11EdgeS004G002082P00LogH4 q11EdgeS004G002082P00LogH5_exact hBridge32
theorem q11EdgeS004G002082P00LogH3_exact : hsum (q11EdgeS004G002082P00LogY ^ 2) 3 3 = q11EdgeS004G002082P00LogH3 := by
  have hBridge1 : q11EdgeS004G002082P00LogY = N3.frac (18650561543) (568406375431) := rfl
  have hInt2 : (568406375431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (568406375431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (323085807630606920435761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (18650561543 : Int) * (18650561543 : Int) * (323085807630606920435761 : Int) = (347843445869230540849 : Int) * 568406375431 * 568406375431 := rfl
  have hBridge6 : (q11EdgeS004G002082P00LogY * q11EdgeS004G002082P00LogY) = N3.frac (347843445869230540849) (323085807630606920435761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P00LogY ^ 2) = (q11EdgeS004G002082P00LogY * q11EdgeS004G002082P00LogY) := pow_two q11EdgeS004G002082P00LogY
  have hBridge8 : (q11EdgeS004G002082P00LogY ^ 2) = N3.frac (347843445869230540849) (323085807630606920435761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P00LogH3 = N3.frac (10342720605437891980952172808145937846578168017295) (72338416290978827895820777255281645595234460840853) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082P00LogH4 = N3.frac (3557074474949499199661012) (31985494955430085123140339) := rfl
  have hInt19 : (323085807630606920435761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31985494955430085123140339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10334059470139832556545825322183092227890637262979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (347843445869230540849 : Int) * (3557074474949499199661012 : Int) * (10334059470139832556545825322183092227890637262979 : Int) = (1237305042579917772335355137549374098218679188 : Int) * 323085807630606920435761 * 31985494955430085123140339 := rfl
  have hBridge23 : ((q11EdgeS004G002082P00LogY ^ 2) * q11EdgeS004G002082P00LogH4) = N3.frac (1237305042579917772335355137549374098218679188) (10334059470139832556545825322183092227890637262979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10334059470139832556545825322183092227890637262979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (72338416290978827895820777255281645595234460840853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10334059470139832556545825322183092227890637262979 + (1237305042579917772335355137549374098218679188 : Int) * 7) * (72338416290978827895820777255281645595234460840853 : Int) = (10342720605437891980952172808145937846578168017295 : Int) * 7 * 10334059470139832556545825322183092227890637262979 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G002082P00LogY ^ 2) * q11EdgeS004G002082P00LogH4)) = N3.frac (10342720605437891980952172808145937846578168017295) (72338416290978827895820777255281645595234460840853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (72338416290978827895820777255281645595234460840853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (72338416290978827895820777255281645595234460840853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10342720605437891980952172808145937846578168017295 : Int) * 72338416290978827895820777255281645595234460840853 = (10342720605437891980952172808145937846578168017295 : Int) * 72338416290978827895820777255281645595234460840853 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G002082P00LogY ^ 2) * q11EdgeS004G002082P00LogH4)) = q11EdgeS004G002082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082P00LogY ^ 2) 3 2 q11EdgeS004G002082P00LogH4 q11EdgeS004G002082P00LogH3 q11EdgeS004G002082P00LogH4_exact hBridge32
theorem q11EdgeS004G002082P00LogH2_exact : hsum (q11EdgeS004G002082P00LogY ^ 2) 2 4 = q11EdgeS004G002082P00LogH2 := by
  have hBridge1 : q11EdgeS004G002082P00LogY = N3.frac (18650561543) (568406375431) := rfl
  have hInt2 : (568406375431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (568406375431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (323085807630606920435761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (18650561543 : Int) * (18650561543 : Int) * (323085807630606920435761 : Int) = (347843445869230540849 : Int) * 568406375431 * 568406375431 := rfl
  have hBridge6 : (q11EdgeS004G002082P00LogY * q11EdgeS004G002082P00LogY) = N3.frac (347843445869230540849) (323085807630606920435761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P00LogY ^ 2) = (q11EdgeS004G002082P00LogY * q11EdgeS004G002082P00LogY) := pow_two q11EdgeS004G002082P00LogY
  have hBridge8 : (q11EdgeS004G002082P00LogY ^ 2) = N3.frac (347843445869230540849) (323085807630606920435761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P00LogH2 = N3.frac (23389503887965238410619146581591273240390971294319186227061404027410861408) (116857578250449736785448054064283808595471455569290226341534421966154720665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082P00LogH3 = N3.frac (10342720605437891980952172808145937846578168017295) (72338416290978827895820777255281645595234460840853) := rfl
  have hInt19 : (323085807630606920435761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (72338416290978827895820777255281645595234460840853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23371515650089947357089610812856761719094291113858045268306884393230944133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (347843445869230540849 : Int) * (10342720605437891980952172808145937846578168017295 : Int) * (23371515650089947357089610812856761719094291113858045268306884393230944133 : Int) = (3597647575058210705907153746902304259336036092228191750903926835983455 : Int) * 323085807630606920435761 * 72338416290978827895820777255281645595234460840853 := rfl
  have hBridge23 : ((q11EdgeS004G002082P00LogY ^ 2) * q11EdgeS004G002082P00LogH3) = N3.frac (3597647575058210705907153746902304259336036092228191750903926835983455) (23371515650089947357089610812856761719094291113858045268306884393230944133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23371515650089947357089610812856761719094291113858045268306884393230944133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (116857578250449736785448054064283808595471455569290226341534421966154720665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23371515650089947357089610812856761719094291113858045268306884393230944133 + (3597647575058210705907153746902304259336036092228191750903926835983455 : Int) * 5) * (116857578250449736785448054064283808595471455569290226341534421966154720665 : Int) = (23389503887965238410619146581591273240390971294319186227061404027410861408 : Int) * 5 * 23371515650089947357089610812856761719094291113858045268306884393230944133 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G002082P00LogY ^ 2) * q11EdgeS004G002082P00LogH3)) = N3.frac (23389503887965238410619146581591273240390971294319186227061404027410861408) (116857578250449736785448054064283808595471455569290226341534421966154720665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (116857578250449736785448054064283808595471455569290226341534421966154720665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (116857578250449736785448054064283808595471455569290226341534421966154720665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23389503887965238410619146581591273240390971294319186227061404027410861408 : Int) * 116857578250449736785448054064283808595471455569290226341534421966154720665 = (23389503887965238410619146581591273240390971294319186227061404027410861408 : Int) * 116857578250449736785448054064283808595471455569290226341534421966154720665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G002082P00LogY ^ 2) * q11EdgeS004G002082P00LogH3)) = q11EdgeS004G002082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082P00LogY ^ 2) 2 3 q11EdgeS004G002082P00LogH3 q11EdgeS004G002082P00LogH2 q11EdgeS004G002082P00LogH3_exact hBridge32
theorem q11EdgeS004G002082P00LogH1_exact : hsum (q11EdgeS004G002082P00LogY ^ 2) 1 5 = q11EdgeS004G002082P00LogH1 := by
  have hBridge1 : q11EdgeS004G002082P00LogY = N3.frac (18650561543) (568406375431) := rfl
  have hInt2 : (568406375431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (568406375431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (323085807630606920435761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (18650561543 : Int) * (18650561543 : Int) * (323085807630606920435761 : Int) = (347843445869230540849 : Int) * 568406375431 * 568406375431 := rfl
  have hBridge6 : (q11EdgeS004G002082P00LogY * q11EdgeS004G002082P00LogY) = N3.frac (347843445869230540849) (323085807630606920435761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P00LogY ^ 2) = (q11EdgeS004G002082P00LogY * q11EdgeS004G002082P00LogY) := pow_two q11EdgeS004G002082P00LogY
  have hBridge8 : (q11EdgeS004G002082P00LogY ^ 2) = N3.frac (347843445869230540849) (323085807630606920435761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P00LogH1 = N3.frac (12593144234564027884470769464020704432639463900359360498305694927102481885665807769579329165555747) (37755025046803398872361142689015090121936555799434934456605499508880992843781655547409549031701065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082P00LogH2 = N3.frac (23389503887965238410619146581591273240390971294319186227061404027410861408) (116857578250449736785448054064283808595471455569290226341534421966154720665) := rfl
  have hInt19 : (323085807630606920435761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (116857578250449736785448054064283808595471455569290226341534421966154720665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37755025046803398872361142689015090121936555799434934456605499508880992843781655547409549031701065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (347843445869230540849 : Int) * (23389503887965238410619146581591273240390971294319186227061404027410861408 : Int) * (37755025046803398872361142689015090121936555799434934456605499508880992843781655547409549031701065 : Int) = (8135885629561593683721901015674391993945300547715679437195090808817604405255920442812821655392 : Int) * 323085807630606920435761 * 116857578250449736785448054064283808595471455569290226341534421966154720665 := rfl
  have hBridge23 : ((q11EdgeS004G002082P00LogY ^ 2) * q11EdgeS004G002082P00LogH2) = N3.frac (8135885629561593683721901015674391993945300547715679437195090808817604405255920442812821655392) (37755025046803398872361142689015090121936555799434934456605499508880992843781655547409549031701065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37755025046803398872361142689015090121936555799434934456605499508880992843781655547409549031701065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37755025046803398872361142689015090121936555799434934456605499508880992843781655547409549031701065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37755025046803398872361142689015090121936555799434934456605499508880992843781655547409549031701065 + (8135885629561593683721901015674391993945300547715679437195090808817604405255920442812821655392 : Int) * 3) * (37755025046803398872361142689015090121936555799434934456605499508880992843781655547409549031701065 : Int) = (12593144234564027884470769464020704432639463900359360498305694927102481885665807769579329165555747 : Int) * 3 * 37755025046803398872361142689015090121936555799434934456605499508880992843781655547409549031701065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G002082P00LogY ^ 2) * q11EdgeS004G002082P00LogH2)) = N3.frac (12593144234564027884470769464020704432639463900359360498305694927102481885665807769579329165555747) (37755025046803398872361142689015090121936555799434934456605499508880992843781655547409549031701065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37755025046803398872361142689015090121936555799434934456605499508880992843781655547409549031701065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37755025046803398872361142689015090121936555799434934456605499508880992843781655547409549031701065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12593144234564027884470769464020704432639463900359360498305694927102481885665807769579329165555747 : Int) * 37755025046803398872361142689015090121936555799434934456605499508880992843781655547409549031701065 = (12593144234564027884470769464020704432639463900359360498305694927102481885665807769579329165555747 : Int) * 37755025046803398872361142689015090121936555799434934456605499508880992843781655547409549031701065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G002082P00LogY ^ 2) * q11EdgeS004G002082P00LogH2)) = q11EdgeS004G002082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082P00LogY ^ 2) 1 4 q11EdgeS004G002082P00LogH2 q11EdgeS004G002082P00LogH1 q11EdgeS004G002082P00LogH2_exact hBridge32
theorem q11EdgeS004G002082P00LogH0_exact : hsum (q11EdgeS004G002082P00LogY ^ 2) 0 6 = q11EdgeS004G002082P00LogH0 := by
  have hBridge1 : q11EdgeS004G002082P00LogY = N3.frac (18650561543) (568406375431) := rfl
  have hInt2 : (568406375431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (568406375431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (323085807630606920435761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (18650561543 : Int) * (18650561543 : Int) * (323085807630606920435761 : Int) = (347843445869230540849 : Int) * 568406375431 * 568406375431 := rfl
  have hBridge6 : (q11EdgeS004G002082P00LogY * q11EdgeS004G002082P00LogY) = N3.frac (347843445869230540849) (323085807630606920435761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P00LogY ^ 2) = (q11EdgeS004G002082P00LogY * q11EdgeS004G002082P00LogY) := pow_two q11EdgeS004G002082P00LogY
  have hBridge8 : (q11EdgeS004G002082P00LogY ^ 2) = N3.frac (347843445869230540849) (323085807630606920435761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P00LogH0 = N3.frac (12202493202045147955865814389503723851653406240211877827207949886822317790513027906230727943790948657784993492799357994668) (12198112759360268970759404458973819642042888247885706517619491539264353413996245729579522188265194864749178455972887785465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082P00LogH1 = N3.frac (12593144234564027884470769464020704432639463900359360498305694927102481885665807769579329165555747) (37755025046803398872361142689015090121936555799434934456605499508880992843781655547409549031701065) := rfl
  have hInt19 : (323085807630606920435761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37755025046803398872361142689015090121936555799434934456605499508880992843781655547409549031701065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12198112759360268970759404458973819642042888247885706517619491539264353413996245729579522188265194864749178455972887785465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (347843445869230540849 : Int) * (12593144234564027884470769464020704432639463900359360498305694927102481885665807769579329165555747 : Int) * (12198112759360268970759404458973819642042888247885706517619491539264353413996245729579522188265194864749178455972887785465 : Int) = (4380442684878985106409930529904209610517992326171309588458347557964376516782176651205755525753793035815036826470209203 : Int) * 323085807630606920435761 * 37755025046803398872361142689015090121936555799434934456605499508880992843781655547409549031701065 := rfl
  have hBridge23 : ((q11EdgeS004G002082P00LogY ^ 2) * q11EdgeS004G002082P00LogH1) = N3.frac (4380442684878985106409930529904209610517992326171309588458347557964376516782176651205755525753793035815036826470209203) (12198112759360268970759404458973819642042888247885706517619491539264353413996245729579522188265194864749178455972887785465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12198112759360268970759404458973819642042888247885706517619491539264353413996245729579522188265194864749178455972887785465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12198112759360268970759404458973819642042888247885706517619491539264353413996245729579522188265194864749178455972887785465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12198112759360268970759404458973819642042888247885706517619491539264353413996245729579522188265194864749178455972887785465 + (4380442684878985106409930529904209610517992326171309588458347557964376516782176651205755525753793035815036826470209203 : Int) * 1) * (12198112759360268970759404458973819642042888247885706517619491539264353413996245729579522188265194864749178455972887785465 : Int) = (12202493202045147955865814389503723851653406240211877827207949886822317790513027906230727943790948657784993492799357994668 : Int) * 1 * 12198112759360268970759404458973819642042888247885706517619491539264353413996245729579522188265194864749178455972887785465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G002082P00LogY ^ 2) * q11EdgeS004G002082P00LogH1)) = N3.frac (12202493202045147955865814389503723851653406240211877827207949886822317790513027906230727943790948657784993492799357994668) (12198112759360268970759404458973819642042888247885706517619491539264353413996245729579522188265194864749178455972887785465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12198112759360268970759404458973819642042888247885706517619491539264353413996245729579522188265194864749178455972887785465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12198112759360268970759404458973819642042888247885706517619491539264353413996245729579522188265194864749178455972887785465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12202493202045147955865814389503723851653406240211877827207949886822317790513027906230727943790948657784993492799357994668 : Int) * 12198112759360268970759404458973819642042888247885706517619491539264353413996245729579522188265194864749178455972887785465 = (12202493202045147955865814389503723851653406240211877827207949886822317790513027906230727943790948657784993492799357994668 : Int) * 12198112759360268970759404458973819642042888247885706517619491539264353413996245729579522188265194864749178455972887785465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G002082P00LogY ^ 2) * q11EdgeS004G002082P00LogH1)) = q11EdgeS004G002082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082P00LogY ^ 2) 0 5 q11EdgeS004G002082P00LogH1 q11EdgeS004G002082P00LogH0 q11EdgeS004G002082P00LogH1_exact hBridge32
theorem q11EdgeS004G002082P00LogP0_exact : (q11EdgeS004G002082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G002082P00LogP0 := by
  have hBridge1 : q11EdgeS004G002082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G002082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G002082P00LogP1_exact : (q11EdgeS004G002082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G002082P00LogP1 := by
  have hBridge1 : q11EdgeS004G002082P00LogP1 = N3.frac (347843445869230540849) (323085807630606920435761) := rfl
  have hBridge2 : q11EdgeS004G002082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G002082P00LogY = N3.frac (18650561543) (568406375431) := rfl
  have hInt4 : (568406375431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (568406375431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (323085807630606920435761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (18650561543 : Int) * (18650561543 : Int) * (323085807630606920435761 : Int) = (347843445869230540849 : Int) * 568406375431 * 568406375431 := rfl
  have hBridge8 : (q11EdgeS004G002082P00LogY * q11EdgeS004G002082P00LogY) = N3.frac (347843445869230540849) (323085807630606920435761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P00LogY ^ 2) = (q11EdgeS004G002082P00LogY * q11EdgeS004G002082P00LogY) := pow_two q11EdgeS004G002082P00LogY
  have hBridge10 : (q11EdgeS004G002082P00LogY ^ 2) = N3.frac (347843445869230540849) (323085807630606920435761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (323085807630606920435761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (323085807630606920435761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (347843445869230540849 : Int) * (323085807630606920435761 : Int) = (347843445869230540849 : Int) * 1 * 323085807630606920435761 := rfl
  have hBridge15 : (q11EdgeS004G002082P00LogP0 * (q11EdgeS004G002082P00LogY ^ 2)) = N3.frac (347843445869230540849) (323085807630606920435761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (323085807630606920435761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (323085807630606920435761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (347843445869230540849 : Int) * 323085807630606920435761 = (347843445869230540849 : Int) * 323085807630606920435761 := rfl
  have hBridge19 : (q11EdgeS004G002082P00LogP0 * (q11EdgeS004G002082P00LogY ^ 2)) = q11EdgeS004G002082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P00LogY ^ 2) 0 q11EdgeS004G002082P00LogP0 q11EdgeS004G002082P00LogP1 q11EdgeS004G002082P00LogP0_exact hBridge19
theorem q11EdgeS004G002082P00LogP2_exact : (q11EdgeS004G002082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G002082P00LogP2 := by
  have hBridge1 : q11EdgeS004G002082P00LogP2 = N3.frac (120995062834180317411820502754645057640801) (104384439092321540975210356789728204322127649121) := rfl
  have hBridge2 : q11EdgeS004G002082P00LogP1 = N3.frac (347843445869230540849) (323085807630606920435761) := rfl
  have hBridge3 : q11EdgeS004G002082P00LogY = N3.frac (18650561543) (568406375431) := rfl
  have hInt4 : (568406375431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (568406375431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (323085807630606920435761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (18650561543 : Int) * (18650561543 : Int) * (323085807630606920435761 : Int) = (347843445869230540849 : Int) * 568406375431 * 568406375431 := rfl
  have hBridge8 : (q11EdgeS004G002082P00LogY * q11EdgeS004G002082P00LogY) = N3.frac (347843445869230540849) (323085807630606920435761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P00LogY ^ 2) = (q11EdgeS004G002082P00LogY * q11EdgeS004G002082P00LogY) := pow_two q11EdgeS004G002082P00LogY
  have hBridge10 : (q11EdgeS004G002082P00LogY ^ 2) = N3.frac (347843445869230540849) (323085807630606920435761) := hBridge9.trans hBridge8
  have hInt11 : (323085807630606920435761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (323085807630606920435761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (104384439092321540975210356789728204322127649121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (347843445869230540849 : Int) * (347843445869230540849 : Int) * (104384439092321540975210356789728204322127649121 : Int) = (120995062834180317411820502754645057640801 : Int) * 323085807630606920435761 * 323085807630606920435761 := rfl
  have hBridge15 : (q11EdgeS004G002082P00LogP1 * (q11EdgeS004G002082P00LogY ^ 2)) = N3.frac (120995062834180317411820502754645057640801) (104384439092321540975210356789728204322127649121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (104384439092321540975210356789728204322127649121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (104384439092321540975210356789728204322127649121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (120995062834180317411820502754645057640801 : Int) * 104384439092321540975210356789728204322127649121 = (120995062834180317411820502754645057640801 : Int) * 104384439092321540975210356789728204322127649121 := rfl
  have hBridge19 : (q11EdgeS004G002082P00LogP1 * (q11EdgeS004G002082P00LogY ^ 2)) = q11EdgeS004G002082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P00LogY ^ 2) 1 q11EdgeS004G002082P00LogP1 q11EdgeS004G002082P00LogP2 q11EdgeS004G002082P00LogP1_exact hBridge19
theorem q11EdgeS004G002082P00LogP3_exact : (q11EdgeS004G002082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G002082P00LogP3 := by
  have hBridge1 : q11EdgeS004G002082P00LogP3 = N3.frac (42087339589405349267134423507274954077127010199583233199580049) (33725130808210602246882555285507592668245730323027482349649183828616081) := rfl
  have hBridge2 : q11EdgeS004G002082P00LogP2 = N3.frac (120995062834180317411820502754645057640801) (104384439092321540975210356789728204322127649121) := rfl
  have hBridge3 : q11EdgeS004G002082P00LogY = N3.frac (18650561543) (568406375431) := rfl
  have hInt4 : (568406375431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (568406375431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (323085807630606920435761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (18650561543 : Int) * (18650561543 : Int) * (323085807630606920435761 : Int) = (347843445869230540849 : Int) * 568406375431 * 568406375431 := rfl
  have hBridge8 : (q11EdgeS004G002082P00LogY * q11EdgeS004G002082P00LogY) = N3.frac (347843445869230540849) (323085807630606920435761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P00LogY ^ 2) = (q11EdgeS004G002082P00LogY * q11EdgeS004G002082P00LogY) := pow_two q11EdgeS004G002082P00LogY
  have hBridge10 : (q11EdgeS004G002082P00LogY ^ 2) = N3.frac (347843445869230540849) (323085807630606920435761) := hBridge9.trans hBridge8
  have hInt11 : (104384439092321540975210356789728204322127649121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (323085807630606920435761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (33725130808210602246882555285507592668245730323027482349649183828616081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (120995062834180317411820502754645057640801 : Int) * (347843445869230540849 : Int) * (33725130808210602246882555285507592668245730323027482349649183828616081 : Int) = (42087339589405349267134423507274954077127010199583233199580049 : Int) * 104384439092321540975210356789728204322127649121 * 323085807630606920435761 := rfl
  have hBridge15 : (q11EdgeS004G002082P00LogP2 * (q11EdgeS004G002082P00LogY ^ 2)) = N3.frac (42087339589405349267134423507274954077127010199583233199580049) (33725130808210602246882555285507592668245730323027482349649183828616081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (33725130808210602246882555285507592668245730323027482349649183828616081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (33725130808210602246882555285507592668245730323027482349649183828616081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42087339589405349267134423507274954077127010199583233199580049 : Int) * 33725130808210602246882555285507592668245730323027482349649183828616081 = (42087339589405349267134423507274954077127010199583233199580049 : Int) * 33725130808210602246882555285507592668245730323027482349649183828616081 := rfl
  have hBridge19 : (q11EdgeS004G002082P00LogP2 * (q11EdgeS004G002082P00LogY ^ 2)) = q11EdgeS004G002082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P00LogY ^ 2) 2 q11EdgeS004G002082P00LogP2 q11EdgeS004G002082P00LogP3 q11EdgeS004G002082P00LogP2_exact hBridge19
theorem q11EdgeS004G002082P00LogP4_exact : (q11EdgeS004G002082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G002082P00LogP4 := by
  have hBridge1 : q11EdgeS004G002082P00LogP4 = N3.frac (14639805230247243144702604484624503314019082748985918136230370025891863751939921601) (10896111124618585533148958929008684017874907878624800708977056135319189853905239696222092072641) := rfl
  have hBridge2 : q11EdgeS004G002082P00LogP3 = N3.frac (42087339589405349267134423507274954077127010199583233199580049) (33725130808210602246882555285507592668245730323027482349649183828616081) := rfl
  have hBridge3 : q11EdgeS004G002082P00LogY = N3.frac (18650561543) (568406375431) := rfl
  have hInt4 : (568406375431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (568406375431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (323085807630606920435761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (18650561543 : Int) * (18650561543 : Int) * (323085807630606920435761 : Int) = (347843445869230540849 : Int) * 568406375431 * 568406375431 := rfl
  have hBridge8 : (q11EdgeS004G002082P00LogY * q11EdgeS004G002082P00LogY) = N3.frac (347843445869230540849) (323085807630606920435761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P00LogY ^ 2) = (q11EdgeS004G002082P00LogY * q11EdgeS004G002082P00LogY) := pow_two q11EdgeS004G002082P00LogY
  have hBridge10 : (q11EdgeS004G002082P00LogY ^ 2) = N3.frac (347843445869230540849) (323085807630606920435761) := hBridge9.trans hBridge8
  have hInt11 : (33725130808210602246882555285507592668245730323027482349649183828616081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (323085807630606920435761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10896111124618585533148958929008684017874907878624800708977056135319189853905239696222092072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42087339589405349267134423507274954077127010199583233199580049 : Int) * (347843445869230540849 : Int) * (10896111124618585533148958929008684017874907878624800708977056135319189853905239696222092072641 : Int) = (14639805230247243144702604484624503314019082748985918136230370025891863751939921601 : Int) * 33725130808210602246882555285507592668245730323027482349649183828616081 * 323085807630606920435761 := rfl
  have hBridge15 : (q11EdgeS004G002082P00LogP3 * (q11EdgeS004G002082P00LogY ^ 2)) = N3.frac (14639805230247243144702604484624503314019082748985918136230370025891863751939921601) (10896111124618585533148958929008684017874907878624800708977056135319189853905239696222092072641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10896111124618585533148958929008684017874907878624800708977056135319189853905239696222092072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10896111124618585533148958929008684017874907878624800708977056135319189853905239696222092072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14639805230247243144702604484624503314019082748985918136230370025891863751939921601 : Int) * 10896111124618585533148958929008684017874907878624800708977056135319189853905239696222092072641 = (14639805230247243144702604484624503314019082748985918136230370025891863751939921601 : Int) * 10896111124618585533148958929008684017874907878624800708977056135319189853905239696222092072641 := rfl
  have hBridge19 : (q11EdgeS004G002082P00LogP3 * (q11EdgeS004G002082P00LogY ^ 2)) = q11EdgeS004G002082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P00LogY ^ 2) 3 q11EdgeS004G002082P00LogP3 q11EdgeS004G002082P00LogP4 q11EdgeS004G002082P00LogP3_exact hBridge19
theorem q11EdgeS004G002082P00LogP5_exact : (q11EdgeS004G002082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G002082P00LogP5 := by
  have hBridge1 : q11EdgeS004G002082P00LogP5 = N3.frac (5092360298143585075417817577065289229591404459470132202802266551271327684610790625409111871191887979249) (3520378862730236355197519324379168727862305410645225546210531468763161158440474958031608135141470379436992339386114801) := rfl
  have hBridge2 : q11EdgeS004G002082P00LogP4 = N3.frac (14639805230247243144702604484624503314019082748985918136230370025891863751939921601) (10896111124618585533148958929008684017874907878624800708977056135319189853905239696222092072641) := rfl
  have hBridge3 : q11EdgeS004G002082P00LogY = N3.frac (18650561543) (568406375431) := rfl
  have hInt4 : (568406375431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (568406375431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (323085807630606920435761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (18650561543 : Int) * (18650561543 : Int) * (323085807630606920435761 : Int) = (347843445869230540849 : Int) * 568406375431 * 568406375431 := rfl
  have hBridge8 : (q11EdgeS004G002082P00LogY * q11EdgeS004G002082P00LogY) = N3.frac (347843445869230540849) (323085807630606920435761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P00LogY ^ 2) = (q11EdgeS004G002082P00LogY * q11EdgeS004G002082P00LogY) := pow_two q11EdgeS004G002082P00LogY
  have hBridge10 : (q11EdgeS004G002082P00LogY ^ 2) = N3.frac (347843445869230540849) (323085807630606920435761) := hBridge9.trans hBridge8
  have hInt11 : (10896111124618585533148958929008684017874907878624800708977056135319189853905239696222092072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (323085807630606920435761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3520378862730236355197519324379168727862305410645225546210531468763161158440474958031608135141470379436992339386114801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14639805230247243144702604484624503314019082748985918136230370025891863751939921601 : Int) * (347843445869230540849 : Int) * (3520378862730236355197519324379168727862305410645225546210531468763161158440474958031608135141470379436992339386114801 : Int) = (5092360298143585075417817577065289229591404459470132202802266551271327684610790625409111871191887979249 : Int) * 10896111124618585533148958929008684017874907878624800708977056135319189853905239696222092072641 * 323085807630606920435761 := rfl
  have hBridge15 : (q11EdgeS004G002082P00LogP4 * (q11EdgeS004G002082P00LogY ^ 2)) = N3.frac (5092360298143585075417817577065289229591404459470132202802266551271327684610790625409111871191887979249) (3520378862730236355197519324379168727862305410645225546210531468763161158440474958031608135141470379436992339386114801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3520378862730236355197519324379168727862305410645225546210531468763161158440474958031608135141470379436992339386114801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3520378862730236355197519324379168727862305410645225546210531468763161158440474958031608135141470379436992339386114801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5092360298143585075417817577065289229591404459470132202802266551271327684610790625409111871191887979249 : Int) * 3520378862730236355197519324379168727862305410645225546210531468763161158440474958031608135141470379436992339386114801 = (5092360298143585075417817577065289229591404459470132202802266551271327684610790625409111871191887979249 : Int) * 3520378862730236355197519324379168727862305410645225546210531468763161158440474958031608135141470379436992339386114801 := rfl
  have hBridge19 : (q11EdgeS004G002082P00LogP4 * (q11EdgeS004G002082P00LogY ^ 2)) = q11EdgeS004G002082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P00LogY ^ 2) 4 q11EdgeS004G002082P00LogP4 q11EdgeS004G002082P00LogP5 q11EdgeS004G002082P00LogP4_exact hBridge19
theorem q11EdgeS004G002082P00LogP6_exact : (q11EdgeS004G002082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G002082P00LogP6 := by
  have hBridge1 : q11EdgeS004G002082P00LogP6 = N3.frac (1771344153713926833437241826153217222706150164792804693614912565605833659303529047156554437051643844444931883269029958842401) (1137384448030915909513190127740462679595011050427136629422772313933556265067856384226417032034568493642314868448756132293445171228255691798561) := rfl
  have hBridge2 : q11EdgeS004G002082P00LogP5 = N3.frac (5092360298143585075417817577065289229591404459470132202802266551271327684610790625409111871191887979249) (3520378862730236355197519324379168727862305410645225546210531468763161158440474958031608135141470379436992339386114801) := rfl
  have hBridge3 : q11EdgeS004G002082P00LogY = N3.frac (18650561543) (568406375431) := rfl
  have hInt4 : (568406375431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (568406375431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (323085807630606920435761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (18650561543 : Int) * (18650561543 : Int) * (323085807630606920435761 : Int) = (347843445869230540849 : Int) * 568406375431 * 568406375431 := rfl
  have hBridge8 : (q11EdgeS004G002082P00LogY * q11EdgeS004G002082P00LogY) = N3.frac (347843445869230540849) (323085807630606920435761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P00LogY ^ 2) = (q11EdgeS004G002082P00LogY * q11EdgeS004G002082P00LogY) := pow_two q11EdgeS004G002082P00LogY
  have hBridge10 : (q11EdgeS004G002082P00LogY ^ 2) = N3.frac (347843445869230540849) (323085807630606920435761) := hBridge9.trans hBridge8
  have hInt11 : (3520378862730236355197519324379168727862305410645225546210531468763161158440474958031608135141470379436992339386114801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (323085807630606920435761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1137384448030915909513190127740462679595011050427136629422772313933556265067856384226417032034568493642314868448756132293445171228255691798561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5092360298143585075417817577065289229591404459470132202802266551271327684610790625409111871191887979249 : Int) * (347843445869230540849 : Int) * (1137384448030915909513190127740462679595011050427136629422772313933556265067856384226417032034568493642314868448756132293445171228255691798561 : Int) = (1771344153713926833437241826153217222706150164792804693614912565605833659303529047156554437051643844444931883269029958842401 : Int) * 3520378862730236355197519324379168727862305410645225546210531468763161158440474958031608135141470379436992339386114801 * 323085807630606920435761 := rfl
  have hBridge15 : (q11EdgeS004G002082P00LogP5 * (q11EdgeS004G002082P00LogY ^ 2)) = N3.frac (1771344153713926833437241826153217222706150164792804693614912565605833659303529047156554437051643844444931883269029958842401) (1137384448030915909513190127740462679595011050427136629422772313933556265067856384226417032034568493642314868448756132293445171228255691798561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1137384448030915909513190127740462679595011050427136629422772313933556265067856384226417032034568493642314868448756132293445171228255691798561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1137384448030915909513190127740462679595011050427136629422772313933556265067856384226417032034568493642314868448756132293445171228255691798561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1771344153713926833437241826153217222706150164792804693614912565605833659303529047156554437051643844444931883269029958842401 : Int) * 1137384448030915909513190127740462679595011050427136629422772313933556265067856384226417032034568493642314868448756132293445171228255691798561 = (1771344153713926833437241826153217222706150164792804693614912565605833659303529047156554437051643844444931883269029958842401 : Int) * 1137384448030915909513190127740462679595011050427136629422772313933556265067856384226417032034568493642314868448756132293445171228255691798561 := rfl
  have hBridge19 : (q11EdgeS004G002082P00LogP5 * (q11EdgeS004G002082P00LogY ^ 2)) = q11EdgeS004G002082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P00LogY ^ 2) 5 q11EdgeS004G002082P00LogP5 q11EdgeS004G002082P00LogP6 q11EdgeS004G002082P00LogP5_exact hBridge19
def q11EdgeS004G002082P00LogPositive : QI := ⟨((1596427076563 : Rat) / 1099511627776), ((1596427076565 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G002082P00LogPositive_exact : logPos q11EdgeS004G002082P00LogArgument q11EdgeS004G002082P00LogK = q11EdgeS004G002082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G002082P00LogArgument q11EdgeS004G002082P00LogK q11EdgeS004G002082P00LogDown q11EdgeS004G002082P00LogUp q11EdgeS004G002082P00LogY q11EdgeS004G002082P00LogH0 q11EdgeS004G002082P00LogP6 q11EdgeS004G002082P00LogPositive
    q11EdgeS004G002082P00LogDown_exact q11EdgeS004G002082P00LogUp_exact q11EdgeS004G002082P00LogY_exact q11EdgeS004G002082P00LogH0_exact q11EdgeS004G002082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082P00LogDown = N3.frac (293528468487) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G002082P00LogUp = N3.frac (1174113873949) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G002082P00LogY = N3.frac (18650561543) (568406375431) := rfl
  have hBridge7 : q11EdgeS004G002082P00LogH0 = N3.frac (12202493202045147955865814389503723851653406240211877827207949886822317790513027906230727943790948657784993492799357994668) (12198112759360268970759404458973819642042888247885706517619491539264353413996245729579522188265194864749178455972887785465) := rfl
  have hBridge8 : q11EdgeS004G002082P00LogP6 = N3.frac (1771344153713926833437241826153217222706150164792804693614912565605833659303529047156554437051643844444931883269029958842401) (1137384448030915909513190127740462679595011050427136629422772313933556265067856384226417032034568493642314868448756132293445171228255691798561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (293528468487 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293528468486 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G002082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (568406375431 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 568406375430 rfl
  have hInt15 : (0 : Int) * 568406375431 ≤ (18650561543 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18650561543 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G002082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (568406375431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12198112759360268970759404458973819642042888247885706517619491539264353413996245729579522188265194864749178455972887785465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6933485060646604403978610012081448364455111969231300690832708324270422144191416620191908390712661014882994797094542158942252974910415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18650561543 : Int) * (12202493202045147955865814389503723851653406240211877827207949886822317790513027906230727943790948657784993492799357994668 : Int) * (6933485060646604403978610012081448364455111969231300690832708324270422144191416620191908390712661014882994797094542158942252974910415 : Int) = (227583350442782165415416019121254174922938855388651868775938989223039522657867008508432624673362932668372267199308953630444599852724 : Int) * 568406375431 * 12198112759360268970759404458973819642042888247885706517619491539264353413996245729579522188265194864749178455972887785465 := rfl
  have hBridge21 : (q11EdgeS004G002082P00LogY * q11EdgeS004G002082P00LogH0) = N3.frac (227583350442782165415416019121254174922938855388651868775938989223039522657867008508432624673362932668372267199308953630444599852724) (6933485060646604403978610012081448364455111969231300690832708324270422144191416620191908390712661014882994797094542158942252974910415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (6933485060646604403978610012081448364455111969231300690832708324270422144191416620191908390712661014882994797094542158942252974910415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6933485060646604403978610012081448364455111969231300690832708324270422144191416620191908390712661014882994797094542158942252974910415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (227583350442782165415416019121254174922938855388651868775938989223039522657867008508432624673362932668372267199308953630444599852724 : Int) * (6933485060646604403978610012081448364455111969231300690832708324270422144191416620191908390712661014882994797094542158942252974910415 : Int) = (455166700885564330830832038242508349845877710777303737551877978446079045315734017016865249346725865336744534398617907260889199705448 : Int) * 1 * 6933485060646604403978610012081448364455111969231300690832708324270422144191416620191908390712661014882994797094542158942252974910415 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G002082P00LogY * q11EdgeS004G002082P00LogH0)) = N3.frac (455166700885564330830832038242508349845877710777303737551877978446079045315734017016865249346725865336744534398617907260889199705448) (6933485060646604403978610012081448364455111969231300690832708324270422144191416620191908390712661014882994797094542158942252974910415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (568406375431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1137384448030915909513190127740462679595011050427136629422772313933556265067856384226417032034568493642314868448756132293445171228255691798561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (646496571576841497157545172194928277587526114163680695894012240694549574791122126622990986018613692967337761743397054717351499057581984147715491391554791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18650561543 : Int) * (1771344153713926833437241826153217222706150164792804693614912565605833659303529047156554437051643844444931883269029958842401 : Int) * (646496571576841497157545172194928277587526114163680695894012240694549574791122126622990986018613692967337761743397054717351499057581984147715491391554791 : Int) = (33036563152674844423220388906844284759528590653067795781844185947395625742661363011081467684061402990137320763351935273300956888384743 : Int) * 568406375431 * 1137384448030915909513190127740462679595011050427136629422772313933556265067856384226417032034568493642314868448756132293445171228255691798561 := rfl
  have hBridge31 : (q11EdgeS004G002082P00LogY * q11EdgeS004G002082P00LogP6) = N3.frac (33036563152674844423220388906844284759528590653067795781844185947395625742661363011081467684061402990137320763351935273300956888384743) (646496571576841497157545172194928277587526114163680695894012240694549574791122126622990986018613692967337761743397054717351499057581984147715491391554791) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (568406375431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (568406375431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (323085807630606920435761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (18650561543 : Int) * (18650561543 : Int) * (323085807630606920435761 : Int) = (347843445869230540849 : Int) * 568406375431 * 568406375431 := rfl
  have hBridge36 : (q11EdgeS004G002082P00LogY * q11EdgeS004G002082P00LogY) = N3.frac (347843445869230540849) (323085807630606920435761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G002082P00LogY ^ 2) = (q11EdgeS004G002082P00LogY * q11EdgeS004G002082P00LogY) := pow_two q11EdgeS004G002082P00LogY
  have hBridge38 : (q11EdgeS004G002082P00LogY ^ 2) = N3.frac (347843445869230540849) (323085807630606920435761) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (323085807630606920435761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (323085807630606920435761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 323085807630606920435761 - (347843445869230540849 : Int) * 1) * (323085807630606920435761 : Int) = (322737964184737689894912 : Int) * 1 * 323085807630606920435761 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G002082P00LogY ^ 2)) = N3.frac (322737964184737689894912) (323085807630606920435761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (646496571576841497157545172194928277587526114163680695894012240694549574791122126622990986018613692967337761743397054717351499057581984147715491391554791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (323085807630606920435761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (645800534827814615260671752014657115945993506521166198613109526083159484417925915191439222293273780079266556916656164575592320781836603485343302572572672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (322737964184737689894912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (33036563152674844423220388906844284759528590653067795781844185947395625742661363011081467684061402990137320763351935273300956888384743 : Int) * 323085807630606920435761 * (645800534827814615260671752014657115945993506521166198613109526083159484417925915191439222293273780079266556916656164575592320781836603485343302572572672 : Int) = (33036563152674844423220388906844284759528590653067795781844185947395625742661363011081467684061402990137320763351935273300956888384743 : Int) * 646496571576841497157545172194928277587526114163680695894012240694549574791122126622990986018613692967337761743397054717351499057581984147715491391554791 * (322737964184737689894912 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G002082P00LogY * q11EdgeS004G002082P00LogP6) / ((1 : Rat) - (q11EdgeS004G002082P00LogY ^ 2))) = N3.frac (33036563152674844423220388906844284759528590653067795781844185947395625742661363011081467684061402990137320763351935273300956888384743) (645800534827814615260671752014657115945993506521166198613109526083159484417925915191439222293273780079266556916656164575592320781836603485343302572572672) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (645800534827814615260671752014657115945993506521166198613109526083159484417925915191439222293273780079266556916656164575592320781836603485343302572572672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (322900267413907307630335876007328557972996753260583099306554763041579742208962957595719611146636890039633278458328082287796160390918301742671651286286336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (33036563152674844423220388906844284759528590653067795781844185947395625742661363011081467684061402990137320763351935273300956888384743 : Int) * (322900267413907307630335876007328557972996753260583099306554763041579742208962957595719611146636890039633278458328082287796160390918301742671651286286336 : Int) = (33036563152674844423220388906844284759528590653067795781844185947395625742661363011081467684061402990137320763351935273300956888384743 : Int) * 1 * 645800534827814615260671752014657115945993506521166198613109526083159484417925915191439222293273780079266556916656164575592320781836603485343302572572672 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G002082P00LogY * q11EdgeS004G002082P00LogP6) / ((1 : Rat) - (q11EdgeS004G002082P00LogY ^ 2)))) = N3.frac (33036563152674844423220388906844284759528590653067795781844185947395625742661363011081467684061402990137320763351935273300956888384743) (322900267413907307630335876007328557972996753260583099306554763041579742208962957595719611146636890039633278458328082287796160390918301742671651286286336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS004G002082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G002082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G002082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G002082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1174113873949 : Int) * 274877906944 - (293528468487 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS004G002082P00LogUp - q11EdgeS004G002082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1174113873948 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (293528468487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1174113873948 : Int) = (1 : Int) * 1099511627776 * (293528468487 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G002082P00LogUp - q11EdgeS004G002082P00LogDown) / q11EdgeS004G002082P00LogDown) = N3.frac (1) (1174113873948) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (6933485060646604403978610012081448364455111969231300690832708324270422144191416620191908390712661014882994797094542158942252974910415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (322900267413907307630335876007328557972996753260583099306554763041579742208962957595719611146636890039633278458328082287796160390918301742671651286286336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (372949808863062940313037936788464484458811250015973479699070751313024602251352216023056150874365607995776436619368935042404565251510638512785757235660718080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((455166700885564330830832038242508349845877710777303737551877978446079045315734017016865249346725865336744534398617907260889199705448 : Int) * 322900267413907307630335876007328557972996753260583099306554763041579742208962957595719611146636890039633278458328082287796160390918301742671651286286336 - (33036563152674844423220388906844284759528590653067795781844185947395625742661363011081467684061402990137320763351935273300956888384743 : Int) * 6933485060646604403978610012081448364455111969231300690832708324270422144191416620191908390712661014882994797094542158942252974910415) * (372949808863062940313037936788464484458811250015973479699070751313024602251352216023056150874365607995776436619368935042404565251510638512785757235660718080 : Int) = (24483262401415078955518221393623686392317194361037926521072318324649751304705034098700871013974651833907390745267485791681161000270952540866198079994601931 : Int) * 6933485060646604403978610012081448364455111969231300690832708324270422144191416620191908390712661014882994797094542158942252974910415 * 322900267413907307630335876007328557972996753260583099306554763041579742208962957595719611146636890039633278458328082287796160390918301742671651286286336 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G002082P00LogY * q11EdgeS004G002082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G002082P00LogY * q11EdgeS004G002082P00LogP6) / ((1 : Rat) - (q11EdgeS004G002082P00LogY ^ 2))))) = N3.frac (24483262401415078955518221393623686392317194361037926521072318324649751304705034098700871013974651833907390745267485791681161000270952540866198079994601931) (372949808863062940313037936788464484458811250015973479699070751313024602251352216023056150874365607995776436619368935042404565251510638512785757235660718080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G002082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (372949808863062940313037936788464484458811250015973479699070751313024602251352216023056150874365607995776436619368935042404565251510638512785757235660718080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (35567265402132314711860459975096176572686314584348056764514041072180233216414662935548415267406998443200725233017819885483223462248863078383041118208000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((24483262401415078955518221393623686392317194361037926521072318324649751304705034098700871013974651833907390745267485791681161000270952540866198079994601931 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 372949808863062940313037936788464484458811250015973479699070751313024602251352216023056150874365607995776436619368935042404565251510638512785757235660718080) * (35567265402132314711860459975096176572686314584348056764514041072180233216414662935548415267406998443200725233017819885483223462248863078383041118208000000000000000000000 : Int) = (51641605320837043540780727560173814293520636426538541574655364101026824162453685131502035689332424735169080693927081991591780302227604751781545929101787697864475588176347 : Int) * 372949808863062940313037936788464484458811250015973479699070751313024602251352216023056150874365607995776436619368935042404565251510638512785757235660718080 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G002082P00LogY * q11EdgeS004G002082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G002082P00LogY * q11EdgeS004G002082P00LogP6) / ((1 : Rat) - (q11EdgeS004G002082P00LogY ^ 2))))) + ((q11EdgeS004G002082P00LogK : Rat) * L2.lo)) = N3.frac (51641605320837043540780727560173814293520636426538541574655364101026824162453685131502035689332424735169080693927081991591780302227604751781545929101787697864475588176347) (35567265402132314711860459975096176572686314584348056764514041072180233216414662935548415267406998443200725233017819885483223462248863078383041118208000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (6933485060646604403978610012081448364455111969231300690832708324270422144191416620191908390712661014882994797094542158942252974910415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (322900267413907307630335876007328557972996753260583099306554763041579742208962957595719611146636890039633278458328082287796160390918301742671651286286336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (372949808863062940313037936788464484458811250015973479699070751313024602251352216023056150874365607995776436619368935042404565251510638512785757235660718080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((455166700885564330830832038242508349845877710777303737551877978446079045315734017016865249346725865336744534398617907260889199705448 : Int) * 322900267413907307630335876007328557972996753260583099306554763041579742208962957595719611146636890039633278458328082287796160390918301742671651286286336 + (33036563152674844423220388906844284759528590653067795781844185947395625742661363011081467684061402990137320763351935273300956888384743 : Int) * 6933485060646604403978610012081448364455111969231300690832708324270422144191416620191908390712661014882994797094542158942252974910415) * (372949808863062940313037936788464484458811250015973479699070751313024602251352216023056150874365607995776436619368935042404565251510638512785757235660718080 : Int) = (24483262401415079031832682276302577009956292735848224315583362733236359560765103637184766479522400389505581095449326698898371963613923022191408492163358261 : Int) * 6933485060646604403978610012081448364455111969231300690832708324270422144191416620191908390712661014882994797094542158942252974910415 * 322900267413907307630335876007328557972996753260583099306554763041579742208962957595719611146636890039633278458328082287796160390918301742671651286286336 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G002082P00LogY * q11EdgeS004G002082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G002082P00LogY * q11EdgeS004G002082P00LogP6) / ((1 : Rat) - (q11EdgeS004G002082P00LogY ^ 2))))) = N3.frac (24483262401415079031832682276302577009956292735848224315583362733236359560765103637184766479522400389505581095449326698898371963613923022191408492163358261) (372949808863062940313037936788464484458811250015973479699070751313024602251352216023056150874365607995776436619368935042404565251510638512785757235660718080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (372949808863062940313037936788464484458811250015973479699070751313024602251352216023056150874365607995776436619368935042404565251510638512785757235660718080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1174113873948 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (372949808863062940313037936788464484458811250015973479699070751313024602251352216023056150874365607995776436619368935042404565251510638512785757235660718080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((24483262401415079031832682276302577009956292735848224315583362733236359560765103637184766479522400389505581095449326698898371963613923022191408492163358261 : Int) * 1174113873948 + (1 : Int) * 372949808863062940313037936788464484458811250015973479699070751313024602251352216023056150874365607995776436619368935042404565251510638512785757235660718080) * (372949808863062940313037936788464484458811250015973479699070751313024602251352216023056150874365607995776436619368935042404565251510638512785757235660718080 : Int) = (24483262401732722675382354196606979167667524582393796526440606410320825579536820182991874007497174787179595700164597439379003583803258600642597195681095221 : Int) * 372949808863062940313037936788464484458811250015973479699070751313024602251352216023056150874365607995776436619368935042404565251510638512785757235660718080 * 1174113873948 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G002082P00LogY * q11EdgeS004G002082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G002082P00LogY * q11EdgeS004G002082P00LogP6) / ((1 : Rat) - (q11EdgeS004G002082P00LogY ^ 2))))) + ((q11EdgeS004G002082P00LogUp - q11EdgeS004G002082P00LogDown) / q11EdgeS004G002082P00LogDown)) = N3.frac (24483262401732722675382354196606979167667524582393796526440606410320825579536820182991874007497174787179595700164597439379003583803258600642597195681095221) (372949808863062940313037936788464484458811250015973479699070751313024602251352216023056150874365607995776436619368935042404565251510638512785757235660718080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G002082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (372949808863062940313037936788464484458811250015973479699070751313024602251352216023056150874365607995776436619368935042404565251510638512785757235660718080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (35567265402132314711860459975096176572686314584348056764514041072180233216414662935548415267406998443200725233017819885483223462248863078383041118208000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((24483262401732722675382354196606979167667524582393796526440606410320825579536820182991874007497174787179595700164597439379003583803258600642597195681095221 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 372949808863062940313037936788464484458811250015973479699070751313024602251352216023056150874365607995776436619368935042404565251510638512785757235660718080) * (35567265402132314711860459975096176572686314584348056764514041072180233216414662935548415267406998443200725233017819885483223462248863078383041118208000000000000000000000 : Int) = (51641605320867336406592078613479384767761550398909909885038770795982938095466640566960891527919730508457647021655910694870264213433949731054503563664233773973939424319013 : Int) * 372949808863062940313037936788464484458811250015973479699070751313024602251352216023056150874365607995776436619368935042404565251510638512785757235660718080 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G002082P00LogY * q11EdgeS004G002082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G002082P00LogY * q11EdgeS004G002082P00LogP6) / ((1 : Rat) - (q11EdgeS004G002082P00LogY ^ 2))))) + ((q11EdgeS004G002082P00LogUp - q11EdgeS004G002082P00LogDown) / q11EdgeS004G002082P00LogDown)) + ((q11EdgeS004G002082P00LogK : Rat) * L2.hi)) = N3.frac (51641605320867336406592078613479384767761550398909909885038770795982938095466640566960891527919730508457647021655910694870264213433949731054503563664233773973939424319013) (35567265402132314711860459975096176572686314584348056764514041072180233216414662935548415267406998443200725233017819885483223462248863078383041118208000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (35567265402132314711860459975096176572686314584348056764514041072180233216414662935548415267406998443200725233017819885483223462248863078383041118208000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1596427076563 : Int) * 35567265402132314711860459975096176572686314584348056764514041072180233216414662935548415267406998443200725233017819885483223462248863078383041118208000000000000000000000 ≤ (51641605320837043540780727560173814293520636426538541574655364101026824162453685131502035689332424735169080693927081991591780302227604751781545929101787697864475588176347 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12854712395534576741034592667148339661552954107242500703958565582772346582983602141470137177135640017196396559224430984443261679372947006192931911437233000390309311414272 rfl
  have hInt114 : (51641605320837043540780727560173814293520636426538541574655364101026824162453685131502035689332424735169080693927081991591780302227604751781545929101787697864475588176347 : Int) * 1099511627776 < ((1596427076563 : Int)+1) * 35567265402132314711860459975096176572686314584348056764514041072180233216414662935548415267406998443200725233017819885483223462248863078383041118208000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22712553006597737970825867307947836911133360477105556060555475489407886633431060794078278090271358426004328673793388901039961782875916072190109206770766999609690688585727 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G002082P00LogY * q11EdgeS004G002082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G002082P00LogY * q11EdgeS004G002082P00LogP6) / ((1 : Rat) - (q11EdgeS004G002082P00LogY ^ 2))))) + ((q11EdgeS004G002082P00LogK : Rat) * L2.lo))) = N3.frac (1596427076563) 1099511627776 := root129_rdn_cert (1596427076563 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (35567265402132314711860459975096176572686314584348056764514041072180233216414662935548415267406998443200725233017819885483223462248863078383041118208000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1596427076565 : Int)-1) * 35567265402132314711860459975096176572686314584348056764514041072180233216414662935548415267406998443200725233017819885483223462248863078383041118208000000000000000000000 < (51641605320867336406592078613479384767761550398909909885038770795982938095466640566960891527919730508457647021655910694870264213433949731054503563664233773973939424319013 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10594805191640797586954070352963762828892101248976741770857643880980168304482431765571804988482625144462803989803764146875454196938713723451533456569800636218343935705087 rfl
  have hInt118 : (51641605320867336406592078613479384767761550398909909885038770795982938095466640566960891527919730508457647021655910694870264213433949731054503563664233773973939424319013 : Int) * 1099511627776 ≤ (1596427076565 : Int) * 35567265402132314711860459975096176572686314584348056764514041072180233216414662935548415267406998443200725233017819885483223462248863078383041118208000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24972460210491517124906389622132413743794213335371314993656397191200064911932231169976610278924373298737921243214055738607769265310149354931507661638199363781656064294912 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G002082P00LogY * q11EdgeS004G002082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G002082P00LogY * q11EdgeS004G002082P00LogP6) / ((1 : Rat) - (q11EdgeS004G002082P00LogY ^ 2))))) + ((q11EdgeS004G002082P00LogUp - q11EdgeS004G002082P00LogDown) / q11EdgeS004G002082P00LogDown)) + ((q11EdgeS004G002082P00LogK : Rat) * L2.hi))) = N3.frac (1596427076565) 1099511627776 := root129_rup_cert (1596427076565 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G002082P00LogPositive.lo = N3.frac (1596427076563) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G002082P00LogPositive.hi = N3.frac (1596427076565) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1596427076563 : Int) * 1099511627776 = (1596427076563 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G002082P00LogY * q11EdgeS004G002082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G002082P00LogY * q11EdgeS004G002082P00LogP6) / ((1 : Rat) - (q11EdgeS004G002082P00LogY ^ 2))))) + ((q11EdgeS004G002082P00LogK : Rat) * L2.lo))) = q11EdgeS004G002082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1596427076565 : Int) * 1099511627776 = (1596427076565 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G002082P00LogY * q11EdgeS004G002082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G002082P00LogY * q11EdgeS004G002082P00LogP6) / ((1 : Rat) - (q11EdgeS004G002082P00LogY ^ 2))))) + ((q11EdgeS004G002082P00LogUp - q11EdgeS004G002082P00LogDown) / q11EdgeS004G002082P00LogDown)) + ((q11EdgeS004G002082P00LogK : Rat) * L2.hi))) = q11EdgeS004G002082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G002082P00LogValue : QI := ⟨((1596427076563 : Rat) / 1099511627776), ((1596427076565 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G002082P00LogValue_exact : logI q11EdgeS004G002082P00LogArgument = q11EdgeS004G002082P00LogValue := by
  refine q11LogI082_exact q11EdgeS004G002082P00LogArgument q11EdgeS004G002082P00LogK q11EdgeS004G002082P00LogPositive q11EdgeS004G002082P00LogValue q11EdgeS004G002082P00LogK_exact q11EdgeS004G002082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082P00LogArgument = N3.frac (196056035641382455042965919168824669231121) (45899698416464698554626229918678025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (45899698416464698554626229918678025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45899698416464698554626229918678024999999 rfl
  have hInt7 : (0 : Int) * 45899698416464698554626229918678025000000 < (196056035641382455042965919168824669231121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196056035641382455042965919168824669231120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G002082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G002082P00LogPositive.lo = N3.frac (1596427076563) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G002082P00LogPositive.hi = N3.frac (1596427076565) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G002082P00LogValue.lo = N3.frac (1596427076563) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G002082P00LogValue.hi = N3.frac (1596427076565) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1596427076563 : Int) * 1099511627776 = (1596427076563 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G002082P00LogPositive.lo = q11EdgeS004G002082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1596427076565 : Int) * 1099511627776 = (1596427076565 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G002082P00LogPositive.hi = q11EdgeS004G002082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G002082P00AtanMagnitude : Rat := ((425580291962423135511 : Rat) / 122218864070000000000)
def q11EdgeS004G002082P00AtanReduced : Rat := ((122218864070000000000 : Rat) / 425580291962423135511)
def q11EdgeS004G002082P00AtanRatio : Rat := ((3723244959857462617 : Rat) / 107325884230570149532)
def q11EdgeS004G002082P00AtanDown : Rat := ((19071592821 : Rat) / 549755813888)
def q11EdgeS004G002082P00AtanUp : Rat := ((38143185643 : Rat) / 1099511627776)
def q11EdgeS004G002082P00AtanIndex : Nat := 1
theorem q11EdgeS004G002082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G002082P00AtanArgument = q11EdgeS004G002082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G002082P00AtanArgument = N3.frac (425580291962423135511) (122218864070000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (122218864070000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122218864069999999999 rfl
  have hInt5 : (0 : Int) * 122218864070000000000 ≤ (425580291962423135511 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 425580291962423135511 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G002082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G002082P00AtanMagnitude = N3.frac (425580291962423135511) (122218864070000000000) := rfl
  have hInt8 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (425580291962423135511 : Int) * 122218864070000000000 = (425580291962423135511 : Int) * 122218864070000000000 := rfl
  have hBridge11 : q11EdgeS004G002082P00AtanArgument = q11EdgeS004G002082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G002082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G002082P00AtanMagnitude = q11EdgeS004G002082P00AtanReduced := by
  have hBridge1 : q11EdgeS004G002082P00AtanMagnitude = N3.frac (425580291962423135511) (122218864070000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (122218864070000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122218864069999999999 rfl
  have hInt5 : (1 : Int) * 122218864070000000000 < (425580291962423135511 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303361427892423135510 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G002082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (425580291962423135511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (425580291962423135511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 122218864070000000000 * (425580291962423135511 : Int) = (122218864070000000000 : Int) * 1 * (425580291962423135511 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G002082P00AtanMagnitude) = N3.frac (122218864070000000000) (425580291962423135511) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G002082P00AtanReduced = N3.frac (122218864070000000000) (425580291962423135511) := rfl
  have hInt14 : (425580291962423135511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (425580291962423135511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (122218864070000000000 : Int) * 425580291962423135511 = (122218864070000000000 : Int) * 425580291962423135511 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G002082P00AtanMagnitude) = q11EdgeS004G002082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G002082P00AtanIndex_exact : atIdx q11EdgeS004G002082P00AtanReduced = q11EdgeS004G002082P00AtanIndex := by
  have hBridge1 : q11EdgeS004G002082P00AtanReduced = N3.frac (122218864070000000000) (425580291962423135511) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (425580291962423135511 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 425580291962423135510 rfl
  have hInt12 : (1 : Int) * 425580291962423135511 ≤ (122218864070000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 552170620597576864489 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G002082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (425580291962423135511 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 425580291962423135510 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (122218864070000000000 : Int) * 8 < (3 : Int) * 425580291962423135511 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 298989963327269406532 rfl
  have hBridge25 : q11EdgeS004G002082P00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G002082P00AtanIndex]
theorem q11EdgeS004G002082P00AtanRatio_exact : (q11EdgeS004G002082P00AtanReduced - (q11EdgeS004G002082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G002082P00AtanReduced * ((q11EdgeS004G002082P00AtanIndex : Rat) / 4)) = q11EdgeS004G002082P00AtanRatio := by
  have hBridge1 : q11EdgeS004G002082P00AtanReduced = N3.frac (122218864070000000000) (425580291962423135511) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G002082P00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G002082P00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G002082P00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G002082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (425580291962423135511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1702321167849692542044 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((122218864070000000000 : Int) * 4 - (1 : Int) * 425580291962423135511) * (1702321167849692542044 : Int) = (63295164317576864489 : Int) * 425580291962423135511 * 4 := rfl
  have hBridge16 : (q11EdgeS004G002082P00AtanReduced - ((q11EdgeS004G002082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (63295164317576864489) (1702321167849692542044) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (425580291962423135511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (425580291962423135511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (122218864070000000000 : Int) * (1 : Int) * (425580291962423135511 : Int) = (30554716017500000000 : Int) * 425580291962423135511 * 4 := rfl
  have hBridge22 : (q11EdgeS004G002082P00AtanReduced * ((q11EdgeS004G002082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (30554716017500000000) (425580291962423135511) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (425580291962423135511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (425580291962423135511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 425580291962423135511 + (30554716017500000000 : Int) * 1) * (425580291962423135511 : Int) = (456135007979923135511 : Int) * 1 * 425580291962423135511 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G002082P00AtanReduced * ((q11EdgeS004G002082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (456135007979923135511) (425580291962423135511) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1702321167849692542044 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (425580291962423135511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (107325884230570149532 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (456135007979923135511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (63295164317576864489 : Int) * 425580291962423135511 * (107325884230570149532 : Int) = (3723244959857462617 : Int) * 1702321167849692542044 * (456135007979923135511 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G002082P00AtanReduced - ((q11EdgeS004G002082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G002082P00AtanReduced * ((q11EdgeS004G002082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3723244959857462617) (107325884230570149532) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G002082P00AtanRatio = N3.frac (3723244959857462617) (107325884230570149532) := rfl
  have hInt35 : (107325884230570149532 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (107325884230570149532 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3723244959857462617 : Int) * 107325884230570149532 = (3723244959857462617 : Int) * 107325884230570149532 := rfl
  have hBridge38 : ((q11EdgeS004G002082P00AtanReduced - ((q11EdgeS004G002082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G002082P00AtanReduced * ((q11EdgeS004G002082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G002082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G002082P00AtanDown_exact : rdn q11EdgeS004G002082P00AtanRatio = q11EdgeS004G002082P00AtanDown := by
  have hBridge1 : q11EdgeS004G002082P00AtanRatio = N3.frac (3723244959857462617) (107325884230570149532) := rfl
  have hInt2 : 0 < (107325884230570149532 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (38143185642 : Int) * 107325884230570149532 ≤ (3723244959857462617 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23228953855963430248 rfl
  have hInt4 : (3723244959857462617 : Int) * 1099511627776 < ((38143185642 : Int)+1) * 107325884230570149532 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84096930374606719283 rfl
  have hBridge5 : (rdn q11EdgeS004G002082P00AtanRatio) = N3.frac (38143185642) 1099511627776 := root129_rdn_cert (38143185642 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G002082P00AtanDown = N3.frac (19071592821) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38143185642 : Int) * 549755813888 = (19071592821 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G002082P00AtanRatio) = q11EdgeS004G002082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G002082P00AtanUp_exact : rup q11EdgeS004G002082P00AtanRatio = q11EdgeS004G002082P00AtanUp := by
  have hBridge1 : q11EdgeS004G002082P00AtanRatio = N3.frac (3723244959857462617) (107325884230570149532) := rfl
  have hInt2 : 0 < (107325884230570149532 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((38143185643 : Int)-1) * 107325884230570149532 < (3723244959857462617 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23228953855963430247 rfl
  have hInt4 : (3723244959857462617 : Int) * 1099511627776 ≤ (38143185643 : Int) * 107325884230570149532 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 84096930374606719284 rfl
  have hBridge5 : (rup q11EdgeS004G002082P00AtanRatio) = N3.frac (38143185643) 1099511627776 := root129_rup_cert (38143185643 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G002082P00AtanUp = N3.frac (38143185643) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38143185643 : Int) * 1099511627776 = (38143185643 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G002082P00AtanRatio) = q11EdgeS004G002082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G002082P00AtanH0 : Rat := ((970476245419736927815596567913800083492218178951534237274828492667277615451876132118258085219262520734063661639727993173 : Rat) / (385 * 2 ^ 390))
def q11EdgeS004G002082P00AtanH1 : Rat := ((3210006689123358537769389058371086676526669709628502285972811437231684423513484541294424103810761 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS004G002082P00AtanH2 : Rat := ((2123912257931841436141374203980707113174454053006231640573946420949306213 : Rat) / (385 * 2 ^ 234))
def q11EdgeS004G002082P00AtanH3 : Rat := ((1003842795221982383432826332819055531225005003351 : Rat) / (77 * 2 ^ 156))
def q11EdgeS004G002082P00AtanH4 : Rat := ((3321272473065660061799615 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G002082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G002082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G002082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G002082P00AtanP1 : Rat := ((363725652730018738041 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G002082P00AtanP2 : Rat := ((132296350453878187465287213354974180517681 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G002082P00AtanP3 : Rat := ((48119576422636154470159851032546487238970992284667611707802921 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G002082P00AtanP4 : Rat := ((17502324343415355298551909113843079733628541410688810854762048260305177221153617761 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G002082P00AtanP5 : Rat := ((6366044346101246742741799381227823887821079221256237727743558917087299310067972760803928380086903946201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G002082P00AtanP6 : Rat := ((2315493635093921289370512433143416964724427558798815928890690144624838097591826350506320334981659499159718660768436976132241 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G002082P00AtanH6_exact : hsum (-q11EdgeS004G002082P00AtanDown ^ 2) 6 0 = q11EdgeS004G002082P00AtanH6 := by
  have hBridge1 : q11EdgeS004G002082P00AtanDown = N3.frac (19071592821) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19071592821 : Int) * (19071592821 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (363725652730018738041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G002082P00AtanDown * q11EdgeS004G002082P00AtanDown) = N3.frac (363725652730018738041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P00AtanDown ^ 2) = (q11EdgeS004G002082P00AtanDown * q11EdgeS004G002082P00AtanDown) := pow_two q11EdgeS004G002082P00AtanDown
  have hBridge8 : (q11EdgeS004G002082P00AtanDown ^ 2) = N3.frac (363725652730018738041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P00AtanDown ^ 2)) = N3.frac (-363725652730018738041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (363725652730018738041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G002082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G002082P00AtanH5_exact : hsum (-q11EdgeS004G002082P00AtanDown ^ 2) 5 1 = q11EdgeS004G002082P00AtanH5 := by
  have hBridge1 : q11EdgeS004G002082P00AtanDown = N3.frac (19071592821) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19071592821 : Int) * (19071592821 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (363725652730018738041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G002082P00AtanDown * q11EdgeS004G002082P00AtanDown) = N3.frac (363725652730018738041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P00AtanDown ^ 2) = (q11EdgeS004G002082P00AtanDown * q11EdgeS004G002082P00AtanDown) := pow_two q11EdgeS004G002082P00AtanDown
  have hBridge8 : (q11EdgeS004G002082P00AtanDown ^ 2) = N3.frac (363725652730018738041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P00AtanDown ^ 2)) = N3.frac (-363725652730018738041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (363725652730018738041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-363725652730018738041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G002082P00AtanDown ^ 2)) * q11EdgeS004G002082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G002082P00AtanDown ^ 2)) * q11EdgeS004G002082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G002082P00AtanDown ^ 2)) * q11EdgeS004G002082P00AtanH6)) = q11EdgeS004G002082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082P00AtanDown ^ 2) 5 0 q11EdgeS004G002082P00AtanH6 q11EdgeS004G002082P00AtanH5 q11EdgeS004G002082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_eda59d075ff416d7 : q11EdgeS004G002082P00AtanH4 = N3.frac (3321272473065660061799615) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G002082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P00AtanH4_exact : hsum (-q11EdgeS004G002082P00AtanDown ^ 2) 4 2 = q11EdgeS004G002082P00AtanH4 := by
  have hBridge1 : q11EdgeS004G002082P00AtanDown = N3.frac (19071592821) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19071592821 : Int) * (19071592821 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (363725652730018738041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G002082P00AtanDown * q11EdgeS004G002082P00AtanDown) = N3.frac (363725652730018738041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P00AtanDown ^ 2) = (q11EdgeS004G002082P00AtanDown * q11EdgeS004G002082P00AtanDown) := pow_two q11EdgeS004G002082P00AtanDown
  have hBridge8 : (q11EdgeS004G002082P00AtanDown ^ 2) = N3.frac (363725652730018738041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P00AtanDown ^ 2)) = N3.frac (-363725652730018738041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (363725652730018738041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P00AtanH4 = N3.frac (3321272473065660061799615) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_eda59d075ff416d7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-363725652730018738041 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-363725652730018738041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G002082P00AtanDown ^ 2)) * q11EdgeS004G002082P00AtanH5) = N3.frac (-363725652730018738041) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-363725652730018738041 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3321272473065660061799615 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G002082P00AtanDown ^ 2)) * q11EdgeS004G002082P00AtanH5)) = N3.frac (3321272473065660061799615) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3321272473065660061799615 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3321272473065660061799615 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G002082P00AtanDown ^ 2)) * q11EdgeS004G002082P00AtanH5)) = q11EdgeS004G002082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082P00AtanDown ^ 2) 4 1 q11EdgeS004G002082P00AtanH5 q11EdgeS004G002082P00AtanH4 q11EdgeS004G002082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b3d3b6116c7717ae : q11EdgeS004G002082P00AtanH3 = N3.frac (1003842795221982383432826332819055531225005003351) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G002082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P00AtanH3_exact : hsum (-q11EdgeS004G002082P00AtanDown ^ 2) 3 3 = q11EdgeS004G002082P00AtanH3 := by
  have hBridge1 : q11EdgeS004G002082P00AtanDown = N3.frac (19071592821) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19071592821 : Int) * (19071592821 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (363725652730018738041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G002082P00AtanDown * q11EdgeS004G002082P00AtanDown) = N3.frac (363725652730018738041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P00AtanDown ^ 2) = (q11EdgeS004G002082P00AtanDown * q11EdgeS004G002082P00AtanDown) := pow_two q11EdgeS004G002082P00AtanDown
  have hBridge8 : (q11EdgeS004G002082P00AtanDown ^ 2) = N3.frac (363725652730018738041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P00AtanDown ^ 2)) = N3.frac (-363725652730018738041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (363725652730018738041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P00AtanH3 = N3.frac (1003842795221982383432826332819055531225005003351) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b3d3b6116c7717ae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082P00AtanH4 = N3.frac (3321272473065660061799615) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_eda59d075ff416d7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-363725652730018738041 : Int) * (3321272473065660061799615 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-134225777573338976029569953341292112635517135 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082P00AtanDown ^ 2)) * q11EdgeS004G002082P00AtanH4) = N3.frac (-134225777573338976029569953341292112635517135) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-134225777573338976029569953341292112635517135 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1003842795221982383432826332819055531225005003351 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G002082P00AtanDown ^ 2)) * q11EdgeS004G002082P00AtanH4)) = N3.frac (1003842795221982383432826332819055531225005003351) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1003842795221982383432826332819055531225005003351 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1003842795221982383432826332819055531225005003351 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G002082P00AtanDown ^ 2)) * q11EdgeS004G002082P00AtanH4)) = q11EdgeS004G002082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082P00AtanDown ^ 2) 3 2 q11EdgeS004G002082P00AtanH4 q11EdgeS004G002082P00AtanH3 q11EdgeS004G002082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c342980a722896fe : q11EdgeS004G002082P00AtanH2 = N3.frac (2123912257931841436141374203980707113174454053006231640573946420949306213) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G002082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P00AtanH2_exact : hsum (-q11EdgeS004G002082P00AtanDown ^ 2) 2 4 = q11EdgeS004G002082P00AtanH2 := by
  have hBridge1 : q11EdgeS004G002082P00AtanDown = N3.frac (19071592821) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19071592821 : Int) * (19071592821 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (363725652730018738041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G002082P00AtanDown * q11EdgeS004G002082P00AtanDown) = N3.frac (363725652730018738041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P00AtanDown ^ 2) = (q11EdgeS004G002082P00AtanDown * q11EdgeS004G002082P00AtanDown) := pow_two q11EdgeS004G002082P00AtanDown
  have hBridge8 : (q11EdgeS004G002082P00AtanDown ^ 2) = N3.frac (363725652730018738041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P00AtanDown ^ 2)) = N3.frac (-363725652730018738041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (363725652730018738041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P00AtanH2 = N3.frac (2123912257931841436141374203980707113174454053006231640573946420949306213) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c342980a722896fe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082P00AtanH3 = N3.frac (1003842795221982383432826332819055531225005003351) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b3d3b6116c7717ae
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-363725652730018738041 : Int) * (1003842795221982383432826332819055531225005003351 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-365123375930442077706120320123345236097502084449483683222207996175391 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082P00AtanDown ^ 2)) * q11EdgeS004G002082P00AtanH3) = N3.frac (-365123375930442077706120320123345236097502084449483683222207996175391) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-365123375930442077706120320123345236097502084449483683222207996175391 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2123912257931841436141374203980707113174454053006231640573946420949306213 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G002082P00AtanDown ^ 2)) * q11EdgeS004G002082P00AtanH3)) = N3.frac (2123912257931841436141374203980707113174454053006231640573946420949306213) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2123912257931841436141374203980707113174454053006231640573946420949306213 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2123912257931841436141374203980707113174454053006231640573946420949306213 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G002082P00AtanDown ^ 2)) * q11EdgeS004G002082P00AtanH3)) = q11EdgeS004G002082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082P00AtanDown ^ 2) 2 3 q11EdgeS004G002082P00AtanH3 q11EdgeS004G002082P00AtanH2 q11EdgeS004G002082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7ec8916343412399 : q11EdgeS004G002082P00AtanH1 = N3.frac (3210006689123358537769389058371086676526669709628502285972811437231684423513484541294424103810761) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G002082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P00AtanH1_exact : hsum (-q11EdgeS004G002082P00AtanDown ^ 2) 1 5 = q11EdgeS004G002082P00AtanH1 := by
  have hBridge1 : q11EdgeS004G002082P00AtanDown = N3.frac (19071592821) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19071592821 : Int) * (19071592821 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (363725652730018738041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G002082P00AtanDown * q11EdgeS004G002082P00AtanDown) = N3.frac (363725652730018738041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P00AtanDown ^ 2) = (q11EdgeS004G002082P00AtanDown * q11EdgeS004G002082P00AtanDown) := pow_two q11EdgeS004G002082P00AtanDown
  have hBridge8 : (q11EdgeS004G002082P00AtanDown ^ 2) = N3.frac (363725652730018738041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P00AtanDown ^ 2)) = N3.frac (-363725652730018738041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (363725652730018738041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P00AtanH1 = N3.frac (3210006689123358537769389058371086676526669709628502285972811437231684423513484541294424103810761) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7ec8916343412399
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082P00AtanH2 = N3.frac (2123912257931841436141374203980707113174454053006231640573946420949306213) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c342980a722896fe
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-363725652730018738041 : Int) * (2123912257931841436141374203980707113174454053006231640573946420949306213 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-772521372357546944166351474322102775017962815644181276785535260733570320435636962848740748733 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082P00AtanDown ^ 2)) * q11EdgeS004G002082P00AtanH2) = N3.frac (-772521372357546944166351474322102775017962815644181276785535260733570320435636962848740748733) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-772521372357546944166351474322102775017962815644181276785535260733570320435636962848740748733 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3210006689123358537769389058371086676526669709628502285972811437231684423513484541294424103810761 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G002082P00AtanDown ^ 2)) * q11EdgeS004G002082P00AtanH2)) = N3.frac (3210006689123358537769389058371086676526669709628502285972811437231684423513484541294424103810761) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3210006689123358537769389058371086676526669709628502285972811437231684423513484541294424103810761 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3210006689123358537769389058371086676526669709628502285972811437231684423513484541294424103810761 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G002082P00AtanDown ^ 2)) * q11EdgeS004G002082P00AtanH2)) = q11EdgeS004G002082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082P00AtanDown ^ 2) 1 4 q11EdgeS004G002082P00AtanH2 q11EdgeS004G002082P00AtanH1 q11EdgeS004G002082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e62f7b5a2c8e7dae : q11EdgeS004G002082P00AtanH0 = N3.frac (970476245419736927815596567913800083492218178951534237274828492667277615451876132118258085219262520734063661639727993173) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G002082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P00AtanH0_exact : hsum (-q11EdgeS004G002082P00AtanDown ^ 2) 0 6 = q11EdgeS004G002082P00AtanH0 := by
  have hBridge1 : q11EdgeS004G002082P00AtanDown = N3.frac (19071592821) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19071592821 : Int) * (19071592821 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (363725652730018738041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G002082P00AtanDown * q11EdgeS004G002082P00AtanDown) = N3.frac (363725652730018738041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P00AtanDown ^ 2) = (q11EdgeS004G002082P00AtanDown * q11EdgeS004G002082P00AtanDown) := pow_two q11EdgeS004G002082P00AtanDown
  have hBridge8 : (q11EdgeS004G002082P00AtanDown ^ 2) = N3.frac (363725652730018738041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P00AtanDown ^ 2)) = N3.frac (-363725652730018738041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (363725652730018738041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P00AtanH0 = N3.frac (970476245419736927815596567913800083492218178951534237274828492667277615451876132118258085219262520734063661639727993173) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e62f7b5a2c8e7dae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082P00AtanH1 = N3.frac (3210006689123358537769389058371086676526669709628502285972811437231684423513484541294424103810761) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7ec8916343412399
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-363725652730018738041 : Int) * (3210006689123358537769389058371086676526669709628502285972811437231684423513484541294424103810761 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-389187259423039974958980153738560664946596672734368623417456813336968997815137346989435301101800655411652041431953067 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082P00AtanDown ^ 2)) * q11EdgeS004G002082P00AtanH1) = N3.frac (-389187259423039974958980153738560664946596672734368623417456813336968997815137346989435301101800655411652041431953067) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-389187259423039974958980153738560664946596672734368623417456813336968997815137346989435301101800655411652041431953067 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970476245419736927815596567913800083492218178951534237274828492667277615451876132118258085219262520734063661639727993173 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G002082P00AtanDown ^ 2)) * q11EdgeS004G002082P00AtanH1)) = N3.frac (970476245419736927815596567913800083492218178951534237274828492667277615451876132118258085219262520734063661639727993173) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970476245419736927815596567913800083492218178951534237274828492667277615451876132118258085219262520734063661639727993173 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970476245419736927815596567913800083492218178951534237274828492667277615451876132118258085219262520734063661639727993173 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G002082P00AtanDown ^ 2)) * q11EdgeS004G002082P00AtanH1)) = q11EdgeS004G002082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082P00AtanDown ^ 2) 0 5 q11EdgeS004G002082P00AtanH1 q11EdgeS004G002082P00AtanH0 q11EdgeS004G002082P00AtanH1_exact hBridge33
theorem q11EdgeS004G002082P00AtanP0_exact : (q11EdgeS004G002082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G002082P00AtanP0 := by
  have hBridge1 : q11EdgeS004G002082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G002082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4f9ea2bce33b5ca0 : q11EdgeS004G002082P00AtanP1 = N3.frac (363725652730018738041) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G002082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P00AtanP1_exact : (q11EdgeS004G002082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G002082P00AtanP1 := by
  have hBridge1 : q11EdgeS004G002082P00AtanP1 = N3.frac (363725652730018738041) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4f9ea2bce33b5ca0
  have hBridge2 : q11EdgeS004G002082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G002082P00AtanDown = N3.frac (19071592821) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19071592821 : Int) * (19071592821 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (363725652730018738041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G002082P00AtanDown * q11EdgeS004G002082P00AtanDown) = N3.frac (363725652730018738041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P00AtanDown ^ 2) = (q11EdgeS004G002082P00AtanDown * q11EdgeS004G002082P00AtanDown) := pow_two q11EdgeS004G002082P00AtanDown
  have hBridge10 : (q11EdgeS004G002082P00AtanDown ^ 2) = N3.frac (363725652730018738041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (363725652730018738041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (363725652730018738041 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P00AtanP0 * (q11EdgeS004G002082P00AtanDown ^ 2)) = N3.frac (363725652730018738041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (363725652730018738041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (363725652730018738041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082P00AtanP0 * (q11EdgeS004G002082P00AtanDown ^ 2)) = q11EdgeS004G002082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P00AtanDown ^ 2) 0 q11EdgeS004G002082P00AtanP0 q11EdgeS004G002082P00AtanP1 q11EdgeS004G002082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_083224f5a9de6fe4 : q11EdgeS004G002082P00AtanP2 = N3.frac (132296350453878187465287213354974180517681) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G002082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P00AtanP2_exact : (q11EdgeS004G002082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G002082P00AtanP2 := by
  have hBridge1 : q11EdgeS004G002082P00AtanP2 = N3.frac (132296350453878187465287213354974180517681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_083224f5a9de6fe4
  have hBridge2 : q11EdgeS004G002082P00AtanP1 = N3.frac (363725652730018738041) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4f9ea2bce33b5ca0
  have hBridge3 : q11EdgeS004G002082P00AtanDown = N3.frac (19071592821) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19071592821 : Int) * (19071592821 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (363725652730018738041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G002082P00AtanDown * q11EdgeS004G002082P00AtanDown) = N3.frac (363725652730018738041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P00AtanDown ^ 2) = (q11EdgeS004G002082P00AtanDown * q11EdgeS004G002082P00AtanDown) := pow_two q11EdgeS004G002082P00AtanDown
  have hBridge10 : (q11EdgeS004G002082P00AtanDown ^ 2) = N3.frac (363725652730018738041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (363725652730018738041 : Int) * (363725652730018738041 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (132296350453878187465287213354974180517681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P00AtanP1 * (q11EdgeS004G002082P00AtanDown ^ 2)) = N3.frac (132296350453878187465287213354974180517681) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (132296350453878187465287213354974180517681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (132296350453878187465287213354974180517681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082P00AtanP1 * (q11EdgeS004G002082P00AtanDown ^ 2)) = q11EdgeS004G002082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P00AtanDown ^ 2) 1 q11EdgeS004G002082P00AtanP1 q11EdgeS004G002082P00AtanP2 q11EdgeS004G002082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_11aac566c168681a : q11EdgeS004G002082P00AtanP3 = N3.frac (48119576422636154470159851032546487238970992284667611707802921) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G002082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P00AtanP3_exact : (q11EdgeS004G002082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G002082P00AtanP3 := by
  have hBridge1 : q11EdgeS004G002082P00AtanP3 = N3.frac (48119576422636154470159851032546487238970992284667611707802921) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_11aac566c168681a
  have hBridge2 : q11EdgeS004G002082P00AtanP2 = N3.frac (132296350453878187465287213354974180517681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_083224f5a9de6fe4
  have hBridge3 : q11EdgeS004G002082P00AtanDown = N3.frac (19071592821) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19071592821 : Int) * (19071592821 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (363725652730018738041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G002082P00AtanDown * q11EdgeS004G002082P00AtanDown) = N3.frac (363725652730018738041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P00AtanDown ^ 2) = (q11EdgeS004G002082P00AtanDown * q11EdgeS004G002082P00AtanDown) := pow_two q11EdgeS004G002082P00AtanDown
  have hBridge10 : (q11EdgeS004G002082P00AtanDown ^ 2) = N3.frac (363725652730018738041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (132296350453878187465287213354974180517681 : Int) * (363725652730018738041 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (48119576422636154470159851032546487238970992284667611707802921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P00AtanP2 * (q11EdgeS004G002082P00AtanDown ^ 2)) = N3.frac (48119576422636154470159851032546487238970992284667611707802921) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48119576422636154470159851032546487238970992284667611707802921 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (48119576422636154470159851032546487238970992284667611707802921 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082P00AtanP2 * (q11EdgeS004G002082P00AtanDown ^ 2)) = q11EdgeS004G002082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P00AtanDown ^ 2) 2 q11EdgeS004G002082P00AtanP2 q11EdgeS004G002082P00AtanP3 q11EdgeS004G002082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2022daeb40c5d21c : q11EdgeS004G002082P00AtanP4 = N3.frac (17502324343415355298551909113843079733628541410688810854762048260305177221153617761) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G002082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P00AtanP4_exact : (q11EdgeS004G002082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G002082P00AtanP4 := by
  have hBridge1 : q11EdgeS004G002082P00AtanP4 = N3.frac (17502324343415355298551909113843079733628541410688810854762048260305177221153617761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2022daeb40c5d21c
  have hBridge2 : q11EdgeS004G002082P00AtanP3 = N3.frac (48119576422636154470159851032546487238970992284667611707802921) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_11aac566c168681a
  have hBridge3 : q11EdgeS004G002082P00AtanDown = N3.frac (19071592821) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19071592821 : Int) * (19071592821 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (363725652730018738041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G002082P00AtanDown * q11EdgeS004G002082P00AtanDown) = N3.frac (363725652730018738041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P00AtanDown ^ 2) = (q11EdgeS004G002082P00AtanDown * q11EdgeS004G002082P00AtanDown) := pow_two q11EdgeS004G002082P00AtanDown
  have hBridge10 : (q11EdgeS004G002082P00AtanDown ^ 2) = N3.frac (363725652730018738041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48119576422636154470159851032546487238970992284667611707802921 : Int) * (363725652730018738041 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (17502324343415355298551909113843079733628541410688810854762048260305177221153617761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P00AtanP3 * (q11EdgeS004G002082P00AtanDown ^ 2)) = N3.frac (17502324343415355298551909113843079733628541410688810854762048260305177221153617761) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17502324343415355298551909113843079733628541410688810854762048260305177221153617761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (17502324343415355298551909113843079733628541410688810854762048260305177221153617761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082P00AtanP3 * (q11EdgeS004G002082P00AtanDown ^ 2)) = q11EdgeS004G002082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P00AtanDown ^ 2) 3 q11EdgeS004G002082P00AtanP3 q11EdgeS004G002082P00AtanP4 q11EdgeS004G002082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_939eb90f70f67f04 : q11EdgeS004G002082P00AtanP5 = N3.frac (6366044346101246742741799381227823887821079221256237727743558917087299310067972760803928380086903946201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G002082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P00AtanP5_exact : (q11EdgeS004G002082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G002082P00AtanP5 := by
  have hBridge1 : q11EdgeS004G002082P00AtanP5 = N3.frac (6366044346101246742741799381227823887821079221256237727743558917087299310067972760803928380086903946201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_939eb90f70f67f04
  have hBridge2 : q11EdgeS004G002082P00AtanP4 = N3.frac (17502324343415355298551909113843079733628541410688810854762048260305177221153617761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2022daeb40c5d21c
  have hBridge3 : q11EdgeS004G002082P00AtanDown = N3.frac (19071592821) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19071592821 : Int) * (19071592821 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (363725652730018738041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G002082P00AtanDown * q11EdgeS004G002082P00AtanDown) = N3.frac (363725652730018738041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P00AtanDown ^ 2) = (q11EdgeS004G002082P00AtanDown * q11EdgeS004G002082P00AtanDown) := pow_two q11EdgeS004G002082P00AtanDown
  have hBridge10 : (q11EdgeS004G002082P00AtanDown ^ 2) = N3.frac (363725652730018738041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17502324343415355298551909113843079733628541410688810854762048260305177221153617761 : Int) * (363725652730018738041 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (6366044346101246742741799381227823887821079221256237727743558917087299310067972760803928380086903946201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P00AtanP4 * (q11EdgeS004G002082P00AtanDown ^ 2)) = N3.frac (6366044346101246742741799381227823887821079221256237727743558917087299310067972760803928380086903946201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6366044346101246742741799381227823887821079221256237727743558917087299310067972760803928380086903946201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (6366044346101246742741799381227823887821079221256237727743558917087299310067972760803928380086903946201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082P00AtanP4 * (q11EdgeS004G002082P00AtanDown ^ 2)) = q11EdgeS004G002082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P00AtanDown ^ 2) 4 q11EdgeS004G002082P00AtanP4 q11EdgeS004G002082P00AtanP5 q11EdgeS004G002082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fd3461a401ab5481 : q11EdgeS004G002082P00AtanP6 = N3.frac (2315493635093921289370512433143416964724427558798815928890690144624838097591826350506320334981659499159718660768436976132241) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G002082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P00AtanP6_exact : (q11EdgeS004G002082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G002082P00AtanP6 := by
  have hBridge1 : q11EdgeS004G002082P00AtanP6 = N3.frac (2315493635093921289370512433143416964724427558798815928890690144624838097591826350506320334981659499159718660768436976132241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_fd3461a401ab5481
  have hBridge2 : q11EdgeS004G002082P00AtanP5 = N3.frac (6366044346101246742741799381227823887821079221256237727743558917087299310067972760803928380086903946201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_939eb90f70f67f04
  have hBridge3 : q11EdgeS004G002082P00AtanDown = N3.frac (19071592821) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19071592821 : Int) * (19071592821 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (363725652730018738041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G002082P00AtanDown * q11EdgeS004G002082P00AtanDown) = N3.frac (363725652730018738041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P00AtanDown ^ 2) = (q11EdgeS004G002082P00AtanDown * q11EdgeS004G002082P00AtanDown) := pow_two q11EdgeS004G002082P00AtanDown
  have hBridge10 : (q11EdgeS004G002082P00AtanDown ^ 2) = N3.frac (363725652730018738041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6366044346101246742741799381227823887821079221256237727743558917087299310067972760803928380086903946201 : Int) * (363725652730018738041 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (2315493635093921289370512433143416964724427558798815928890690144624838097591826350506320334981659499159718660768436976132241 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P00AtanP5 * (q11EdgeS004G002082P00AtanDown ^ 2)) = N3.frac (2315493635093921289370512433143416964724427558798815928890690144624838097591826350506320334981659499159718660768436976132241) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2315493635093921289370512433143416964724427558798815928890690144624838097591826350506320334981659499159718660768436976132241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (2315493635093921289370512433143416964724427558798815928890690144624838097591826350506320334981659499159718660768436976132241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082P00AtanP5 * (q11EdgeS004G002082P00AtanDown ^ 2)) = q11EdgeS004G002082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P00AtanDown ^ 2) 5 q11EdgeS004G002082P00AtanP5 q11EdgeS004G002082P00AtanP6 q11EdgeS004G002082P00AtanP5_exact hBridge19
def q11EdgeS004G002082P00AtanSeries : QI := ⟨((72720170687284583113831863343715352547277309819955291555092959081146137973050033549518393831431983085486701544855417905728651444939307027872246958383512891 : Rat) / (5005 * 2 ^ 507)), ((72720170689191852617358073423463019220415441324450346928104644512912372955061610845096947449654388630975898828657476818220349761010987931505494645538210501 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS004G002082P00AtanShifted : QI := ⟨((55928834995625402834701275480783022448735810209183582196215463918366429354774124328017459509278184199556309549328585295385403563287910049278154965132057907224487593118283 : Rat) / (477313995361328125 * 2 ^ 507)), ((55928834995807294229099043501206228332558120771245494886832436322133089380893426015228760161675319644118271065489301675596850936364410090421184900360578266875230007195061 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS004G002082P00AtanPositive : QI := ⟨((258217391383051442342799945049485482509041174122579463851879889072189517419571819924015569641111780934856837794073592942597447233391070804314923118012562794098686547331659 : Rat) / (477313995361328125 * 2 ^ 507)), ((258217391383233333738197671565545907024419637909288723573554252433014621004734326768534069368887663702855735761167607071010810369044379814903822948810672777298739830584757 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS004G002082P00AtanValue : QI := ⟨((1419624042189 : Rat) / 1099511627776), ((1419624042191 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_98204756d536c08c : q11EdgeS004G002082P00AtanSeries.lo = N3.frac (72720170687284583113831863343715352547277309819955291555092959081146137973050033549518393831431983085486701544855417905728651444939307027872246958383512891) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G002082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fa41b097d2b73c7d : q11EdgeS004G002082P00AtanSeries.hi = N3.frac (72720170689191852617358073423463019220415441324450346928104644512912372955061610845096947449654388630975898828657476818220349761010987931505494645538210501) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G002082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P00AtanSeries_exact : atser q11EdgeS004G002082P00AtanRatio = q11EdgeS004G002082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G002082P00AtanRatio q11EdgeS004G002082P00AtanDown q11EdgeS004G002082P00AtanUp q11EdgeS004G002082P00AtanH0 q11EdgeS004G002082P00AtanP6 q11EdgeS004G002082P00AtanSeries
    q11EdgeS004G002082P00AtanDown_exact q11EdgeS004G002082P00AtanUp_exact q11EdgeS004G002082P00AtanH0_exact q11EdgeS004G002082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082P00AtanDown = N3.frac (19071592821) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G002082P00AtanUp = N3.frac (38143185643) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G002082P00AtanH0 = N3.frac (970476245419736927815596567913800083492218178951534237274828492667277615451876132118258085219262520734063661639727993173) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e62f7b5a2c8e7dae
  have hBridge7 : q11EdgeS004G002082P00AtanP6 = N3.frac (2315493635093921289370512433143416964724427558798815928890690144624838097591826350506320334981659499159718660768436976132241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_fd3461a401ab5481
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (19071592821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19071592821 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G002082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (19071592821 : Int) * (970476245419736927815596567913800083492218178951534237274828492667277615451876132118258085219262520734063661639727993173 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (18508527795098088924236526716457068619159388831057773666546329684759502912465999512287818421092893301346132179485209482990923811033 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G002082P00AtanDown * q11EdgeS004G002082P00AtanH0) = N3.frac (18508527795098088924236526716457068619159388831057773666546329684759502912465999512287818421092893301346132179485209482990923811033) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (19071592821 : Int) * (2315493635093921289370512433143416964724427558798815928890690144624838097591826350506320334981659499159718660768436976132241 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (44160151788128422923097728529029233447848002873722053252732132655962514000319572814594968615762532470840945943091056977394595802241861 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G002082P00AtanDown * q11EdgeS004G002082P00AtanP6) = N3.frac (44160151788128422923097728529029233447848002873722053252732132655962514000319572814594968615762532470840945943091056977394595802241861) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (44160151788128422923097728529029233447848002873722053252732132655962514000319572814594968615762532470840945943091056977394595802241861 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (44160151788128422923097728529029233447848002873722053252732132655962514000319572814594968615762532470840945943091056977394595802241861 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G002082P00AtanDown * q11EdgeS004G002082P00AtanP6) / (13 : Rat)) = N3.frac (44160151788128422923097728529029233447848002873722053252732132655962514000319572814594968615762532470840945943091056977394595802241861) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((18508527795098088924236526716457068619159388831057773666546329684759502912465999512287818421092893301346132179485209482990923811033 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (44160151788128422923097728529029233447848002873722053252732132655962514000319572814594968615762532470840945943091056977394595802241861 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (72720170687284583113831863343715352547277309819955291555092959081146137973050033549518393831431983085486701544855417905728651444939307027872246958383512891 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G002082P00AtanDown * q11EdgeS004G002082P00AtanH0) - ((q11EdgeS004G002082P00AtanDown * q11EdgeS004G002082P00AtanP6) / (13 : Rat))) = N3.frac (72720170687284583113831863343715352547277309819955291555092959081146137973050033549518393831431983085486701544855417905728651444939307027872246958383512891) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((18508527795098088924236526716457068619159388831057773666546329684759502912465999512287818421092893301346132179485209482990923811033 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (44160151788128422923097728529029233447848002873722053252732132655962514000319572814594968615762532470840945943091056977394595802241861 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (72720170687284583147835180220574238198062560787307801309935921293912118977653775694609529611678054152724827378992567908276179821119420900466085726109745861 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G002082P00AtanDown * q11EdgeS004G002082P00AtanH0) + ((q11EdgeS004G002082P00AtanDown * q11EdgeS004G002082P00AtanP6) / (13 : Rat))) = N3.frac (72720170687284583147835180220574238198062560787307801309935921293912118977653775694609529611678054152724827378992567908276179821119420900466085726109745861) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((38143185643 : Int) * 549755813888 - (19071592821 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G002082P00AtanUp - q11EdgeS004G002082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((72720170687284583147835180220574238198062560787307801309935921293912118977653775694609529611678054152724827378992567908276179821119420900466085726109745861 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (72720170689191852617358073423463019220415441324450346928104644512912372955061610845096947449654388630975898828657476818220349761010987931505494645538210501 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G002082P00AtanDown * q11EdgeS004G002082P00AtanH0) + ((q11EdgeS004G002082P00AtanDown * q11EdgeS004G002082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G002082P00AtanUp - q11EdgeS004G002082P00AtanDown)) = N3.frac (72720170689191852617358073423463019220415441324450346928104644512912372955061610845096947449654388630975898828657476818220349761010987931505494645538210501) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G002082P00AtanSeries.lo = N3.frac (72720170687284583113831863343715352547277309819955291555092959081146137973050033549518393831431983085486701544855417905728651444939307027872246958383512891) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_98204756d536c08c
  have hBridge52 : q11EdgeS004G002082P00AtanSeries.hi = N3.frac (72720170689191852617358073423463019220415441324450346928104644512912372955061610845096947449654388630975898828657476818220349761010987931505494645538210501) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fa41b097d2b73c7d
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (72720170687284583113831863343715352547277309819955291555092959081146137973050033549518393831431983085486701544855417905728651444939307027872246958383512891 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (72720170687284583113831863343715352547277309819955291555092959081146137973050033549518393831431983085486701544855417905728651444939307027872246958383512891 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G002082P00AtanDown * q11EdgeS004G002082P00AtanH0) - ((q11EdgeS004G002082P00AtanDown * q11EdgeS004G002082P00AtanP6) / (13 : Rat))) = q11EdgeS004G002082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (72720170689191852617358073423463019220415441324450346928104644512912372955061610845096947449654388630975898828657476818220349761010987931505494645538210501 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (72720170689191852617358073423463019220415441324450346928104644512912372955061610845096947449654388630975898828657476818220349761010987931505494645538210501 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G002082P00AtanDown * q11EdgeS004G002082P00AtanH0) + ((q11EdgeS004G002082P00AtanDown * q11EdgeS004G002082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G002082P00AtanUp - q11EdgeS004G002082P00AtanDown)) = q11EdgeS004G002082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8d73fac2614cb307 : q11EdgeS004G002082P00AtanShifted.lo = N3.frac (55928834995625402834701275480783022448735810209183582196215463918366429354774124328017459509278184199556309549328585295385403563287910049278154965132057907224487593118283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G002082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b49d30ea01af1f0f : q11EdgeS004G002082P00AtanShifted.hi = N3.frac (55928834995807294229099043501206228332558120771245494886832436322133089380893426015228760161675319644118271065489301675596850936364410090421184900360578266875230007195061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G002082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P00AtanShifted_exact : atanS q11EdgeS004G002082P00AtanReduced = q11EdgeS004G002082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G002082P00AtanReduced q11EdgeS004G002082P00AtanRatio q11EdgeS004G002082P00AtanIndex q11EdgeS004G002082P00AtanSeries q11EdgeS004G002082P00AtanShifted
    q11EdgeS004G002082P00AtanIndex_exact q11EdgeS004G002082P00AtanRatio_exact q11EdgeS004G002082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G002082P00AtanSeries.lo = N3.frac (72720170687284583113831863343715352547277309819955291555092959081146137973050033549518393831431983085486701544855417905728651444939307027872246958383512891) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_98204756d536c08c
  have hBridge9 : q11EdgeS004G002082P00AtanSeries.hi = N3.frac (72720170689191852617358073423463019220415441324450346928104644512912372955061610845096947449654388630975898828657476818220349761010987931505494645538210501) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fa41b097d2b73c7d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (72720170687284583113831863343715352547277309819955291555092959081146137973050033549518393831431983085486701544855417905728651444939307027872246958383512891 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (55928834995625402834701275480783022448735810209183582196215463918366429354774124328017459509278184199556309549328585295385403563287910049278154965132057907224487593118283 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G002082P00AtanSeries.lo) = N3.frac (55928834995625402834701275480783022448735810209183582196215463918366429354774124328017459509278184199556309549328585295385403563287910049278154965132057907224487593118283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (72720170689191852617358073423463019220415441324450346928104644512912372955061610845096947449654388630975898828657476818220349761010987931505494645538210501 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (55928834995807294229099043501206228332558120771245494886832436322133089380893426015228760161675319644118271065489301675596850936364410090421184900360578266875230007195061 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G002082P00AtanSeries.hi) = N3.frac (55928834995807294229099043501206228332558120771245494886832436322133089380893426015228760161675319644118271065489301675596850936364410090421184900360578266875230007195061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G002082P00AtanShifted.lo = N3.frac (55928834995625402834701275480783022448735810209183582196215463918366429354774124328017459509278184199556309549328585295385403563287910049278154965132057907224487593118283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8d73fac2614cb307
  have hBridge21 : q11EdgeS004G002082P00AtanShifted.hi = N3.frac (55928834995807294229099043501206228332558120771245494886832436322133089380893426015228760161675319644118271065489301675596850936364410090421184900360578266875230007195061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b49d30ea01af1f0f
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (55928834995625402834701275480783022448735810209183582196215463918366429354774124328017459509278184199556309549328585295385403563287910049278154965132057907224487593118283 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (55928834995625402834701275480783022448735810209183582196215463918366429354774124328017459509278184199556309549328585295385403563287910049278154965132057907224487593118283 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G002082P00AtanSeries.lo) = q11EdgeS004G002082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (55928834995807294229099043501206228332558120771245494886832436322133089380893426015228760161675319644118271065489301675596850936364410090421184900360578266875230007195061 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (55928834995807294229099043501206228332558120771245494886832436322133089380893426015228760161675319644118271065489301675596850936364410090421184900360578266875230007195061 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G002082P00AtanSeries.hi) = q11EdgeS004G002082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G002082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_dc7f043ef7b0ba56 : q11EdgeS004G002082P00AtanPositive.lo = N3.frac (258217391383051442342799945049485482509041174122579463851879889072189517419571819924015569641111780934856837794073592942597447233391070804314923118012562794098686547331659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G002082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6a1f79b87c9f7aac : q11EdgeS004G002082P00AtanPositive.hi = N3.frac (258217391383233333738197671565545907024419637909288723573554252433014621004734326768534069368887663702855735761167607071010810369044379814903822948810672777298739830584757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G002082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P00AtanPositive_exact : atanP q11EdgeS004G002082P00AtanMagnitude = q11EdgeS004G002082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G002082P00AtanMagnitude q11EdgeS004G002082P00AtanReduced q11EdgeS004G002082P00AtanShifted q11EdgeS004G002082P00AtanPositive
    q11EdgeS004G002082P00AtanReduced_exact q11EdgeS004G002082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082P00AtanMagnitude = N3.frac (425580291962423135511) (122218864070000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (122218864070000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122218864069999999999 rfl
  have hInt7 : (1 : Int) * 122218864070000000000 < (425580291962423135511 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303361427892423135510 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G002082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G002082P00AtanShifted.lo = N3.frac (55928834995625402834701275480783022448735810209183582196215463918366429354774124328017459509278184199556309549328585295385403563287910049278154965132057907224487593118283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8d73fac2614cb307
  have hBridge24 : q11EdgeS004G002082P00AtanShifted.hi = N3.frac (55928834995807294229099043501206228332558120771245494886832436322133089380893426015228760161675319644118271065489301675596850936364410090421184900360578266875230007195061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b49d30ea01af1f0f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (55928834995807294229099043501206228332558120771245494886832436322133089380893426015228760161675319644118271065489301675596850936364410090421184900360578266875230007195061 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (258217391383051442342799945049485482509041174122579463851879889072189517419571819924015569641111780934856837794073592942597447233391070804314923118012562794098686547331659 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G002082P00AtanShifted.hi) = N3.frac (258217391383051442342799945049485482509041174122579463851879889072189517419571819924015569641111780934856837794073592942597447233391070804314923118012562794098686547331659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (55928834995625402834701275480783022448735810209183582196215463918366429354774124328017459509278184199556309549328585295385403563287910049278154965132057907224487593118283 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (258217391383233333738197671565545907024419637909288723573554252433014621004734326768534069368887663702855735761167607071010810369044379814903822948810672777298739830584757 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G002082P00AtanShifted.lo) = N3.frac (258217391383233333738197671565545907024419637909288723573554252433014621004734326768534069368887663702855735761167607071010810369044379814903822948810672777298739830584757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G002082P00AtanPositive.lo = N3.frac (258217391383051442342799945049485482509041174122579463851879889072189517419571819924015569641111780934856837794073592942597447233391070804314923118012562794098686547331659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dc7f043ef7b0ba56
  have hBridge46 : q11EdgeS004G002082P00AtanPositive.hi = N3.frac (258217391383233333738197671565545907024419637909288723573554252433014621004734326768534069368887663702855735761167607071010810369044379814903822948810672777298739830584757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6a1f79b87c9f7aac
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (258217391383051442342799945049485482509041174122579463851879889072189517419571819924015569641111780934856837794073592942597447233391070804314923118012562794098686547331659 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (258217391383051442342799945049485482509041174122579463851879889072189517419571819924015569641111780934856837794073592942597447233391070804314923118012562794098686547331659 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G002082P00AtanShifted.hi) = q11EdgeS004G002082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (258217391383233333738197671565545907024419637909288723573554252433014621004734326768534069368887663702855735761167607071010810369044379814903822948810672777298739830584757 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (258217391383233333738197671565545907024419637909288723573554252433014621004734326768534069368887663702855735761167607071010810369044379814903822948810672777298739830584757 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G002082P00AtanShifted.lo) = q11EdgeS004G002082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G002082P00AtanValue_exact : atanI q11EdgeS004G002082P00AtanArgument = q11EdgeS004G002082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G002082P00AtanArgument q11EdgeS004G002082P00AtanMagnitude q11EdgeS004G002082P00AtanPositive q11EdgeS004G002082P00AtanValue
    q11EdgeS004G002082P00AtanMagnitude_exact q11EdgeS004G002082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082P00AtanArgument = N3.frac (425580291962423135511) (122218864070000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (122218864070000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122218864069999999999 rfl
  have hInt7 : (0 : Int) * 122218864070000000000 ≤ (425580291962423135511 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 425580291962423135511 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G002082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G002082P00AtanPositive.lo = N3.frac (258217391383051442342799945049485482509041174122579463851879889072189517419571819924015569641111780934856837794073592942597447233391070804314923118012562794098686547331659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dc7f043ef7b0ba56
  have hBridge10 : q11EdgeS004G002082P00AtanPositive.hi = N3.frac (258217391383233333738197671565545907024419637909288723573554252433014621004734326768534069368887663702855735761167607071010810369044379814903822948810672777298739830584757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6a1f79b87c9f7aac
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1419624042189 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (258217391383051442342799945049485482509041174122579463851879889072189517419571819924015569641111780934856837794073592942597447233391070804314923118012562794098686547331659 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 103400299698716153020380491848343335843001575324529649229898306577202597431447470337940202395732455893060503528701621110459255039266428926213591803965572440225656428560384 rfl
  have hInt13 : (258217391383051442342799945049485482509041174122579463851879889072189517419571819924015569641111780934856837794073592942597447233391070804314923118012562794098686547331659 : Int) * 1099511627776 < ((1419624042189 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 96591399428727573290850153081126070368476616087159062578742724884237217644301994349447087790927093747322648986660172778714724074651495783648582031298427559774343571439615 rfl
  have hBridge14 : (rdn q11EdgeS004G002082P00AtanPositive.lo) = N3.frac (1419624042189) 1099511627776 := root129_rdn_cert (1419624042189 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1419624042191 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (258217391383233333738197671565545907024419637909288723573554252433014621004734326768534069368887663702855735761167607071010810369044379814903822948810672777298739830584757 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 103400304803474743312424612596224592450490414942972904490560948481604124456974984282826654566889772226354109771058620694046567358677777534192302821268171359772639003410431 rfl
  have hInt17 : (258217391383233333738197671565545907024419637909288723573554252433014621004734326768534069368887663702855735761167607071010810369044379814903822948810672777298739830584757 : Int) * 1099511627776 ≤ (1419624042191 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 96591394323968982998806032333244813760987776468715807318080082979835690618774480404560635619769777414029042744303173195127411755240147175669871013995828640227360996589568 rfl
  have hBridge18 : (rup q11EdgeS004G002082P00AtanPositive.hi) = N3.frac (1419624042191) 1099511627776 := root129_rup_cert (1419624042191 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G002082P00AtanValue.lo = N3.frac (1419624042189) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G002082P00AtanValue.hi = N3.frac (1419624042191) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1419624042189 : Int) * 1099511627776 = (1419624042189 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G002082P00AtanPositive.lo) = q11EdgeS004G002082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1419624042191 : Int) * 1099511627776 = (1419624042191 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G002082P00AtanPositive.hi) = q11EdgeS004G002082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G002082P00 : EV := ⟨⟨((211341741833 : Rat) / 1099511627776), ((105670870919 : Rat) / 549755813888)⟩, ⟨((1596427076563 : Rat) / 2199023255552), ((1596427076565 : Rat) / 2199023255552)⟩, ⟨((1419624042189 : Rat) / 1099511627776), ((1419624042191 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G002082P00AtU_exact : edge q11EdgeS004G002082P00U q11EdgeS004G002082Y = q11EdgeS004G002082P00 := by
  refine q11Edge082_exact q11EdgeS004G002082P00U q11EdgeS004G002082Y q11EdgeS004G002082P00LogArgument q11EdgeS004G002082P00AtanArgument q11EdgeS004G002082P00LogValue q11EdgeS004G002082P00AtanValue q11EdgeS004G002082P00
    q11EdgeS004G002082P00LogArgument_exact q11EdgeS004G002082P00AtanArgument_exact q11EdgeS004G002082P00LogValue_exact q11EdgeS004G002082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082P00U = N3.frac (425580291962423135511) (214242149019432445000) := rfl
  have hBridge5 : q11EdgeS004G002082Y = N3.frac (24443772814000000) (42848429803886489) := rfl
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
  have hInt17 : 0 < (214242149019432445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214242149019432444999 rfl
  have hInt18 : (0 : Int) * 214242149019432445000 ≤ (425580291962423135511 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 425580291962423135511 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G002082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (42848429803886489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42848429803886488 rfl
  have hInt22 : (0 : Int) * 42848429803886489 ≤ (24443772814000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24443772814000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G002082P00LogValue.lo = N3.frac (1596427076563) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G002082P00LogValue.hi = N3.frac (1596427076565) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1596427076563 : Int) * (2199023255552 : Int) = (1596427076563 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P00LogValue.lo) = N3.frac (1596427076563) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1596427076565 : Int) * (2199023255552 : Int) = (1596427076565 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P00LogValue.hi) = N3.frac (1596427076565) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G002082P00AtanValue.lo = N3.frac (1419624042189) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G002082P00AtanValue.hi = N3.frac (1419624042191) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1596427076563 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-602596178989 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P00LogValue.lo) - (1 : Rat)) = N3.frac (-602596178989) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (471123468013169059715235184640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (425580291962423135511 : Int) * (-602596178989 : Int) * (471123468013169059715235184640000 : Int) = (-256453057789579209828541157978379 : Int) * 214242149019432445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G002082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P00LogValue.lo) - (1 : Rat))) = N3.frac (-256453057789579209828541157978379) (471123468013169059715235184640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (368065209385288327902527488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (24443772814000000 : Int) * (1419624042189 : Int) * (368065209385288327902527488 : Int) = (271101309129377087889421875 : Int) * 42848429803886489 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G002082Y * q11EdgeS004G002082P00AtanValue.lo) = N3.frac (271101309129377087889421875) (368065209385288327902527488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (471123468013169059715235184640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (368065209385288327902527488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (471123468013169059715235184640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-256453057789579209828541157978379 : Int) * 368065209385288327902527488 + (271101309129377087889421875 : Int) * 471123468013169059715235184640000) * (471123468013169059715235184640000 : Int) = (90556617896023462669918842021621 : Int) * 471123468013169059715235184640000 * 368065209385288327902527488 := rfl
  have hBridge57 : ((q11EdgeS004G002082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082P00AtanValue.lo)) = N3.frac (90556617896023462669918842021621) (471123468013169059715235184640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1596427076565 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-602596178987 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P00LogValue.hi) - (1 : Rat)) = N3.frac (-602596178987) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (471123468013169059715235184640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (425580291962423135511 : Int) * (-602596178987 : Int) * (471123468013169059715235184640000 : Int) = (-256453057788728049244616311707357 : Int) * 214242149019432445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G002082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P00LogValue.hi) - (1 : Rat))) = N3.frac (-256453057788728049244616311707357) (471123468013169059715235184640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (368065209385288327902527488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (24443772814000000 : Int) * (1419624042191 : Int) * (368065209385288327902527488 : Int) = (271101309129759021839640625 : Int) * 42848429803886489 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G002082Y * q11EdgeS004G002082P00AtanValue.hi) = N3.frac (271101309129759021839640625) (368065209385288327902527488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (471123468013169059715235184640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (368065209385288327902527488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (471123468013169059715235184640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-256453057788728049244616311707357 : Int) * 368065209385288327902527488 + (271101309129759021839640625 : Int) * 471123468013169059715235184640000) * (471123468013169059715235184640000 : Int) = (90556617897363498710123688292643 : Int) * 471123468013169059715235184640000 * 368065209385288327902527488 := rfl
  have hBridge77 : ((q11EdgeS004G002082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082P00AtanValue.hi)) = N3.frac (90556617897363498710123688292643) (471123468013169059715235184640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (471123468013169059715235184640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (211341741833 : Int) * 471123468013169059715235184640000 ≤ (90556617896023462669918842021621 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 439200895169842091940529251024896 rfl
  have hInt80 : (90556617896023462669918842021621 : Int) * 1099511627776 < ((211341741833 : Int)+1) * 471123468013169059715235184640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31922572843326967774705933615103 rfl
  have hBridge81 : (rdn ((q11EdgeS004G002082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082P00AtanValue.lo))) = N3.frac (211341741833) 1099511627776 := root129_rdn_cert (211341741833 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (471123468013169059715235184640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((211341741838 : Int)-1) * 471123468013169059715235184640000 < (90556617897363498710123688292643 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28092230961301757014831391571967 rfl
  have hInt84 : (90556617897363498710123688292643 : Int) * 1099511627776 ≤ (211341741838 : Int) * 471123468013169059715235184640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 443031237051867302700403793068032 rfl
  have hBridge85 : (rup ((q11EdgeS004G002082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082P00AtanValue.hi))) = N3.frac (211341741838) 1099511627776 := root129_rup_cert (211341741838 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G002082P00.g.lo = N3.frac (211341741833) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (211341741833 : Int) * 1099511627776 = (211341741833 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G002082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082P00AtanValue.lo))) = q11EdgeS004G002082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G002082P00.g.hi = N3.frac (105670870919) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (211341741838 : Int) * 549755813888 = (105670870919 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G002082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082P00AtanValue.hi))) = q11EdgeS004G002082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G002082P00.l.lo = N3.frac (1596427076563) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1596427076563 : Int) * 2199023255552 = (1596427076563 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P00LogValue.lo) = q11EdgeS004G002082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G002082P00.l.hi = N3.frac (1596427076565) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1596427076565 : Int) * 2199023255552 = (1596427076565 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P00LogValue.hi) = q11EdgeS004G002082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G002082P00.a.lo = N3.frac (1419624042189) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1419624042189 : Int) * 1099511627776 = (1419624042189 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G002082P00AtanValue.lo = q11EdgeS004G002082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G002082P00.a.hi = N3.frac (1419624042191) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1419624042191 : Int) * 1099511627776 = (1419624042191 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G002082P00AtanValue.hi = q11EdgeS004G002082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G002082P00_exact : edge (q11EdgeS004G002082X - pinnedEdge 0) q11EdgeS004G002082Y = q11EdgeS004G002082P00 := by
  rw [q11EdgeS004G002082P00U_exact]
  exact q11EdgeS004G002082P00AtU_exact

end Li2Lean.P0.Q11Data
end
