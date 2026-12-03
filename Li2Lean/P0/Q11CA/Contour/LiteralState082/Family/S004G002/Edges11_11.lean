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
def q11EdgeS004G002082F02U : Rat := ((1014746201765862359261 : Rat) / 214242149019432445000)
def q11EdgeS004G002082F02LogArgument : Rat := ((1044647304732805377649438988254825032466121 : Rat) / 45899698416464698554626229918678025000000)
def q11EdgeS004G002082F02AtanArgument : Rat := ((1014746201765862359261 : Rat) / 122218864070000000000)
theorem q11EdgeS004G002082F02U_exact : q11EdgeS004G002082X + frequencyEdge 2 = q11EdgeS004G002082F02U := by
  have hBridge1 : q11EdgeS004G002082X = N3.frac (479140829217281246761) (214242149019432445000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((479140829217281246761 : Int) * 2 + (5 : Int) * 214242149019432445000) * (214242149019432445000 : Int) = (1014746201765862359261 : Int) * 214242149019432445000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G002082X + frequencyEdge 2) = N3.frac (1014746201765862359261) (214242149019432445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G002082F02U = N3.frac (1014746201765862359261) (214242149019432445000) := rfl
  have hInt9 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1014746201765862359261 : Int) * 214242149019432445000 = (1014746201765862359261 : Int) * 214242149019432445000 := rfl
  have hBridge12 : (q11EdgeS004G002082X + frequencyEdge 2) = q11EdgeS004G002082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G002082F02LogArgument_exact : q11EdgeS004G002082F02U ^ 2 + q11EdgeS004G002082Y ^ 2 = q11EdgeS004G002082F02LogArgument := by
  have hBridge1 : q11EdgeS004G002082F02U = N3.frac (1014746201765862359261) (214242149019432445000) := rfl
  have hInt2 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1014746201765862359261 : Int) * (1014746201765862359261 : Int) * (45899698416464698554626229918678025000000 : Int) = (1029709853998244240684538988254825032466121 : Int) * 214242149019432445000 * 214242149019432445000 := rfl
  have hBridge6 : (q11EdgeS004G002082F02U * q11EdgeS004G002082F02U) = N3.frac (1029709853998244240684538988254825032466121) (45899698416464698554626229918678025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F02U ^ 2) = (q11EdgeS004G002082F02U * q11EdgeS004G002082F02U) := pow_two q11EdgeS004G002082F02U
  have hBridge8 : (q11EdgeS004G002082F02U ^ 2) = N3.frac (1029709853998244240684538988254825032466121) (45899698416464698554626229918678025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1029709853998244240684538988254825032466121 : Int) * 1835987936658587942185049196747121 + (597498029382445478596000000000000 : Int) * 45899698416464698554626229918678025000000) * (45899698416464698554626229918678025000000 : Int) = (1044647304732805377649438988254825032466121 : Int) * 45899698416464698554626229918678025000000 * 1835987936658587942185049196747121 := rfl
  have hBridge21 : ((q11EdgeS004G002082F02U ^ 2) + (q11EdgeS004G002082Y ^ 2)) = N3.frac (1044647304732805377649438988254825032466121) (45899698416464698554626229918678025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G002082F02LogArgument = N3.frac (1044647304732805377649438988254825032466121) (45899698416464698554626229918678025000000) := rfl
  have hInt23 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1044647304732805377649438988254825032466121 : Int) * 45899698416464698554626229918678025000000 = (1044647304732805377649438988254825032466121 : Int) * 45899698416464698554626229918678025000000 := rfl
  have hBridge26 : ((q11EdgeS004G002082F02U ^ 2) + (q11EdgeS004G002082Y ^ 2)) = q11EdgeS004G002082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G002082F02AtanArgument_exact : q11EdgeS004G002082F02U / q11EdgeS004G002082Y = q11EdgeS004G002082F02AtanArgument := by
  have hBridge1 : q11EdgeS004G002082F02U = N3.frac (1014746201765862359261) (214242149019432445000) := rfl
  have hBridge2 : q11EdgeS004G002082Y = N3.frac (24443772814000000) (42848429803886489) := rfl
  have hInt3 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (24443772814000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1014746201765862359261 : Int) * 42848429803886489 * (122218864070000000000 : Int) = (1014746201765862359261 : Int) * 214242149019432445000 * (24443772814000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G002082F02U / q11EdgeS004G002082Y) = N3.frac (1014746201765862359261) (122218864070000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G002082F02AtanArgument = N3.frac (1014746201765862359261) (122218864070000000000) := rfl
  have hInt10 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1014746201765862359261 : Int) * 122218864070000000000 = (1014746201765862359261 : Int) * 122218864070000000000 := rfl
  have hBridge13 : (q11EdgeS004G002082F02U / q11EdgeS004G002082Y) = q11EdgeS004G002082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G002082F02LogK : Int := 5
def q11EdgeS004G002082F02LogDown : Rat := ((97750664263 : Rat) / 137438953472)
def q11EdgeS004G002082F02LogUp : Rat := ((782005314105 : Rat) / 1099511627776)
def q11EdgeS004G002082F02LogY : Rat := ((-39688289209 : Rat) / 235189617735)
theorem q11EdgeS004G002082F02LogK_exact : logRed q11EdgeS004G002082F02LogArgument = q11EdgeS004G002082F02LogK := by
  have hBridge1 : q11EdgeS004G002082F02LogArgument = N3.frac (1044647304732805377649438988254825032466121) (45899698416464698554626229918678025000000) := rfl
  have hInt2 : (45899698416464698554626229918678025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-10132154565776281857865593767796607379719 : Int) * 1044647304732805377649438988254825032466121 + (230601252806436757526982842464595600022018 : Int) * 45899698416464698554626229918678025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G002082F02LogArgument.num = (1044647304732805377649438988254825032466121 : Int) ∧ q11EdgeS004G002082F02LogArgument.den = (45899698416464698554626229918678025000000 : Nat) := N3.canonical hInt2 (-10132154565776281857865593767796607379719) (230601252806436757526982842464595600022018) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 1044647304732805377649438988254825032466121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1044647304732805377649438988254825032466121 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1044647304732805377649438988254825032466121 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 45899698416464698554626229918678025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (45899698416464698554626229918678025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 45899698416464698554626229918678025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (734395174663435176874019678698848400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1044647304732805377649438988254825032466121 : Int) * 1 * (734395174663435176874019678698848400000000 : Int) = (1044647304732805377649438988254825032466121 : Int) * 45899698416464698554626229918678025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G002082F02LogArgument / pow2z (4 : Int)) = N3.frac (1044647304732805377649438988254825032466121) (734395174663435176874019678698848400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (734395174663435176874019678698848400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 734395174663435176874019678698848399999999 rfl
  have hInt41 : (4 : Int) * 734395174663435176874019678698848400000000 < (1044647304732805377649438988254825032466121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196361215544675425452238249969081497398362 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G002082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (139 : Int) - 135 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G002082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G002082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1044647304732805377649438988254825032466121 : Int) - (Nat.log2 45899698416464698554626229918678025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G002082F02LogArgument (4) he hBridge42
theorem q11EdgeS004G002082F02LogDown_exact : rdn (q11EdgeS004G002082F02LogArgument / pow2z q11EdgeS004G002082F02LogK) = q11EdgeS004G002082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G002082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G002082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G002082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082F02LogArgument = N3.frac (1044647304732805377649438988254825032466121) (45899698416464698554626229918678025000000) := rfl
  have hInt10 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1468790349326870353748039357397696800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1044647304732805377649438988254825032466121 : Int) * 1 * (1468790349326870353748039357397696800000000 : Int) = (1044647304732805377649438988254825032466121 : Int) * 45899698416464698554626229918678025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082F02LogArgument / pow2z q11EdgeS004G002082F02LogK) = N3.frac (1044647304732805377649438988254825032466121) (1468790349326870353748039357397696800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1468790349326870353748039357397696800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (782005314104 : Int) * 1468790349326870353748039357397696800000000 ≤ (1044647304732805377649438988254825032466121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 294813576319959313321014802741081082576896 rfl
  have hInt18 : (1044647304732805377649438988254825032466121 : Int) * 1099511627776 < ((782005314104 : Int)+1) * 1468790349326870353748039357397696800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1173976773006911040427024554656615717423103 rfl
  have hBridge19 : (rdn (q11EdgeS004G002082F02LogArgument / pow2z q11EdgeS004G002082F02LogK)) = N3.frac (782005314104) 1099511627776 := root129_rdn_cert (782005314104 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G002082F02LogDown = N3.frac (97750664263) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (782005314104 : Int) * 137438953472 = (97750664263 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G002082F02LogArgument / pow2z q11EdgeS004G002082F02LogK)) = q11EdgeS004G002082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G002082F02LogUp_exact : rup (q11EdgeS004G002082F02LogArgument / pow2z q11EdgeS004G002082F02LogK) = q11EdgeS004G002082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G002082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G002082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G002082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082F02LogArgument = N3.frac (1044647304732805377649438988254825032466121) (45899698416464698554626229918678025000000) := rfl
  have hInt10 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1468790349326870353748039357397696800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1044647304732805377649438988254825032466121 : Int) * 1 * (1468790349326870353748039357397696800000000 : Int) = (1044647304732805377649438988254825032466121 : Int) * 45899698416464698554626229918678025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082F02LogArgument / pow2z q11EdgeS004G002082F02LogK) = N3.frac (1044647304732805377649438988254825032466121) (1468790349326870353748039357397696800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1468790349326870353748039357397696800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((782005314105 : Int)-1) * 1468790349326870353748039357397696800000000 < (1044647304732805377649438988254825032466121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 294813576319959313321014802741081082576895 rfl
  have hInt18 : (1044647304732805377649438988254825032466121 : Int) * 1099511627776 ≤ (782005314105 : Int) * 1468790349326870353748039357397696800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1173976773006911040427024554656615717423104 rfl
  have hBridge19 : (rup (q11EdgeS004G002082F02LogArgument / pow2z q11EdgeS004G002082F02LogK)) = N3.frac (782005314105) 1099511627776 := root129_rup_cert (782005314105 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G002082F02LogUp = N3.frac (782005314105) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (782005314105 : Int) * 1099511627776 = (782005314105 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G002082F02LogArgument / pow2z q11EdgeS004G002082F02LogK)) = q11EdgeS004G002082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G002082F02LogY_exact : logCoordinate q11EdgeS004G002082F02LogDown = q11EdgeS004G002082F02LogY := by
  have hBridge1 : q11EdgeS004G002082F02LogDown = N3.frac (97750664263) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((97750664263 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-39688289209 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS004G002082F02LogDown - (1 : Rat)) = N3.frac (-39688289209) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((97750664263 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (235189617735 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS004G002082F02LogDown + (1 : Rat)) = N3.frac (235189617735) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (235189617735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (235189617735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-39688289209 : Int) * 137438953472 * (235189617735 : Int) = (-39688289209 : Int) * 137438953472 * (235189617735 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G002082F02LogDown - (1 : Rat)) / (q11EdgeS004G002082F02LogDown + (1 : Rat))) = N3.frac (-39688289209) (235189617735) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G002082F02LogDown = ((q11EdgeS004G002082F02LogDown - (1 : Rat)) / (q11EdgeS004G002082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G002082F02LogDown = N3.frac (-39688289209) (235189617735) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G002082F02LogY = N3.frac (-39688289209) (235189617735) := rfl
  have hInt23 : (235189617735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (235189617735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-39688289209 : Int) * 235189617735 = (-39688289209 : Int) * 235189617735 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G002082F02LogDown = q11EdgeS004G002082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G002082F02LogH0 : Rat := ((497005686829445438629873656122828601045843129642896723859049198672239309959697358233702714087874716294116357906972 : Rat) / 492251636466749394666883325050368956848764955579415813778547239653946046960026913568126008609892280398223955078125)
def q11EdgeS004G002082F02LogH1 : Rat := ((3018137494754184697227524358456357336601044336195429842994824026101996357934123736999966687 : Rat) / 8899198134434102339534487745663242200426489628317224439533141492568011742700321458061328125)
def q11EdgeS004G002082F02LogH2 : Rat := ((32846254821434562135093943162695424612208387777045300154738437449952 : Rat) / 160884640230677870163992589465101667094588123697779422250782779578125)
def q11EdgeS004G002082F02LogH3 : Rat := ((424926133013695195173421279299616586911737767 : Rat) / 2908561768278979951917001042085818102204548125)
def q11EdgeS004G002082F02LogH4 : Rat := ((7686816813539811412884 : Rat) / 67606191021521076870275)
def q11EdgeS004G002082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G002082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G002082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G002082F02LogP1 : Rat := ((1575160300337225845681 : Rat) / 55314156290335426530225)
def q11EdgeS004G002082F02LogP2 : Rat := ((2481129971758459528614996599595265626353761 : Rat) / 3059655886111654235133468628687678782838550625)
def q11EdgeS004G002082F02LogP3 : Rat := ((3908177431490747791601778789520463329544530876059277213699956241 : Rat) / 169242283879024772510174022684067987463138156097664067562511755140625)
def q11EdgeS004G002082F02LogP4 : Rat := ((6156005936758134178049661223184682876184288864853397330942292737636013402363918845121 : Rat) / 9361494141417692071458357238944449587461631946671365968859538453220895469593844650687890625)
def q11EdgeS004G002082F02LogP5 : Rat := ((9696696160221687967377476188958418867859314870616183022682039544315487058729940393630070553367182085772401 : Rat) / 517823150049437674909318822455582928633116381843281570338471771584021166282625714272963723342873697561768056640625)
def q11EdgeS004G002082F02LogP6 : Rat := ((15273850836013618648143159804278771098995882526652732082239549630624071480176844529058075484899639112210824511866811405314850081 : Rat) / 28642950652588408399039535339254100051602674610969745098169153900018050523596774042726738019528979444910027176102663515136456113525390625)
theorem q11EdgeS004G002082F02LogH6_exact : hsum (q11EdgeS004G002082F02LogY ^ 2) 6 0 = q11EdgeS004G002082F02LogH6 := by
  have hBridge1 : q11EdgeS004G002082F02LogY = N3.frac (-39688289209) (235189617735) := rfl
  have hInt2 : (235189617735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (235189617735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (55314156290335426530225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-39688289209 : Int) * (-39688289209 : Int) * (55314156290335426530225 : Int) = (1575160300337225845681 : Int) * 235189617735 * 235189617735 := rfl
  have hBridge6 : (q11EdgeS004G002082F02LogY * q11EdgeS004G002082F02LogY) = N3.frac (1575160300337225845681) (55314156290335426530225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F02LogY ^ 2) = (q11EdgeS004G002082F02LogY * q11EdgeS004G002082F02LogY) := pow_two q11EdgeS004G002082F02LogY
  have hBridge8 : (q11EdgeS004G002082F02LogY ^ 2) = N3.frac (1575160300337225845681) (55314156290335426530225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G002082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G002082F02LogH5_exact : hsum (q11EdgeS004G002082F02LogY ^ 2) 5 1 = q11EdgeS004G002082F02LogH5 := by
  have hBridge1 : q11EdgeS004G002082F02LogY = N3.frac (-39688289209) (235189617735) := rfl
  have hInt2 : (235189617735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (235189617735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (55314156290335426530225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-39688289209 : Int) * (-39688289209 : Int) * (55314156290335426530225 : Int) = (1575160300337225845681 : Int) * 235189617735 * 235189617735 := rfl
  have hBridge6 : (q11EdgeS004G002082F02LogY * q11EdgeS004G002082F02LogY) = N3.frac (1575160300337225845681) (55314156290335426530225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F02LogY ^ 2) = (q11EdgeS004G002082F02LogY * q11EdgeS004G002082F02LogY) := pow_two q11EdgeS004G002082F02LogY
  have hBridge8 : (q11EdgeS004G002082F02LogY ^ 2) = N3.frac (1575160300337225845681) (55314156290335426530225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (55314156290335426530225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1575160300337225845681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 55314156290335426530225 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G002082F02LogY ^ 2) * q11EdgeS004G002082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G002082F02LogY ^ 2) * q11EdgeS004G002082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G002082F02LogY ^ 2) * q11EdgeS004G002082F02LogH6)) = q11EdgeS004G002082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082F02LogY ^ 2) 5 0 q11EdgeS004G002082F02LogH6 q11EdgeS004G002082F02LogH5 q11EdgeS004G002082F02LogH6_exact hBridge32
theorem q11EdgeS004G002082F02LogH4_exact : hsum (q11EdgeS004G002082F02LogY ^ 2) 4 2 = q11EdgeS004G002082F02LogH4 := by
  have hBridge1 : q11EdgeS004G002082F02LogY = N3.frac (-39688289209) (235189617735) := rfl
  have hInt2 : (235189617735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (235189617735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (55314156290335426530225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-39688289209 : Int) * (-39688289209 : Int) * (55314156290335426530225 : Int) = (1575160300337225845681 : Int) * 235189617735 * 235189617735 := rfl
  have hBridge6 : (q11EdgeS004G002082F02LogY * q11EdgeS004G002082F02LogY) = N3.frac (1575160300337225845681) (55314156290335426530225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F02LogY ^ 2) = (q11EdgeS004G002082F02LogY * q11EdgeS004G002082F02LogY) := pow_two q11EdgeS004G002082F02LogY
  have hBridge8 : (q11EdgeS004G002082F02LogY ^ 2) = N3.frac (1575160300337225845681) (55314156290335426530225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082F02LogH4 = N3.frac (7686816813539811412884) (67606191021521076870275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (55314156290335426530225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (608455719193689691832475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1575160300337225845681 : Int) * (1 : Int) * (608455719193689691832475 : Int) = (1575160300337225845681 : Int) * 55314156290335426530225 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G002082F02LogY ^ 2) * q11EdgeS004G002082F02LogH5) = N3.frac (1575160300337225845681) (608455719193689691832475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (608455719193689691832475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (67606191021521076870275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 608455719193689691832475 + (1575160300337225845681 : Int) * 9) * (67606191021521076870275 : Int) = (7686816813539811412884 : Int) * 9 * 608455719193689691832475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G002082F02LogY ^ 2) * q11EdgeS004G002082F02LogH5)) = N3.frac (7686816813539811412884) (67606191021521076870275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (67606191021521076870275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (67606191021521076870275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7686816813539811412884 : Int) * 67606191021521076870275 = (7686816813539811412884 : Int) * 67606191021521076870275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G002082F02LogY ^ 2) * q11EdgeS004G002082F02LogH5)) = q11EdgeS004G002082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082F02LogY ^ 2) 4 1 q11EdgeS004G002082F02LogH5 q11EdgeS004G002082F02LogH4 q11EdgeS004G002082F02LogH5_exact hBridge32
theorem q11EdgeS004G002082F02LogH3_exact : hsum (q11EdgeS004G002082F02LogY ^ 2) 3 3 = q11EdgeS004G002082F02LogH3 := by
  have hBridge1 : q11EdgeS004G002082F02LogY = N3.frac (-39688289209) (235189617735) := rfl
  have hInt2 : (235189617735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (235189617735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (55314156290335426530225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-39688289209 : Int) * (-39688289209 : Int) * (55314156290335426530225 : Int) = (1575160300337225845681 : Int) * 235189617735 * 235189617735 := rfl
  have hBridge6 : (q11EdgeS004G002082F02LogY * q11EdgeS004G002082F02LogY) = N3.frac (1575160300337225845681) (55314156290335426530225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F02LogY ^ 2) = (q11EdgeS004G002082F02LogY * q11EdgeS004G002082F02LogY) := pow_two q11EdgeS004G002082F02LogY
  have hBridge8 : (q11EdgeS004G002082F02LogY ^ 2) = N3.frac (1575160300337225845681) (55314156290335426530225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082F02LogH3 = N3.frac (424926133013695195173421279299616586911737767) (2908561768278979951917001042085818102204548125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082F02LogH4 = N3.frac (7686816813539811412884) (67606191021521076870275) := rfl
  have hInt19 : (55314156290335426530225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (67606191021521076870275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (415508824039854278845285863155116871743506875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1575160300337225845681 : Int) * (7686816813539811412884 : Int) * (415508824039854278845285863155116871743506875 : Int) = (1345329853405845189733630877785673595461556 : Int) * 55314156290335426530225 * 67606191021521076870275 := rfl
  have hBridge23 : ((q11EdgeS004G002082F02LogY ^ 2) * q11EdgeS004G002082F02LogH4) = N3.frac (1345329853405845189733630877785673595461556) (415508824039854278845285863155116871743506875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (415508824039854278845285863155116871743506875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2908561768278979951917001042085818102204548125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 415508824039854278845285863155116871743506875 + (1345329853405845189733630877785673595461556 : Int) * 7) * (2908561768278979951917001042085818102204548125 : Int) = (424926133013695195173421279299616586911737767 : Int) * 7 * 415508824039854278845285863155116871743506875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G002082F02LogY ^ 2) * q11EdgeS004G002082F02LogH4)) = N3.frac (424926133013695195173421279299616586911737767) (2908561768278979951917001042085818102204548125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2908561768278979951917001042085818102204548125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2908561768278979951917001042085818102204548125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (424926133013695195173421279299616586911737767 : Int) * 2908561768278979951917001042085818102204548125 = (424926133013695195173421279299616586911737767 : Int) * 2908561768278979951917001042085818102204548125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G002082F02LogY ^ 2) * q11EdgeS004G002082F02LogH4)) = q11EdgeS004G002082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082F02LogY ^ 2) 3 2 q11EdgeS004G002082F02LogH4 q11EdgeS004G002082F02LogH3 q11EdgeS004G002082F02LogH4_exact hBridge32
theorem q11EdgeS004G002082F02LogH2_exact : hsum (q11EdgeS004G002082F02LogY ^ 2) 2 4 = q11EdgeS004G002082F02LogH2 := by
  have hBridge1 : q11EdgeS004G002082F02LogY = N3.frac (-39688289209) (235189617735) := rfl
  have hInt2 : (235189617735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (235189617735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (55314156290335426530225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-39688289209 : Int) * (-39688289209 : Int) * (55314156290335426530225 : Int) = (1575160300337225845681 : Int) * 235189617735 * 235189617735 := rfl
  have hBridge6 : (q11EdgeS004G002082F02LogY * q11EdgeS004G002082F02LogY) = N3.frac (1575160300337225845681) (55314156290335426530225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F02LogY ^ 2) = (q11EdgeS004G002082F02LogY * q11EdgeS004G002082F02LogY) := pow_two q11EdgeS004G002082F02LogY
  have hBridge8 : (q11EdgeS004G002082F02LogY ^ 2) = N3.frac (1575160300337225845681) (55314156290335426530225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082F02LogH2 = N3.frac (32846254821434562135093943162695424612208387777045300154738437449952) (160884640230677870163992589465101667094588123697779422250782779578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082F02LogH3 = N3.frac (424926133013695195173421279299616586911737767) (2908561768278979951917001042085818102204548125) := rfl
  have hInt19 : (55314156290335426530225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2908561768278979951917001042085818102204548125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (160884640230677870163992589465101667094588123697779422250782779578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1575160300337225845681 : Int) * (424926133013695195173421279299616586911737767 : Int) * (160884640230677870163992589465101667094588123697779422250782779578125 : Int) = (669326775298988102295425269675091193290763037489415704581881534327 : Int) * 55314156290335426530225 * 2908561768278979951917001042085818102204548125 := rfl
  have hBridge23 : ((q11EdgeS004G002082F02LogY ^ 2) * q11EdgeS004G002082F02LogH3) = N3.frac (669326775298988102295425269675091193290763037489415704581881534327) (160884640230677870163992589465101667094588123697779422250782779578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (160884640230677870163992589465101667094588123697779422250782779578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (160884640230677870163992589465101667094588123697779422250782779578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 160884640230677870163992589465101667094588123697779422250782779578125 + (669326775298988102295425269675091193290763037489415704581881534327 : Int) * 5) * (160884640230677870163992589465101667094588123697779422250782779578125 : Int) = (32846254821434562135093943162695424612208387777045300154738437449952 : Int) * 5 * 160884640230677870163992589465101667094588123697779422250782779578125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G002082F02LogY ^ 2) * q11EdgeS004G002082F02LogH3)) = N3.frac (32846254821434562135093943162695424612208387777045300154738437449952) (160884640230677870163992589465101667094588123697779422250782779578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (160884640230677870163992589465101667094588123697779422250782779578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (160884640230677870163992589465101667094588123697779422250782779578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32846254821434562135093943162695424612208387777045300154738437449952 : Int) * 160884640230677870163992589465101667094588123697779422250782779578125 = (32846254821434562135093943162695424612208387777045300154738437449952 : Int) * 160884640230677870163992589465101667094588123697779422250782779578125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G002082F02LogY ^ 2) * q11EdgeS004G002082F02LogH3)) = q11EdgeS004G002082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082F02LogY ^ 2) 2 3 q11EdgeS004G002082F02LogH3 q11EdgeS004G002082F02LogH2 q11EdgeS004G002082F02LogH3_exact hBridge32
theorem q11EdgeS004G002082F02LogH1_exact : hsum (q11EdgeS004G002082F02LogY ^ 2) 1 5 = q11EdgeS004G002082F02LogH1 := by
  have hBridge1 : q11EdgeS004G002082F02LogY = N3.frac (-39688289209) (235189617735) := rfl
  have hInt2 : (235189617735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (235189617735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (55314156290335426530225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-39688289209 : Int) * (-39688289209 : Int) * (55314156290335426530225 : Int) = (1575160300337225845681 : Int) * 235189617735 * 235189617735 := rfl
  have hBridge6 : (q11EdgeS004G002082F02LogY * q11EdgeS004G002082F02LogY) = N3.frac (1575160300337225845681) (55314156290335426530225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F02LogY ^ 2) = (q11EdgeS004G002082F02LogY * q11EdgeS004G002082F02LogY) := pow_two q11EdgeS004G002082F02LogY
  have hBridge8 : (q11EdgeS004G002082F02LogY ^ 2) = N3.frac (1575160300337225845681) (55314156290335426530225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082F02LogH1 = N3.frac (3018137494754184697227524358456357336601044336195429842994824026101996357934123736999966687) (8899198134434102339534487745663242200426489628317224439533141492568011742700321458061328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082F02LogH2 = N3.frac (32846254821434562135093943162695424612208387777045300154738437449952) (160884640230677870163992589465101667094588123697779422250782779578125) := rfl
  have hInt19 : (55314156290335426530225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (160884640230677870163992589465101667094588123697779422250782779578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8899198134434102339534487745663242200426489628317224439533141492568011742700321458061328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1575160300337225845681 : Int) * (32846254821434562135093943162695424612208387777045300154738437449952 : Int) * (8899198134434102339534487745663242200426489628317224439533141492568011742700321458061328125 : Int) = (51738116609483917382695109901943269792214460089688363150443528579325777034016584312857312 : Int) * 55314156290335426530225 * 160884640230677870163992589465101667094588123697779422250782779578125 := rfl
  have hBridge23 : ((q11EdgeS004G002082F02LogY ^ 2) * q11EdgeS004G002082F02LogH2) = N3.frac (51738116609483917382695109901943269792214460089688363150443528579325777034016584312857312) (8899198134434102339534487745663242200426489628317224439533141492568011742700321458061328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8899198134434102339534487745663242200426489628317224439533141492568011742700321458061328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8899198134434102339534487745663242200426489628317224439533141492568011742700321458061328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8899198134434102339534487745663242200426489628317224439533141492568011742700321458061328125 + (51738116609483917382695109901943269792214460089688363150443528579325777034016584312857312 : Int) * 3) * (8899198134434102339534487745663242200426489628317224439533141492568011742700321458061328125 : Int) = (3018137494754184697227524358456357336601044336195429842994824026101996357934123736999966687 : Int) * 3 * 8899198134434102339534487745663242200426489628317224439533141492568011742700321458061328125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G002082F02LogY ^ 2) * q11EdgeS004G002082F02LogH2)) = N3.frac (3018137494754184697227524358456357336601044336195429842994824026101996357934123736999966687) (8899198134434102339534487745663242200426489628317224439533141492568011742700321458061328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8899198134434102339534487745663242200426489628317224439533141492568011742700321458061328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8899198134434102339534487745663242200426489628317224439533141492568011742700321458061328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3018137494754184697227524358456357336601044336195429842994824026101996357934123736999966687 : Int) * 8899198134434102339534487745663242200426489628317224439533141492568011742700321458061328125 = (3018137494754184697227524358456357336601044336195429842994824026101996357934123736999966687 : Int) * 8899198134434102339534487745663242200426489628317224439533141492568011742700321458061328125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G002082F02LogY ^ 2) * q11EdgeS004G002082F02LogH2)) = q11EdgeS004G002082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082F02LogY ^ 2) 1 4 q11EdgeS004G002082F02LogH2 q11EdgeS004G002082F02LogH1 q11EdgeS004G002082F02LogH2_exact hBridge32
theorem q11EdgeS004G002082F02LogH0_exact : hsum (q11EdgeS004G002082F02LogY ^ 2) 0 6 = q11EdgeS004G002082F02LogH0 := by
  have hBridge1 : q11EdgeS004G002082F02LogY = N3.frac (-39688289209) (235189617735) := rfl
  have hInt2 : (235189617735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (235189617735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (55314156290335426530225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-39688289209 : Int) * (-39688289209 : Int) * (55314156290335426530225 : Int) = (1575160300337225845681 : Int) * 235189617735 * 235189617735 := rfl
  have hBridge6 : (q11EdgeS004G002082F02LogY * q11EdgeS004G002082F02LogY) = N3.frac (1575160300337225845681) (55314156290335426530225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F02LogY ^ 2) = (q11EdgeS004G002082F02LogY * q11EdgeS004G002082F02LogY) := pow_two q11EdgeS004G002082F02LogY
  have hBridge8 : (q11EdgeS004G002082F02LogY ^ 2) = N3.frac (1575160300337225845681) (55314156290335426530225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082F02LogH0 = N3.frac (497005686829445438629873656122828601045843129642896723859049198672239309959697358233702714087874716294116357906972) (492251636466749394666883325050368956848764955579415813778547239653946046960026913568126008609892280398223955078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082F02LogH1 = N3.frac (3018137494754184697227524358456357336601044336195429842994824026101996357934123736999966687) (8899198134434102339534487745663242200426489628317224439533141492568011742700321458061328125) := rfl
  have hInt19 : (55314156290335426530225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8899198134434102339534487745663242200426489628317224439533141492568011742700321458061328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (492251636466749394666883325050368956848764955579415813778547239653946046960026913568126008609892280398223955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1575160300337225845681 : Int) * (3018137494754184697227524358456357336601044336195429842994824026101996357934123736999966687 : Int) * (492251636466749394666883325050368956848764955579415813778547239653946046960026913568126008609892280398223955078125 : Int) = (4754050362696043962990331072459644197078174063480910080501959018293262999670444665576705477982435895892402828847 : Int) * 55314156290335426530225 * 8899198134434102339534487745663242200426489628317224439533141492568011742700321458061328125 := rfl
  have hBridge23 : ((q11EdgeS004G002082F02LogY ^ 2) * q11EdgeS004G002082F02LogH1) = N3.frac (4754050362696043962990331072459644197078174063480910080501959018293262999670444665576705477982435895892402828847) (492251636466749394666883325050368956848764955579415813778547239653946046960026913568126008609892280398223955078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (492251636466749394666883325050368956848764955579415813778547239653946046960026913568126008609892280398223955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (492251636466749394666883325050368956848764955579415813778547239653946046960026913568126008609892280398223955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 492251636466749394666883325050368956848764955579415813778547239653946046960026913568126008609892280398223955078125 + (4754050362696043962990331072459644197078174063480910080501959018293262999670444665576705477982435895892402828847 : Int) * 1) * (492251636466749394666883325050368956848764955579415813778547239653946046960026913568126008609892280398223955078125 : Int) = (497005686829445438629873656122828601045843129642896723859049198672239309959697358233702714087874716294116357906972 : Int) * 1 * 492251636466749394666883325050368956848764955579415813778547239653946046960026913568126008609892280398223955078125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G002082F02LogY ^ 2) * q11EdgeS004G002082F02LogH1)) = N3.frac (497005686829445438629873656122828601045843129642896723859049198672239309959697358233702714087874716294116357906972) (492251636466749394666883325050368956848764955579415813778547239653946046960026913568126008609892280398223955078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (492251636466749394666883325050368956848764955579415813778547239653946046960026913568126008609892280398223955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (492251636466749394666883325050368956848764955579415813778547239653946046960026913568126008609892280398223955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (497005686829445438629873656122828601045843129642896723859049198672239309959697358233702714087874716294116357906972 : Int) * 492251636466749394666883325050368956848764955579415813778547239653946046960026913568126008609892280398223955078125 = (497005686829445438629873656122828601045843129642896723859049198672239309959697358233702714087874716294116357906972 : Int) * 492251636466749394666883325050368956848764955579415813778547239653946046960026913568126008609892280398223955078125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G002082F02LogY ^ 2) * q11EdgeS004G002082F02LogH1)) = q11EdgeS004G002082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082F02LogY ^ 2) 0 5 q11EdgeS004G002082F02LogH1 q11EdgeS004G002082F02LogH0 q11EdgeS004G002082F02LogH1_exact hBridge32
theorem q11EdgeS004G002082F02LogP0_exact : (q11EdgeS004G002082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G002082F02LogP0 := by
  have hBridge1 : q11EdgeS004G002082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G002082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G002082F02LogP1_exact : (q11EdgeS004G002082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G002082F02LogP1 := by
  have hBridge1 : q11EdgeS004G002082F02LogP1 = N3.frac (1575160300337225845681) (55314156290335426530225) := rfl
  have hBridge2 : q11EdgeS004G002082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G002082F02LogY = N3.frac (-39688289209) (235189617735) := rfl
  have hInt4 : (235189617735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (235189617735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55314156290335426530225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-39688289209 : Int) * (-39688289209 : Int) * (55314156290335426530225 : Int) = (1575160300337225845681 : Int) * 235189617735 * 235189617735 := rfl
  have hBridge8 : (q11EdgeS004G002082F02LogY * q11EdgeS004G002082F02LogY) = N3.frac (1575160300337225845681) (55314156290335426530225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F02LogY ^ 2) = (q11EdgeS004G002082F02LogY * q11EdgeS004G002082F02LogY) := pow_two q11EdgeS004G002082F02LogY
  have hBridge10 : (q11EdgeS004G002082F02LogY ^ 2) = N3.frac (1575160300337225845681) (55314156290335426530225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55314156290335426530225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (55314156290335426530225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1575160300337225845681 : Int) * (55314156290335426530225 : Int) = (1575160300337225845681 : Int) * 1 * 55314156290335426530225 := rfl
  have hBridge15 : (q11EdgeS004G002082F02LogP0 * (q11EdgeS004G002082F02LogY ^ 2)) = N3.frac (1575160300337225845681) (55314156290335426530225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (55314156290335426530225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (55314156290335426530225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1575160300337225845681 : Int) * 55314156290335426530225 = (1575160300337225845681 : Int) * 55314156290335426530225 := rfl
  have hBridge19 : (q11EdgeS004G002082F02LogP0 * (q11EdgeS004G002082F02LogY ^ 2)) = q11EdgeS004G002082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F02LogY ^ 2) 0 q11EdgeS004G002082F02LogP0 q11EdgeS004G002082F02LogP1 q11EdgeS004G002082F02LogP0_exact hBridge19
theorem q11EdgeS004G002082F02LogP2_exact : (q11EdgeS004G002082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G002082F02LogP2 := by
  have hBridge1 : q11EdgeS004G002082F02LogP2 = N3.frac (2481129971758459528614996599595265626353761) (3059655886111654235133468628687678782838550625) := rfl
  have hBridge2 : q11EdgeS004G002082F02LogP1 = N3.frac (1575160300337225845681) (55314156290335426530225) := rfl
  have hBridge3 : q11EdgeS004G002082F02LogY = N3.frac (-39688289209) (235189617735) := rfl
  have hInt4 : (235189617735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (235189617735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55314156290335426530225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-39688289209 : Int) * (-39688289209 : Int) * (55314156290335426530225 : Int) = (1575160300337225845681 : Int) * 235189617735 * 235189617735 := rfl
  have hBridge8 : (q11EdgeS004G002082F02LogY * q11EdgeS004G002082F02LogY) = N3.frac (1575160300337225845681) (55314156290335426530225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F02LogY ^ 2) = (q11EdgeS004G002082F02LogY * q11EdgeS004G002082F02LogY) := pow_two q11EdgeS004G002082F02LogY
  have hBridge10 : (q11EdgeS004G002082F02LogY ^ 2) = N3.frac (1575160300337225845681) (55314156290335426530225) := hBridge9.trans hBridge8
  have hInt11 : (55314156290335426530225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55314156290335426530225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3059655886111654235133468628687678782838550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1575160300337225845681 : Int) * (1575160300337225845681 : Int) * (3059655886111654235133468628687678782838550625 : Int) = (2481129971758459528614996599595265626353761 : Int) * 55314156290335426530225 * 55314156290335426530225 := rfl
  have hBridge15 : (q11EdgeS004G002082F02LogP1 * (q11EdgeS004G002082F02LogY ^ 2)) = N3.frac (2481129971758459528614996599595265626353761) (3059655886111654235133468628687678782838550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3059655886111654235133468628687678782838550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3059655886111654235133468628687678782838550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2481129971758459528614996599595265626353761 : Int) * 3059655886111654235133468628687678782838550625 = (2481129971758459528614996599595265626353761 : Int) * 3059655886111654235133468628687678782838550625 := rfl
  have hBridge19 : (q11EdgeS004G002082F02LogP1 * (q11EdgeS004G002082F02LogY ^ 2)) = q11EdgeS004G002082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F02LogY ^ 2) 1 q11EdgeS004G002082F02LogP1 q11EdgeS004G002082F02LogP2 q11EdgeS004G002082F02LogP1_exact hBridge19
theorem q11EdgeS004G002082F02LogP3_exact : (q11EdgeS004G002082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G002082F02LogP3 := by
  have hBridge1 : q11EdgeS004G002082F02LogP3 = N3.frac (3908177431490747791601778789520463329544530876059277213699956241) (169242283879024772510174022684067987463138156097664067562511755140625) := rfl
  have hBridge2 : q11EdgeS004G002082F02LogP2 = N3.frac (2481129971758459528614996599595265626353761) (3059655886111654235133468628687678782838550625) := rfl
  have hBridge3 : q11EdgeS004G002082F02LogY = N3.frac (-39688289209) (235189617735) := rfl
  have hInt4 : (235189617735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (235189617735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55314156290335426530225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-39688289209 : Int) * (-39688289209 : Int) * (55314156290335426530225 : Int) = (1575160300337225845681 : Int) * 235189617735 * 235189617735 := rfl
  have hBridge8 : (q11EdgeS004G002082F02LogY * q11EdgeS004G002082F02LogY) = N3.frac (1575160300337225845681) (55314156290335426530225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F02LogY ^ 2) = (q11EdgeS004G002082F02LogY * q11EdgeS004G002082F02LogY) := pow_two q11EdgeS004G002082F02LogY
  have hBridge10 : (q11EdgeS004G002082F02LogY ^ 2) = N3.frac (1575160300337225845681) (55314156290335426530225) := hBridge9.trans hBridge8
  have hInt11 : (3059655886111654235133468628687678782838550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55314156290335426530225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (169242283879024772510174022684067987463138156097664067562511755140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2481129971758459528614996599595265626353761 : Int) * (1575160300337225845681 : Int) * (169242283879024772510174022684067987463138156097664067562511755140625 : Int) = (3908177431490747791601778789520463329544530876059277213699956241 : Int) * 3059655886111654235133468628687678782838550625 * 55314156290335426530225 := rfl
  have hBridge15 : (q11EdgeS004G002082F02LogP2 * (q11EdgeS004G002082F02LogY ^ 2)) = N3.frac (3908177431490747791601778789520463329544530876059277213699956241) (169242283879024772510174022684067987463138156097664067562511755140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (169242283879024772510174022684067987463138156097664067562511755140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (169242283879024772510174022684067987463138156097664067562511755140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3908177431490747791601778789520463329544530876059277213699956241 : Int) * 169242283879024772510174022684067987463138156097664067562511755140625 = (3908177431490747791601778789520463329544530876059277213699956241 : Int) * 169242283879024772510174022684067987463138156097664067562511755140625 := rfl
  have hBridge19 : (q11EdgeS004G002082F02LogP2 * (q11EdgeS004G002082F02LogY ^ 2)) = q11EdgeS004G002082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F02LogY ^ 2) 2 q11EdgeS004G002082F02LogP2 q11EdgeS004G002082F02LogP3 q11EdgeS004G002082F02LogP2_exact hBridge19
theorem q11EdgeS004G002082F02LogP4_exact : (q11EdgeS004G002082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G002082F02LogP4 := by
  have hBridge1 : q11EdgeS004G002082F02LogP4 = N3.frac (6156005936758134178049661223184682876184288864853397330942292737636013402363918845121) (9361494141417692071458357238944449587461631946671365968859538453220895469593844650687890625) := rfl
  have hBridge2 : q11EdgeS004G002082F02LogP3 = N3.frac (3908177431490747791601778789520463329544530876059277213699956241) (169242283879024772510174022684067987463138156097664067562511755140625) := rfl
  have hBridge3 : q11EdgeS004G002082F02LogY = N3.frac (-39688289209) (235189617735) := rfl
  have hInt4 : (235189617735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (235189617735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55314156290335426530225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-39688289209 : Int) * (-39688289209 : Int) * (55314156290335426530225 : Int) = (1575160300337225845681 : Int) * 235189617735 * 235189617735 := rfl
  have hBridge8 : (q11EdgeS004G002082F02LogY * q11EdgeS004G002082F02LogY) = N3.frac (1575160300337225845681) (55314156290335426530225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F02LogY ^ 2) = (q11EdgeS004G002082F02LogY * q11EdgeS004G002082F02LogY) := pow_two q11EdgeS004G002082F02LogY
  have hBridge10 : (q11EdgeS004G002082F02LogY ^ 2) = N3.frac (1575160300337225845681) (55314156290335426530225) := hBridge9.trans hBridge8
  have hInt11 : (169242283879024772510174022684067987463138156097664067562511755140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55314156290335426530225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9361494141417692071458357238944449587461631946671365968859538453220895469593844650687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3908177431490747791601778789520463329544530876059277213699956241 : Int) * (1575160300337225845681 : Int) * (9361494141417692071458357238944449587461631946671365968859538453220895469593844650687890625 : Int) = (6156005936758134178049661223184682876184288864853397330942292737636013402363918845121 : Int) * 169242283879024772510174022684067987463138156097664067562511755140625 * 55314156290335426530225 := rfl
  have hBridge15 : (q11EdgeS004G002082F02LogP3 * (q11EdgeS004G002082F02LogY ^ 2)) = N3.frac (6156005936758134178049661223184682876184288864853397330942292737636013402363918845121) (9361494141417692071458357238944449587461631946671365968859538453220895469593844650687890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9361494141417692071458357238944449587461631946671365968859538453220895469593844650687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9361494141417692071458357238944449587461631946671365968859538453220895469593844650687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6156005936758134178049661223184682876184288864853397330942292737636013402363918845121 : Int) * 9361494141417692071458357238944449587461631946671365968859538453220895469593844650687890625 = (6156005936758134178049661223184682876184288864853397330942292737636013402363918845121 : Int) * 9361494141417692071458357238944449587461631946671365968859538453220895469593844650687890625 := rfl
  have hBridge19 : (q11EdgeS004G002082F02LogP3 * (q11EdgeS004G002082F02LogY ^ 2)) = q11EdgeS004G002082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F02LogY ^ 2) 3 q11EdgeS004G002082F02LogP3 q11EdgeS004G002082F02LogP4 q11EdgeS004G002082F02LogP3_exact hBridge19
theorem q11EdgeS004G002082F02LogP5_exact : (q11EdgeS004G002082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G002082F02LogP5 := by
  have hBridge1 : q11EdgeS004G002082F02LogP5 = N3.frac (9696696160221687967377476188958418867859314870616183022682039544315487058729940393630070553367182085772401) (517823150049437674909318822455582928633116381843281570338471771584021166282625714272963723342873697561768056640625) := rfl
  have hBridge2 : q11EdgeS004G002082F02LogP4 = N3.frac (6156005936758134178049661223184682876184288864853397330942292737636013402363918845121) (9361494141417692071458357238944449587461631946671365968859538453220895469593844650687890625) := rfl
  have hBridge3 : q11EdgeS004G002082F02LogY = N3.frac (-39688289209) (235189617735) := rfl
  have hInt4 : (235189617735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (235189617735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55314156290335426530225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-39688289209 : Int) * (-39688289209 : Int) * (55314156290335426530225 : Int) = (1575160300337225845681 : Int) * 235189617735 * 235189617735 := rfl
  have hBridge8 : (q11EdgeS004G002082F02LogY * q11EdgeS004G002082F02LogY) = N3.frac (1575160300337225845681) (55314156290335426530225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F02LogY ^ 2) = (q11EdgeS004G002082F02LogY * q11EdgeS004G002082F02LogY) := pow_two q11EdgeS004G002082F02LogY
  have hBridge10 : (q11EdgeS004G002082F02LogY ^ 2) = N3.frac (1575160300337225845681) (55314156290335426530225) := hBridge9.trans hBridge8
  have hInt11 : (9361494141417692071458357238944449587461631946671365968859538453220895469593844650687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55314156290335426530225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (517823150049437674909318822455582928633116381843281570338471771584021166282625714272963723342873697561768056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6156005936758134178049661223184682876184288864853397330942292737636013402363918845121 : Int) * (1575160300337225845681 : Int) * (517823150049437674909318822455582928633116381843281570338471771584021166282625714272963723342873697561768056640625 : Int) = (9696696160221687967377476188958418867859314870616183022682039544315487058729940393630070553367182085772401 : Int) * 9361494141417692071458357238944449587461631946671365968859538453220895469593844650687890625 * 55314156290335426530225 := rfl
  have hBridge15 : (q11EdgeS004G002082F02LogP4 * (q11EdgeS004G002082F02LogY ^ 2)) = N3.frac (9696696160221687967377476188958418867859314870616183022682039544315487058729940393630070553367182085772401) (517823150049437674909318822455582928633116381843281570338471771584021166282625714272963723342873697561768056640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (517823150049437674909318822455582928633116381843281570338471771584021166282625714272963723342873697561768056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (517823150049437674909318822455582928633116381843281570338471771584021166282625714272963723342873697561768056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9696696160221687967377476188958418867859314870616183022682039544315487058729940393630070553367182085772401 : Int) * 517823150049437674909318822455582928633116381843281570338471771584021166282625714272963723342873697561768056640625 = (9696696160221687967377476188958418867859314870616183022682039544315487058729940393630070553367182085772401 : Int) * 517823150049437674909318822455582928633116381843281570338471771584021166282625714272963723342873697561768056640625 := rfl
  have hBridge19 : (q11EdgeS004G002082F02LogP4 * (q11EdgeS004G002082F02LogY ^ 2)) = q11EdgeS004G002082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F02LogY ^ 2) 4 q11EdgeS004G002082F02LogP4 q11EdgeS004G002082F02LogP5 q11EdgeS004G002082F02LogP4_exact hBridge19
theorem q11EdgeS004G002082F02LogP6_exact : (q11EdgeS004G002082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G002082F02LogP6 := by
  have hBridge1 : q11EdgeS004G002082F02LogP6 = N3.frac (15273850836013618648143159804278771098995882526652732082239549630624071480176844529058075484899639112210824511866811405314850081) (28642950652588408399039535339254100051602674610969745098169153900018050523596774042726738019528979444910027176102663515136456113525390625) := rfl
  have hBridge2 : q11EdgeS004G002082F02LogP5 = N3.frac (9696696160221687967377476188958418867859314870616183022682039544315487058729940393630070553367182085772401) (517823150049437674909318822455582928633116381843281570338471771584021166282625714272963723342873697561768056640625) := rfl
  have hBridge3 : q11EdgeS004G002082F02LogY = N3.frac (-39688289209) (235189617735) := rfl
  have hInt4 : (235189617735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (235189617735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55314156290335426530225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-39688289209 : Int) * (-39688289209 : Int) * (55314156290335426530225 : Int) = (1575160300337225845681 : Int) * 235189617735 * 235189617735 := rfl
  have hBridge8 : (q11EdgeS004G002082F02LogY * q11EdgeS004G002082F02LogY) = N3.frac (1575160300337225845681) (55314156290335426530225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F02LogY ^ 2) = (q11EdgeS004G002082F02LogY * q11EdgeS004G002082F02LogY) := pow_two q11EdgeS004G002082F02LogY
  have hBridge10 : (q11EdgeS004G002082F02LogY ^ 2) = N3.frac (1575160300337225845681) (55314156290335426530225) := hBridge9.trans hBridge8
  have hInt11 : (517823150049437674909318822455582928633116381843281570338471771584021166282625714272963723342873697561768056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55314156290335426530225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28642950652588408399039535339254100051602674610969745098169153900018050523596774042726738019528979444910027176102663515136456113525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9696696160221687967377476188958418867859314870616183022682039544315487058729940393630070553367182085772401 : Int) * (1575160300337225845681 : Int) * (28642950652588408399039535339254100051602674610969745098169153900018050523596774042726738019528979444910027176102663515136456113525390625 : Int) = (15273850836013618648143159804278771098995882526652732082239549630624071480176844529058075484899639112210824511866811405314850081 : Int) * 517823150049437674909318822455582928633116381843281570338471771584021166282625714272963723342873697561768056640625 * 55314156290335426530225 := rfl
  have hBridge15 : (q11EdgeS004G002082F02LogP5 * (q11EdgeS004G002082F02LogY ^ 2)) = N3.frac (15273850836013618648143159804278771098995882526652732082239549630624071480176844529058075484899639112210824511866811405314850081) (28642950652588408399039535339254100051602674610969745098169153900018050523596774042726738019528979444910027176102663515136456113525390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (28642950652588408399039535339254100051602674610969745098169153900018050523596774042726738019528979444910027176102663515136456113525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (28642950652588408399039535339254100051602674610969745098169153900018050523596774042726738019528979444910027176102663515136456113525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15273850836013618648143159804278771098995882526652732082239549630624071480176844529058075484899639112210824511866811405314850081 : Int) * 28642950652588408399039535339254100051602674610969745098169153900018050523596774042726738019528979444910027176102663515136456113525390625 = (15273850836013618648143159804278771098995882526652732082239549630624071480176844529058075484899639112210824511866811405314850081 : Int) * 28642950652588408399039535339254100051602674610969745098169153900018050523596774042726738019528979444910027176102663515136456113525390625 := rfl
  have hBridge19 : (q11EdgeS004G002082F02LogP5 * (q11EdgeS004G002082F02LogY ^ 2)) = q11EdgeS004G002082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F02LogY ^ 2) 5 q11EdgeS004G002082F02LogP5 q11EdgeS004G002082F02LogP6 q11EdgeS004G002082F02LogP5_exact hBridge19
def q11EdgeS004G002082F02LogPositive : QI := ⟨((1717973753523 : Rat) / 549755813888), ((13421669951 : Rat) / 4294967296)⟩
theorem q11EdgeS004G002082F02LogPositive_exact : logPos q11EdgeS004G002082F02LogArgument q11EdgeS004G002082F02LogK = q11EdgeS004G002082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G002082F02LogArgument q11EdgeS004G002082F02LogK q11EdgeS004G002082F02LogDown q11EdgeS004G002082F02LogUp q11EdgeS004G002082F02LogY q11EdgeS004G002082F02LogH0 q11EdgeS004G002082F02LogP6 q11EdgeS004G002082F02LogPositive
    q11EdgeS004G002082F02LogDown_exact q11EdgeS004G002082F02LogUp_exact q11EdgeS004G002082F02LogY_exact q11EdgeS004G002082F02LogH0_exact q11EdgeS004G002082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082F02LogDown = N3.frac (97750664263) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G002082F02LogUp = N3.frac (782005314105) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G002082F02LogY = N3.frac (-39688289209) (235189617735) := rfl
  have hBridge7 : q11EdgeS004G002082F02LogH0 = N3.frac (497005686829445438629873656122828601045843129642896723859049198672239309959697358233702714087874716294116357906972) (492251636466749394666883325050368956848764955579415813778547239653946046960026913568126008609892280398223955078125) := rfl
  have hBridge8 : q11EdgeS004G002082F02LogP6 = N3.frac (15273850836013618648143159804278771098995882526652732082239549630624071480176844529058075484899639112210824511866811405314850081) (28642950652588408399039535339254100051602674610969745098169153900018050523596774042726738019528979444910027176102663515136456113525390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (97750664263 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97750664262 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G002082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (235189617735 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 235189617734 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-39688289209 : Int) * 1 < (0 : Int) * 235189617735 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39688289208 rfl
  have hBridge16 : q11EdgeS004G002082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G002082F02LogY) = N3.frac (39688289209) (235189617735) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-39688289209) (235189617735))
  have hInt18 : (235189617735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (492251636466749394666883325050368956848764955579415813778547239653946046960026913568126008609892280398223955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (115772474210042976169746936882442024581971740109587060677190471237851004468843088627399440845271884166385725567744030810546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-39688289209 : Int) * (497005686829445438629873656122828601045843129642896723859049198672239309959697358233702714087874716294116357906972 : Int) * (115772474210042976169746936882442024581971740109587060677190471237851004468843088627399440845271884166385725567744030810546875 : Int) = (-19725305437404712825428286371333035145444301996512966069036555148663532533339062887692470727647810380439714717709658653465148 : Int) * 235189617735 * 492251636466749394666883325050368956848764955579415813778547239653946046960026913568126008609892280398223955078125 := rfl
  have hBridge22 : (q11EdgeS004G002082F02LogY * q11EdgeS004G002082F02LogH0) = N3.frac (-19725305437404712825428286371333035145444301996512966069036555148663532533339062887692470727647810380439714717709658653465148) (115772474210042976169746936882442024581971740109587060677190471237851004468843088627399440845271884166385725567744030810546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (115772474210042976169746936882442024581971740109587060677190471237851004468843088627399440845271884166385725567744030810546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (115772474210042976169746936882442024581971740109587060677190471237851004468843088627399440845271884166385725567744030810546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-19725305437404712825428286371333035145444301996512966069036555148663532533339062887692470727647810380439714717709658653465148 : Int) * (115772474210042976169746936882442024581971740109587060677190471237851004468843088627399440845271884166385725567744030810546875 : Int) = (-39450610874809425650856572742666070290888603993025932138073110297327065066678125775384941455295620760879429435419317306930296 : Int) * 1 * 115772474210042976169746936882442024581971740109587060677190471237851004468843088627399440845271884166385725567744030810546875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G002082F02LogY * q11EdgeS004G002082F02LogH0)) = N3.frac (-39450610874809425650856572742666070290888603993025932138073110297327065066678125775384941455295620760879429435419317306930296) (115772474210042976169746936882442024581971740109587060677190471237851004468843088627399440845271884166385725567744030810546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (235189617735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (28642950652588408399039535339254100051602674610969745098169153900018050523596774042726738019528979444910027176102663515136456113525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6736524614784736559662171657591195331167876815857564187288793354113629712244641884388072071876511640403061783016046959240274499702640384310302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39688289209 : Int) * (15273850836013618648143159804278771098995882526652732082239549630624071480176844529058075484899639112210824511866811405314850081 : Int) * (6736524614784736559662171657591195331167876815857564187288793354113629712244641884388072071876511640403061783016046959240274499702640384310302734375 : Int) = (606193009314834929570141337147319703036059355217983281589916018158117272062347316134286304201649789425151206607316263542795489717205075929 : Int) * 235189617735 * 28642950652588408399039535339254100051602674610969745098169153900018050523596774042726738019528979444910027176102663515136456113525390625 := rfl
  have hBridge32 : ((-q11EdgeS004G002082F02LogY) * q11EdgeS004G002082F02LogP6) = N3.frac (606193009314834929570141337147319703036059355217983281589916018158117272062347316134286304201649789425151206607316263542795489717205075929) (6736524614784736559662171657591195331167876815857564187288793354113629712244641884388072071876511640403061783016046959240274499702640384310302734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (235189617735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (235189617735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (55314156290335426530225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-39688289209 : Int) * (-39688289209 : Int) * (55314156290335426530225 : Int) = (1575160300337225845681 : Int) * 235189617735 * 235189617735 := rfl
  have hBridge37 : (q11EdgeS004G002082F02LogY * q11EdgeS004G002082F02LogY) = N3.frac (1575160300337225845681) (55314156290335426530225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G002082F02LogY ^ 2) = (q11EdgeS004G002082F02LogY * q11EdgeS004G002082F02LogY) := pow_two q11EdgeS004G002082F02LogY
  have hBridge39 : (q11EdgeS004G002082F02LogY ^ 2) = N3.frac (1575160300337225845681) (55314156290335426530225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (55314156290335426530225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (55314156290335426530225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 55314156290335426530225 - (1575160300337225845681 : Int) * 1) * (55314156290335426530225 : Int) = (53738995989998200684544 : Int) * 1 * 55314156290335426530225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G002082F02LogY ^ 2)) = N3.frac (53738995989998200684544) (55314156290335426530225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6736524614784736559662171657591195331167876815857564187288793354113629712244641884388072071876511640403061783016046959240274499702640384310302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (55314156290335426530225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6544691152121808283582196459825376314299590678257895093354750297116721328894716975385972033026917621027143062824354080137431104920905318400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (53738995989998200684544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (606193009314834929570141337147319703036059355217983281589916018158117272062347316134286304201649789425151206607316263542795489717205075929 : Int) * 55314156290335426530225 * (6544691152121808283582196459825376314299590678257895093354750297116721328894716975385972033026917621027143062824354080137431104920905318400000000000 : Int) = (606193009314834929570141337147319703036059355217983281589916018158117272062347316134286304201649789425151206607316263542795489717205075929 : Int) * 6736524614784736559662171657591195331167876815857564187288793354113629712244641884388072071876511640403061783016046959240274499702640384310302734375 * (53738995989998200684544 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G002082F02LogY) * q11EdgeS004G002082F02LogP6) / ((1 : Rat) - (q11EdgeS004G002082F02LogY ^ 2))) = N3.frac (606193009314834929570141337147319703036059355217983281589916018158117272062347316134286304201649789425151206607316263542795489717205075929) (6544691152121808283582196459825376314299590678257895093354750297116721328894716975385972033026917621027143062824354080137431104920905318400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6544691152121808283582196459825376314299590678257895093354750297116721328894716975385972033026917621027143062824354080137431104920905318400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3272345576060904141791098229912688157149795339128947546677375148558360664447358487692986016513458810513571531412177040068715552460452659200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (606193009314834929570141337147319703036059355217983281589916018158117272062347316134286304201649789425151206607316263542795489717205075929 : Int) * (3272345576060904141791098229912688157149795339128947546677375148558360664447358487692986016513458810513571531412177040068715552460452659200000000000 : Int) = (606193009314834929570141337147319703036059355217983281589916018158117272062347316134286304201649789425151206607316263542795489717205075929 : Int) * 1 * 6544691152121808283582196459825376314299590678257895093354750297116721328894716975385972033026917621027143062824354080137431104920905318400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G002082F02LogY) * q11EdgeS004G002082F02LogP6) / ((1 : Rat) - (q11EdgeS004G002082F02LogY ^ 2)))) = N3.frac (606193009314834929570141337147319703036059355217983281589916018158117272062347316134286304201649789425151206607316263542795489717205075929) (3272345576060904141791098229912688157149795339128947546677375148558360664447358487692986016513458810513571531412177040068715552460452659200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS004G002082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G002082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G002082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G002082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((782005314105 : Int) * 137438953472 - (97750664263 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS004G002082F02LogUp - q11EdgeS004G002082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (782005314104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (97750664263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (782005314104 : Int) = (1 : Int) * 1099511627776 * (97750664263 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G002082F02LogUp - q11EdgeS004G002082F02LogDown) / q11EdgeS004G002082F02LogDown) = N3.frac (1) (782005314104) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (115772474210042976169746936882442024581971740109587060677190471237851004468843088627399440845271884166385725567744030810546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3272345576060904141791098229912688157149795339128947546677375148558360664447358487692986016513458810513571531412177040068715552460452659200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (7199160267333989111940416105807913945729549746083684602690225326828393461784188672924569236329609383129857369106789488151174215412995850240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-39450610874809425650856572742666070290888603993025932138073110297327065066678125775384941455295620760879429435419317306930296 : Int) * 3272345576060904141791098229912688157149795339128947546677375148558360664447358487692986016513458810513571531412177040068715552460452659200000000000 - (606193009314834929570141337147319703036059355217983281589916018158117272062347316134286304201649789425151206607316263542795489717205075929 : Int) * 115772474210042976169746936882442024581971740109587060677190471237851004468843088627399440845271884166385725567744030810546875) * (7199160267333989111940416105807913945729549746083684602690225326828393461784188672924569236329609383129857369106789488151174215412995850240000000000 : Int) = (-2453184769732959102931305332605945540561129150220856117552070518686923000466783451907988364837840450159914813014764109435216670285369772718163969143 : Int) * 115772474210042976169746936882442024581971740109587060677190471237851004468843088627399440845271884166385725567744030810546875 * 3272345576060904141791098229912688157149795339128947546677375148558360664447358487692986016513458810513571531412177040068715552460452659200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G002082F02LogY * q11EdgeS004G002082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G002082F02LogY) * q11EdgeS004G002082F02LogP6) / ((1 : Rat) - (q11EdgeS004G002082F02LogY ^ 2))))) = N3.frac (-2453184769732959102931305332605945540561129150220856117552070518686923000466783451907988364837840450159914813014764109435216670285369772718163969143) (7199160267333989111940416105807913945729549746083684602690225326828393461784188672924569236329609383129857369106789488151174215412995850240000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G002082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (7199160267333989111940416105807913945729549746083684602690225326828393461784188672924569236329609383129857369106789488151174215412995850240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (70304299485683487421293126033280409626265134239098482448146731707308529900236217509028996448531341632127513370183491095226310697392537600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2453184769732959102931305332605945540561129150220856117552070518686923000466783451907988364837840450159914813014764109435216670285369772718163969143 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 7199160267333989111940416105807913945729549746083684602690225326828393461784188672924569236329609383129857369106789488151174215412995850240000000000) * (70304299485683487421293126033280409626265134239098482448146731707308529900236217509028996448531341632127513370183491095226310697392537600000000000000000000 : Int) = (219699252331794183297892854307252607943712265831654925841047780954448808745369442630067243029692809361525379396046480230183852729660593541173227596531923521 : Int) * 7199160267333989111940416105807913945729549746083684602690225326828393461784188672924569236329609383129857369106789488151174215412995850240000000000 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G002082F02LogY * q11EdgeS004G002082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G002082F02LogY) * q11EdgeS004G002082F02LogP6) / ((1 : Rat) - (q11EdgeS004G002082F02LogY ^ 2))))) + ((q11EdgeS004G002082F02LogK : Rat) * L2.lo)) = N3.frac (219699252331794183297892854307252607943712265831654925841047780954448808745369442630067243029692809361525379396046480230183852729660593541173227596531923521) (70304299485683487421293126033280409626265134239098482448146731707308529900236217509028996448531341632127513370183491095226310697392537600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (115772474210042976169746936882442024581971740109587060677190471237851004468843088627399440845271884166385725567744030810546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3272345576060904141791098229912688157149795339128947546677375148558360664447358487692986016513458810513571531412177040068715552460452659200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (5142257333809992222814582932719938532663964104345489001921589519163138186988706194946120883092578130807040977933421062965124439580711321600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-39450610874809425650856572742666070290888603993025932138073110297327065066678125775384941455295620760879429435419317306930296 : Int) * 3272345576060904141791098229912688157149795339128947546677375148558360664447358487692986016513458810513571531412177040068715552460452659200000000000 + (606193009314834929570141337147319703036059355217983281589916018158117272062347316134286304201649789425151206607316263542795489717205075929 : Int) * 115772474210042976169746936882442024581971740109587060677190471237851004468843088627399440845271884166385725567744030810546875) * (5142257333809992222814582932719938532663964104345489001921589519163138186988706194946120883092578130807040977933421062965124439580711321600000000000 : Int) = (-1752274833618364187104308316069516897937801754901567824709245771208066086122191039166900124176414794051896956817213428830732221926478298544615453611 : Int) * 115772474210042976169746936882442024581971740109587060677190471237851004468843088627399440845271884166385725567744030810546875 * 3272345576060904141791098229912688157149795339128947546677375148558360664447358487692986016513458810513571531412177040068715552460452659200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G002082F02LogY * q11EdgeS004G002082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G002082F02LogY) * q11EdgeS004G002082F02LogP6) / ((1 : Rat) - (q11EdgeS004G002082F02LogY ^ 2))))) = N3.frac (-1752274833618364187104308316069516897937801754901567824709245771208066086122191039166900124176414794051896956817213428830732221926478298544615453611) (5142257333809992222814582932719938532663964104345489001921589519163138186988706194946120883092578130807040977933421062965124439580711321600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (5142257333809992222814582932719938532663964104345489001921589519163138186988706194946120883092578130807040977933421062965124439580711321600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (782005314104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (35995801336669945559702080529039569728647748730418423013451126634141967308920943364622846181648046915649286845533947440755871077064979251200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1752274833618364187104308316069516897937801754901567824709245771208066086122191039166900124176414794051896956817213428830732221926478298544615453611 : Int) * 782005314104 + (1 : Int) * 5142257333809992222814582932719938532663964104345489001921589519163138186988706194946120883092578130807040977933421062965124439580711321600000000000) * (35995801336669945559702080529039569728647748730418423013451126634141967308920943364622846181648046915649286845533947440755871077064979251200000000000 : Int) = (-12265923835282519186037312293161259193542889495662010964630642777410134196389644365799536407240120563660776438935857338934428384078180397012308175277 : Int) * 5142257333809992222814582932719938532663964104345489001921589519163138186988706194946120883092578130807040977933421062965124439580711321600000000000 * 782005314104 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G002082F02LogY * q11EdgeS004G002082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G002082F02LogY) * q11EdgeS004G002082F02LogP6) / ((1 : Rat) - (q11EdgeS004G002082F02LogY ^ 2))))) + ((q11EdgeS004G002082F02LogUp - q11EdgeS004G002082F02LogDown) / q11EdgeS004G002082F02LogDown)) = N3.frac (-12265923835282519186037312293161259193542889495662010964630642777410134196389644365799536407240120563660776438935857338934428384078180397012308175277) (35995801336669945559702080529039569728647748730418423013451126634141967308920943364622846181648046915649286845533947440755871077064979251200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G002082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (35995801336669945559702080529039569728647748730418423013451126634141967308920943364622846181648046915649286845533947440755871077064979251200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (70304299485683487421293126033280409626265134239098482448146731707308529900236217509028996448531341632127513370183491095226310697392537600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-12265923835282519186037312293161259193542889495662010964630642777410134196389644365799536407240120563660776438935857338934428384078180397012308175277 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 35995801336669945559702080529039569728647748730418423013451126634141967308920943364622846181648046915649286845533947440755871077064979251200000000000) * (70304299485683487421293126033280409626265134239098482448146731707308529900236217509028996448531341632127513370183491095226310697392537600000000000000000000 : Int) = (219699252357931441752578778870830377937972552273232010746854321110067115231720084284190515009172665619263488491839846329441472654614379095435514756343104959 : Int) * 35995801336669945559702080529039569728647748730418423013451126634141967308920943364622846181648046915649286845533947440755871077064979251200000000000 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G002082F02LogY * q11EdgeS004G002082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G002082F02LogY) * q11EdgeS004G002082F02LogP6) / ((1 : Rat) - (q11EdgeS004G002082F02LogY ^ 2))))) + ((q11EdgeS004G002082F02LogUp - q11EdgeS004G002082F02LogDown) / q11EdgeS004G002082F02LogDown)) + ((q11EdgeS004G002082F02LogK : Rat) * L2.hi)) = N3.frac (219699252357931441752578778870830377937972552273232010746854321110067115231720084284190515009172665619263488491839846329441472654614379095435514756343104959) (70304299485683487421293126033280409626265134239098482448146731707308529900236217509028996448531341632127513370183491095226310697392537600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (70304299485683487421293126033280409626265134239098482448146731707308529900236217509028996448531341632127513370183491095226310697392537600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3435947507046 : Int) * 70304299485683487421293126033280409626265134239098482448146731707308529900236217509028996448531341632127513370183491095226310697392537600000000000000000000 ≤ (219699252331794183297892854307252607943712265831654925841047780954448808745369442630067243029692809361525379396046480230183852729660593541173227596531923521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51627543875268618540021517776833036081165029227461702079353963397477532006284640455679793426938780614037280616868650646448821253867621854539402923051319296 rfl
  have hInt115 : (219699252331794183297892854307252607943712265831654925841047780954448808745369442630067243029692809361525379396046480230183852729660593541173227596531923521 : Int) * 1099511627776 < ((3435947507046 : Int)+1) * 70304299485683487421293126033280409626265134239098482448146731707308529900236217509028996448531341632127513370183491095226310697392537600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18676755610414868881271608256447373545100105011636780368792768309830997893951577053349203021592561018090232753314840448777489443524915745460597076948680703 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G002082F02LogY * q11EdgeS004G002082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G002082F02LogY) * q11EdgeS004G002082F02LogP6) / ((1 : Rat) - (q11EdgeS004G002082F02LogY ^ 2))))) + ((q11EdgeS004G002082F02LogK : Rat) * L2.lo))) = N3.frac (3435947507046) 1099511627776 := root129_rdn_cert (3435947507046 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (70304299485683487421293126033280409626265134239098482448146731707308529900236217509028996448531341632127513370183491095226310697392537600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3435947507456 : Int)-1) * 70304299485683487421293126033280409626265134239098482448146731707308529900236217509028996448531341632127513370183491095226310697392537600000000000000000000 < (219699252357931441752578778870830377937972552273232010746854321110067115231720084284190515009172665619263488491839846329441472654614379095435514756343104959 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35388643344461514966069258922403221349168474800490981437933211660141933836819635583886669725748180897919786148862061556355462360481473387275354624107741183 rfl
  have hInt119 : (219699252357931441752578778870830377937972552273232010746854321110067115231720084284190515009172665619263488491839846329441472654614379095435514756343104959 : Int) * 1099511627776 ≤ (3435947507456 : Int) * 70304299485683487421293126033280409626265134239098482448146731707308529900236217509028996448531341632127513370183491095226310697392537600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34915656141221972455223867110877188277096659438607501010213520047166596063416581925142326722783160734207727221321429538870848336911064212724645375892258816 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G002082F02LogY * q11EdgeS004G002082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G002082F02LogY) * q11EdgeS004G002082F02LogP6) / ((1 : Rat) - (q11EdgeS004G002082F02LogY ^ 2))))) + ((q11EdgeS004G002082F02LogUp - q11EdgeS004G002082F02LogDown) / q11EdgeS004G002082F02LogDown)) + ((q11EdgeS004G002082F02LogK : Rat) * L2.hi))) = N3.frac (3435947507456) 1099511627776 := root129_rup_cert (3435947507456 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G002082F02LogPositive.lo = N3.frac (1717973753523) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G002082F02LogPositive.hi = N3.frac (13421669951) (4294967296) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3435947507046 : Int) * 549755813888 = (1717973753523 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G002082F02LogY * q11EdgeS004G002082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G002082F02LogY) * q11EdgeS004G002082F02LogP6) / ((1 : Rat) - (q11EdgeS004G002082F02LogY ^ 2))))) + ((q11EdgeS004G002082F02LogK : Rat) * L2.lo))) = q11EdgeS004G002082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3435947507456 : Int) * 4294967296 = (13421669951 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G002082F02LogY * q11EdgeS004G002082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G002082F02LogY) * q11EdgeS004G002082F02LogP6) / ((1 : Rat) - (q11EdgeS004G002082F02LogY ^ 2))))) + ((q11EdgeS004G002082F02LogUp - q11EdgeS004G002082F02LogDown) / q11EdgeS004G002082F02LogDown)) + ((q11EdgeS004G002082F02LogK : Rat) * L2.hi))) = q11EdgeS004G002082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G002082F02LogValue : QI := ⟨((1717973753523 : Rat) / 549755813888), ((13421669951 : Rat) / 4294967296)⟩
theorem q11EdgeS004G002082F02LogValue_exact : logI q11EdgeS004G002082F02LogArgument = q11EdgeS004G002082F02LogValue := by
  refine q11LogI082_exact q11EdgeS004G002082F02LogArgument q11EdgeS004G002082F02LogK q11EdgeS004G002082F02LogPositive q11EdgeS004G002082F02LogValue q11EdgeS004G002082F02LogK_exact q11EdgeS004G002082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082F02LogArgument = N3.frac (1044647304732805377649438988254825032466121) (45899698416464698554626229918678025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (45899698416464698554626229918678025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45899698416464698554626229918678024999999 rfl
  have hInt7 : (0 : Int) * 45899698416464698554626229918678025000000 < (1044647304732805377649438988254825032466121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1044647304732805377649438988254825032466120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G002082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G002082F02LogPositive.lo = N3.frac (1717973753523) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G002082F02LogPositive.hi = N3.frac (13421669951) (4294967296) := rfl
  have hBridge11 : q11EdgeS004G002082F02LogValue.lo = N3.frac (1717973753523) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G002082F02LogValue.hi = N3.frac (13421669951) (4294967296) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1717973753523 : Int) * 549755813888 = (1717973753523 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G002082F02LogPositive.lo = q11EdgeS004G002082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (13421669951 : Int) * 4294967296 = (13421669951 : Int) * 4294967296 := rfl
  have hBridge20 : q11EdgeS004G002082F02LogPositive.hi = q11EdgeS004G002082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G002082F02AtanMagnitude : Rat := ((1014746201765862359261 : Rat) / 122218864070000000000)
def q11EdgeS004G002082F02AtanReduced : Rat := ((122218864070000000000 : Rat) / 1014746201765862359261)
def q11EdgeS004G002082F02AtanRatio : Rat := ((122218864070000000000 : Rat) / 1014746201765862359261)
def q11EdgeS004G002082F02AtanDown : Rat := ((66214124253 : Rat) / 549755813888)
def q11EdgeS004G002082F02AtanUp : Rat := ((132428248507 : Rat) / 1099511627776)
def q11EdgeS004G002082F02AtanIndex : Nat := 0
theorem q11EdgeS004G002082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G002082F02AtanArgument = q11EdgeS004G002082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G002082F02AtanArgument = N3.frac (1014746201765862359261) (122218864070000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (122218864070000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122218864069999999999 rfl
  have hInt5 : (0 : Int) * 122218864070000000000 ≤ (1014746201765862359261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1014746201765862359261 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G002082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G002082F02AtanMagnitude = N3.frac (1014746201765862359261) (122218864070000000000) := rfl
  have hInt8 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1014746201765862359261 : Int) * 122218864070000000000 = (1014746201765862359261 : Int) * 122218864070000000000 := rfl
  have hBridge11 : q11EdgeS004G002082F02AtanArgument = q11EdgeS004G002082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G002082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G002082F02AtanMagnitude = q11EdgeS004G002082F02AtanReduced := by
  have hBridge1 : q11EdgeS004G002082F02AtanMagnitude = N3.frac (1014746201765862359261) (122218864070000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (122218864070000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122218864069999999999 rfl
  have hInt5 : (1 : Int) * 122218864070000000000 < (1014746201765862359261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 892527337695862359260 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G002082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1014746201765862359261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1014746201765862359261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 122218864070000000000 * (1014746201765862359261 : Int) = (122218864070000000000 : Int) * 1 * (1014746201765862359261 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G002082F02AtanMagnitude) = N3.frac (122218864070000000000) (1014746201765862359261) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G002082F02AtanReduced = N3.frac (122218864070000000000) (1014746201765862359261) := rfl
  have hInt14 : (1014746201765862359261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1014746201765862359261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (122218864070000000000 : Int) * 1014746201765862359261 = (122218864070000000000 : Int) * 1014746201765862359261 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G002082F02AtanMagnitude) = q11EdgeS004G002082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G002082F02AtanIndex_exact : atIdx q11EdgeS004G002082F02AtanReduced = q11EdgeS004G002082F02AtanIndex := by
  have hBridge1 : q11EdgeS004G002082F02AtanReduced = N3.frac (122218864070000000000) (1014746201765862359261) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1014746201765862359261 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1014746201765862359260 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (122218864070000000000 : Int) * 8 < (1 : Int) * 1014746201765862359261 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36995289205862359260 rfl
  have hBridge13 : q11EdgeS004G002082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS004G002082F02AtanIndex]
theorem q11EdgeS004G002082F02AtanRatio_exact : (q11EdgeS004G002082F02AtanReduced - (q11EdgeS004G002082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G002082F02AtanReduced * ((q11EdgeS004G002082F02AtanIndex : Rat) / 4)) = q11EdgeS004G002082F02AtanRatio := by
  have hBridge1 : q11EdgeS004G002082F02AtanReduced = N3.frac (122218864070000000000) (1014746201765862359261) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS004G002082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS004G002082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS004G002082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G002082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1014746201765862359261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1014746201765862359261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((122218864070000000000 : Int) * 1 - (0 : Int) * 1014746201765862359261) * (1014746201765862359261 : Int) = (122218864070000000000 : Int) * 1014746201765862359261 * 1 := rfl
  have hBridge16 : (q11EdgeS004G002082F02AtanReduced - ((q11EdgeS004G002082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (122218864070000000000) (1014746201765862359261) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1014746201765862359261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (122218864070000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1014746201765862359261 * 1 := rfl
  have hBridge22 : (q11EdgeS004G002082F02AtanReduced * ((q11EdgeS004G002082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G002082F02AtanReduced * ((q11EdgeS004G002082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1014746201765862359261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1014746201765862359261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (122218864070000000000 : Int) * 1 * (1014746201765862359261 : Int) = (122218864070000000000 : Int) * 1014746201765862359261 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G002082F02AtanReduced - ((q11EdgeS004G002082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G002082F02AtanReduced * ((q11EdgeS004G002082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (122218864070000000000) (1014746201765862359261) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G002082F02AtanRatio = N3.frac (122218864070000000000) (1014746201765862359261) := rfl
  have hInt35 : (1014746201765862359261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1014746201765862359261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (122218864070000000000 : Int) * 1014746201765862359261 = (122218864070000000000 : Int) * 1014746201765862359261 := rfl
  have hBridge38 : ((q11EdgeS004G002082F02AtanReduced - ((q11EdgeS004G002082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G002082F02AtanReduced * ((q11EdgeS004G002082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G002082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G002082F02AtanDown_exact : rdn q11EdgeS004G002082F02AtanRatio = q11EdgeS004G002082F02AtanDown := by
  have hBridge1 : q11EdgeS004G002082F02AtanRatio = N3.frac (122218864070000000000) (1014746201765862359261) := rfl
  have hInt2 : 0 < (1014746201765862359261 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (132428248506 : Int) * 1014746201765862359261 ≤ (122218864070000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 570143868712841485934 rfl
  have hInt4 : (122218864070000000000 : Int) * 1099511627776 < ((132428248506 : Int)+1) * 1014746201765862359261 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 444602333053020873326 rfl
  have hBridge5 : (rdn q11EdgeS004G002082F02AtanRatio) = N3.frac (132428248506) 1099511627776 := root129_rdn_cert (132428248506 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G002082F02AtanDown = N3.frac (66214124253) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (132428248506 : Int) * 549755813888 = (66214124253 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G002082F02AtanRatio) = q11EdgeS004G002082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G002082F02AtanUp_exact : rup q11EdgeS004G002082F02AtanRatio = q11EdgeS004G002082F02AtanUp := by
  have hBridge1 : q11EdgeS004G002082F02AtanRatio = N3.frac (122218864070000000000) (1014746201765862359261) := rfl
  have hInt2 : 0 < (1014746201765862359261 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((132428248507 : Int)-1) * 1014746201765862359261 < (122218864070000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 570143868712841485933 rfl
  have hInt4 : (122218864070000000000 : Int) * 1099511627776 ≤ (132428248507 : Int) * 1014746201765862359261 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 444602333053020873327 rfl
  have hBridge5 : (rup q11EdgeS004G002082F02AtanRatio) = N3.frac (132428248507) 1099511627776 := root129_rup_cert (132428248507 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G002082F02AtanUp = N3.frac (132428248507) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (132428248507 : Int) * 1099511627776 = (132428248507 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G002082F02AtanRatio) = q11EdgeS004G002082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G002082F02AtanH0 : Rat := ((966211266595542608298628445757260851855374455403208461912934134499499816679456817707727790622656183738470056931807645093 : Rat) / (385 * 2 ^ 390))
def q11EdgeS004G002082F02AtanH1 : Rat := ((3184651051774369255208743932582421829325022934108846618287616401764193389886129080035988067479049 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS004G002082F02AtanH2 : Rat := ((2103957056287781737261356186652253276847251481502617169631650298683494293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS004G002082F02AtanH3 : Rat := ((993580165581224049586808943921166084684629281975 : Rat) / (77 * 2 ^ 156))
def q11EdgeS004G002082F02AtanH4 : Rat := ((3285087211684904725169903 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G002082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G002082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G002082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G002082F02AtanP1 : Rat := ((4384310250591722808009 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G002082F02AtanP2 : Rat := ((19222176373443655244975417466018055874544081 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G002082F02AtanP3 : Rat := ((84275984912771045667750319692993763867005555763110531831970344729 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G002082F02AtanP4 : Rat := ((369492064531775473864644823138601805730837815698262486476410256803243043592259612134561 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G002082F02AtanP5 : Rat := ((1619967846038961542725154227897513293469239613542672387398151771667758574556644407714687623699833645276499049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G002082F02AtanP6 : Rat := ((7102441633017612913868172326281594367917560187641201505853215732995795744782089595096428835296765197488563966975136706491098083441 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G002082F02AtanH6_exact : hsum (-q11EdgeS004G002082F02AtanDown ^ 2) 6 0 = q11EdgeS004G002082F02AtanH6 := by
  have hBridge1 : q11EdgeS004G002082F02AtanDown = N3.frac (66214124253) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66214124253 : Int) * (66214124253 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4384310250591722808009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G002082F02AtanDown * q11EdgeS004G002082F02AtanDown) = N3.frac (4384310250591722808009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F02AtanDown ^ 2) = (q11EdgeS004G002082F02AtanDown * q11EdgeS004G002082F02AtanDown) := pow_two q11EdgeS004G002082F02AtanDown
  have hBridge8 : (q11EdgeS004G002082F02AtanDown ^ 2) = N3.frac (4384310250591722808009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082F02AtanDown ^ 2)) = N3.frac (-4384310250591722808009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4384310250591722808009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G002082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G002082F02AtanH5_exact : hsum (-q11EdgeS004G002082F02AtanDown ^ 2) 5 1 = q11EdgeS004G002082F02AtanH5 := by
  have hBridge1 : q11EdgeS004G002082F02AtanDown = N3.frac (66214124253) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66214124253 : Int) * (66214124253 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4384310250591722808009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G002082F02AtanDown * q11EdgeS004G002082F02AtanDown) = N3.frac (4384310250591722808009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F02AtanDown ^ 2) = (q11EdgeS004G002082F02AtanDown * q11EdgeS004G002082F02AtanDown) := pow_two q11EdgeS004G002082F02AtanDown
  have hBridge8 : (q11EdgeS004G002082F02AtanDown ^ 2) = N3.frac (4384310250591722808009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082F02AtanDown ^ 2)) = N3.frac (-4384310250591722808009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4384310250591722808009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4384310250591722808009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G002082F02AtanDown ^ 2)) * q11EdgeS004G002082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G002082F02AtanDown ^ 2)) * q11EdgeS004G002082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G002082F02AtanDown ^ 2)) * q11EdgeS004G002082F02AtanH6)) = q11EdgeS004G002082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082F02AtanDown ^ 2) 5 0 q11EdgeS004G002082F02AtanH6 q11EdgeS004G002082F02AtanH5 q11EdgeS004G002082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1d1529c9b3631dba : q11EdgeS004G002082F02AtanH4 = N3.frac (3285087211684904725169903) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G002082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F02AtanH4_exact : hsum (-q11EdgeS004G002082F02AtanDown ^ 2) 4 2 = q11EdgeS004G002082F02AtanH4 := by
  have hBridge1 : q11EdgeS004G002082F02AtanDown = N3.frac (66214124253) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66214124253 : Int) * (66214124253 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4384310250591722808009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G002082F02AtanDown * q11EdgeS004G002082F02AtanDown) = N3.frac (4384310250591722808009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F02AtanDown ^ 2) = (q11EdgeS004G002082F02AtanDown * q11EdgeS004G002082F02AtanDown) := pow_two q11EdgeS004G002082F02AtanDown
  have hBridge8 : (q11EdgeS004G002082F02AtanDown ^ 2) = N3.frac (4384310250591722808009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082F02AtanDown ^ 2)) = N3.frac (-4384310250591722808009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4384310250591722808009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082F02AtanH4 = N3.frac (3285087211684904725169903) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1d1529c9b3631dba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4384310250591722808009 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-4384310250591722808009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G002082F02AtanDown ^ 2)) * q11EdgeS004G002082F02AtanH5) = N3.frac (-4384310250591722808009) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-4384310250591722808009 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3285087211684904725169903 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G002082F02AtanDown ^ 2)) * q11EdgeS004G002082F02AtanH5)) = N3.frac (3285087211684904725169903) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3285087211684904725169903 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3285087211684904725169903 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G002082F02AtanDown ^ 2)) * q11EdgeS004G002082F02AtanH5)) = q11EdgeS004G002082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082F02AtanDown ^ 2) 4 1 q11EdgeS004G002082F02AtanH5 q11EdgeS004G002082F02AtanH4 q11EdgeS004G002082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_37ed9e21360f5a97 : q11EdgeS004G002082F02AtanH3 = N3.frac (993580165581224049586808943921166084684629281975) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G002082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F02AtanH3_exact : hsum (-q11EdgeS004G002082F02AtanDown ^ 2) 3 3 = q11EdgeS004G002082F02AtanH3 := by
  have hBridge1 : q11EdgeS004G002082F02AtanDown = N3.frac (66214124253) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66214124253 : Int) * (66214124253 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4384310250591722808009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G002082F02AtanDown * q11EdgeS004G002082F02AtanDown) = N3.frac (4384310250591722808009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F02AtanDown ^ 2) = (q11EdgeS004G002082F02AtanDown * q11EdgeS004G002082F02AtanDown) := pow_two q11EdgeS004G002082F02AtanDown
  have hBridge8 : (q11EdgeS004G002082F02AtanDown ^ 2) = N3.frac (4384310250591722808009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082F02AtanDown ^ 2)) = N3.frac (-4384310250591722808009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4384310250591722808009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082F02AtanH3 = N3.frac (993580165581224049586808943921166084684629281975) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_37ed9e21360f5a97
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082F02AtanH4 = N3.frac (3285087211684904725169903) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1d1529c9b3631dba
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4384310250591722808009 : Int) * (3285087211684904725169903 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-1600315726253100954032054081611213046974905903 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082F02AtanDown ^ 2)) * q11EdgeS004G002082F02AtanH4) = N3.frac (-1600315726253100954032054081611213046974905903) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-1600315726253100954032054081611213046974905903 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (993580165581224049586808943921166084684629281975 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G002082F02AtanDown ^ 2)) * q11EdgeS004G002082F02AtanH4)) = N3.frac (993580165581224049586808943921166084684629281975) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (993580165581224049586808943921166084684629281975 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (993580165581224049586808943921166084684629281975 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G002082F02AtanDown ^ 2)) * q11EdgeS004G002082F02AtanH4)) = q11EdgeS004G002082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082F02AtanDown ^ 2) 3 2 q11EdgeS004G002082F02AtanH4 q11EdgeS004G002082F02AtanH3 q11EdgeS004G002082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0e6a63560e91ee96 : q11EdgeS004G002082F02AtanH2 = N3.frac (2103957056287781737261356186652253276847251481502617169631650298683494293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G002082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F02AtanH2_exact : hsum (-q11EdgeS004G002082F02AtanDown ^ 2) 2 4 = q11EdgeS004G002082F02AtanH2 := by
  have hBridge1 : q11EdgeS004G002082F02AtanDown = N3.frac (66214124253) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66214124253 : Int) * (66214124253 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4384310250591722808009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G002082F02AtanDown * q11EdgeS004G002082F02AtanDown) = N3.frac (4384310250591722808009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F02AtanDown ^ 2) = (q11EdgeS004G002082F02AtanDown * q11EdgeS004G002082F02AtanDown) := pow_two q11EdgeS004G002082F02AtanDown
  have hBridge8 : (q11EdgeS004G002082F02AtanDown ^ 2) = N3.frac (4384310250591722808009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082F02AtanDown ^ 2)) = N3.frac (-4384310250591722808009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4384310250591722808009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082F02AtanH2 = N3.frac (2103957056287781737261356186652253276847251481502617169631650298683494293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0e6a63560e91ee96
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082F02AtanH3 = N3.frac (993580165581224049586808943921166084684629281975) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_37ed9e21360f5a97
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4384310250591722808009 : Int) * (993580165581224049586808943921166084684629281975 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-4356163704742381853709723785814112501538016385172377871681432449337775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082F02AtanDown ^ 2)) * q11EdgeS004G002082F02AtanH3) = N3.frac (-4356163704742381853709723785814112501538016385172377871681432449337775) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-4356163704742381853709723785814112501538016385172377871681432449337775 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2103957056287781737261356186652253276847251481502617169631650298683494293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G002082F02AtanDown ^ 2)) * q11EdgeS004G002082F02AtanH3)) = N3.frac (2103957056287781737261356186652253276847251481502617169631650298683494293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2103957056287781737261356186652253276847251481502617169631650298683494293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2103957056287781737261356186652253276847251481502617169631650298683494293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G002082F02AtanDown ^ 2)) * q11EdgeS004G002082F02AtanH3)) = q11EdgeS004G002082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082F02AtanDown ^ 2) 2 3 q11EdgeS004G002082F02AtanH3 q11EdgeS004G002082F02AtanH2 q11EdgeS004G002082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_59d2fde4f1b1d15e : q11EdgeS004G002082F02AtanH1 = N3.frac (3184651051774369255208743932582421829325022934108846618287616401764193389886129080035988067479049) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G002082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F02AtanH1_exact : hsum (-q11EdgeS004G002082F02AtanDown ^ 2) 1 5 = q11EdgeS004G002082F02AtanH1 := by
  have hBridge1 : q11EdgeS004G002082F02AtanDown = N3.frac (66214124253) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66214124253 : Int) * (66214124253 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4384310250591722808009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G002082F02AtanDown * q11EdgeS004G002082F02AtanDown) = N3.frac (4384310250591722808009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F02AtanDown ^ 2) = (q11EdgeS004G002082F02AtanDown * q11EdgeS004G002082F02AtanDown) := pow_two q11EdgeS004G002082F02AtanDown
  have hBridge8 : (q11EdgeS004G002082F02AtanDown ^ 2) = N3.frac (4384310250591722808009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082F02AtanDown ^ 2)) = N3.frac (-4384310250591722808009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4384310250591722808009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082F02AtanH1 = N3.frac (3184651051774369255208743932582421829325022934108846618287616401764193389886129080035988067479049) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_59d2fde4f1b1d15e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082F02AtanH2 = N3.frac (2103957056287781737261356186652253276847251481502617169631650298683494293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0e6a63560e91ee96
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4384310250591722808009 : Int) * (2103957056287781737261356186652253276847251481502617169631650298683494293 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-9224400488687307797714726737210385175566887988862737171850547083230581529554124048994086192637 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082F02AtanDown ^ 2)) * q11EdgeS004G002082F02AtanH2) = N3.frac (-9224400488687307797714726737210385175566887988862737171850547083230581529554124048994086192637) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-9224400488687307797714726737210385175566887988862737171850547083230581529554124048994086192637 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3184651051774369255208743932582421829325022934108846618287616401764193389886129080035988067479049 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G002082F02AtanDown ^ 2)) * q11EdgeS004G002082F02AtanH2)) = N3.frac (3184651051774369255208743932582421829325022934108846618287616401764193389886129080035988067479049) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3184651051774369255208743932582421829325022934108846618287616401764193389886129080035988067479049 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3184651051774369255208743932582421829325022934108846618287616401764193389886129080035988067479049 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G002082F02AtanDown ^ 2)) * q11EdgeS004G002082F02AtanH2)) = q11EdgeS004G002082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082F02AtanDown ^ 2) 1 4 q11EdgeS004G002082F02AtanH2 q11EdgeS004G002082F02AtanH1 q11EdgeS004G002082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5290812ce53b0353 : q11EdgeS004G002082F02AtanH0 = N3.frac (966211266595542608298628445757260851855374455403208461912934134499499816679456817707727790622656183738470056931807645093) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G002082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F02AtanH0_exact : hsum (-q11EdgeS004G002082F02AtanDown ^ 2) 0 6 = q11EdgeS004G002082F02AtanH0 := by
  have hBridge1 : q11EdgeS004G002082F02AtanDown = N3.frac (66214124253) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66214124253 : Int) * (66214124253 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4384310250591722808009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G002082F02AtanDown * q11EdgeS004G002082F02AtanDown) = N3.frac (4384310250591722808009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F02AtanDown ^ 2) = (q11EdgeS004G002082F02AtanDown * q11EdgeS004G002082F02AtanDown) := pow_two q11EdgeS004G002082F02AtanDown
  have hBridge8 : (q11EdgeS004G002082F02AtanDown ^ 2) = N3.frac (4384310250591722808009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082F02AtanDown ^ 2)) = N3.frac (-4384310250591722808009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4384310250591722808009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082F02AtanH0 = N3.frac (966211266595542608298628445757260851855374455403208461912934134499499816679456817707727790622656183738470056931807645093) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5290812ce53b0353
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082F02AtanH1 = N3.frac (3184651051774369255208743932582421829325022934108846618287616401764193389886129080035988067479049) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_59d2fde4f1b1d15e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4384310250591722808009 : Int) * (3184651051774369255208743932582421829325022934108846618287616401764193389886129080035988067479049 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-4654166083617359491927102310277792301790320221060143985311814981114767770234451757519729897708137651005256749352301147 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082F02AtanDown ^ 2)) * q11EdgeS004G002082F02AtanH1) = N3.frac (-4654166083617359491927102310277792301790320221060143985311814981114767770234451757519729897708137651005256749352301147) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-4654166083617359491927102310277792301790320221060143985311814981114767770234451757519729897708137651005256749352301147 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (966211266595542608298628445757260851855374455403208461912934134499499816679456817707727790622656183738470056931807645093 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G002082F02AtanDown ^ 2)) * q11EdgeS004G002082F02AtanH1)) = N3.frac (966211266595542608298628445757260851855374455403208461912934134499499816679456817707727790622656183738470056931807645093) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (966211266595542608298628445757260851855374455403208461912934134499499816679456817707727790622656183738470056931807645093 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (966211266595542608298628445757260851855374455403208461912934134499499816679456817707727790622656183738470056931807645093 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G002082F02AtanDown ^ 2)) * q11EdgeS004G002082F02AtanH1)) = q11EdgeS004G002082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082F02AtanDown ^ 2) 0 5 q11EdgeS004G002082F02AtanH1 q11EdgeS004G002082F02AtanH0 q11EdgeS004G002082F02AtanH1_exact hBridge33
theorem q11EdgeS004G002082F02AtanP0_exact : (q11EdgeS004G002082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G002082F02AtanP0 := by
  have hBridge1 : q11EdgeS004G002082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G002082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e9ac61cd01ca1aea : q11EdgeS004G002082F02AtanP1 = N3.frac (4384310250591722808009) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G002082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F02AtanP1_exact : (q11EdgeS004G002082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G002082F02AtanP1 := by
  have hBridge1 : q11EdgeS004G002082F02AtanP1 = N3.frac (4384310250591722808009) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e9ac61cd01ca1aea
  have hBridge2 : q11EdgeS004G002082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G002082F02AtanDown = N3.frac (66214124253) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66214124253 : Int) * (66214124253 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4384310250591722808009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G002082F02AtanDown * q11EdgeS004G002082F02AtanDown) = N3.frac (4384310250591722808009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F02AtanDown ^ 2) = (q11EdgeS004G002082F02AtanDown * q11EdgeS004G002082F02AtanDown) := pow_two q11EdgeS004G002082F02AtanDown
  have hBridge10 : (q11EdgeS004G002082F02AtanDown ^ 2) = N3.frac (4384310250591722808009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4384310250591722808009 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4384310250591722808009 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082F02AtanP0 * (q11EdgeS004G002082F02AtanDown ^ 2)) = N3.frac (4384310250591722808009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4384310250591722808009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (4384310250591722808009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082F02AtanP0 * (q11EdgeS004G002082F02AtanDown ^ 2)) = q11EdgeS004G002082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F02AtanDown ^ 2) 0 q11EdgeS004G002082F02AtanP0 q11EdgeS004G002082F02AtanP1 q11EdgeS004G002082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5807cff712766635 : q11EdgeS004G002082F02AtanP2 = N3.frac (19222176373443655244975417466018055874544081) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G002082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F02AtanP2_exact : (q11EdgeS004G002082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G002082F02AtanP2 := by
  have hBridge1 : q11EdgeS004G002082F02AtanP2 = N3.frac (19222176373443655244975417466018055874544081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5807cff712766635
  have hBridge2 : q11EdgeS004G002082F02AtanP1 = N3.frac (4384310250591722808009) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e9ac61cd01ca1aea
  have hBridge3 : q11EdgeS004G002082F02AtanDown = N3.frac (66214124253) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66214124253 : Int) * (66214124253 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4384310250591722808009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G002082F02AtanDown * q11EdgeS004G002082F02AtanDown) = N3.frac (4384310250591722808009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F02AtanDown ^ 2) = (q11EdgeS004G002082F02AtanDown * q11EdgeS004G002082F02AtanDown) := pow_two q11EdgeS004G002082F02AtanDown
  have hBridge10 : (q11EdgeS004G002082F02AtanDown ^ 2) = N3.frac (4384310250591722808009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4384310250591722808009 : Int) * (4384310250591722808009 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (19222176373443655244975417466018055874544081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082F02AtanP1 * (q11EdgeS004G002082F02AtanDown ^ 2)) = N3.frac (19222176373443655244975417466018055874544081) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19222176373443655244975417466018055874544081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (19222176373443655244975417466018055874544081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082F02AtanP1 * (q11EdgeS004G002082F02AtanDown ^ 2)) = q11EdgeS004G002082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F02AtanDown ^ 2) 1 q11EdgeS004G002082F02AtanP1 q11EdgeS004G002082F02AtanP2 q11EdgeS004G002082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c8391551a85b4b4b : q11EdgeS004G002082F02AtanP3 = N3.frac (84275984912771045667750319692993763867005555763110531831970344729) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G002082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F02AtanP3_exact : (q11EdgeS004G002082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G002082F02AtanP3 := by
  have hBridge1 : q11EdgeS004G002082F02AtanP3 = N3.frac (84275984912771045667750319692993763867005555763110531831970344729) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c8391551a85b4b4b
  have hBridge2 : q11EdgeS004G002082F02AtanP2 = N3.frac (19222176373443655244975417466018055874544081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5807cff712766635
  have hBridge3 : q11EdgeS004G002082F02AtanDown = N3.frac (66214124253) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66214124253 : Int) * (66214124253 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4384310250591722808009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G002082F02AtanDown * q11EdgeS004G002082F02AtanDown) = N3.frac (4384310250591722808009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F02AtanDown ^ 2) = (q11EdgeS004G002082F02AtanDown * q11EdgeS004G002082F02AtanDown) := pow_two q11EdgeS004G002082F02AtanDown
  have hBridge10 : (q11EdgeS004G002082F02AtanDown ^ 2) = N3.frac (4384310250591722808009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19222176373443655244975417466018055874544081 : Int) * (4384310250591722808009 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (84275984912771045667750319692993763867005555763110531831970344729 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082F02AtanP2 * (q11EdgeS004G002082F02AtanDown ^ 2)) = N3.frac (84275984912771045667750319692993763867005555763110531831970344729) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (84275984912771045667750319692993763867005555763110531831970344729 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (84275984912771045667750319692993763867005555763110531831970344729 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082F02AtanP2 * (q11EdgeS004G002082F02AtanDown ^ 2)) = q11EdgeS004G002082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F02AtanDown ^ 2) 2 q11EdgeS004G002082F02AtanP2 q11EdgeS004G002082F02AtanP3 q11EdgeS004G002082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_da23ec64197f01fb : q11EdgeS004G002082F02AtanP4 = N3.frac (369492064531775473864644823138601805730837815698262486476410256803243043592259612134561) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G002082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F02AtanP4_exact : (q11EdgeS004G002082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G002082F02AtanP4 := by
  have hBridge1 : q11EdgeS004G002082F02AtanP4 = N3.frac (369492064531775473864644823138601805730837815698262486476410256803243043592259612134561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_da23ec64197f01fb
  have hBridge2 : q11EdgeS004G002082F02AtanP3 = N3.frac (84275984912771045667750319692993763867005555763110531831970344729) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c8391551a85b4b4b
  have hBridge3 : q11EdgeS004G002082F02AtanDown = N3.frac (66214124253) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66214124253 : Int) * (66214124253 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4384310250591722808009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G002082F02AtanDown * q11EdgeS004G002082F02AtanDown) = N3.frac (4384310250591722808009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F02AtanDown ^ 2) = (q11EdgeS004G002082F02AtanDown * q11EdgeS004G002082F02AtanDown) := pow_two q11EdgeS004G002082F02AtanDown
  have hBridge10 : (q11EdgeS004G002082F02AtanDown ^ 2) = N3.frac (4384310250591722808009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (84275984912771045667750319692993763867005555763110531831970344729 : Int) * (4384310250591722808009 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (369492064531775473864644823138601805730837815698262486476410256803243043592259612134561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082F02AtanP3 * (q11EdgeS004G002082F02AtanDown ^ 2)) = N3.frac (369492064531775473864644823138601805730837815698262486476410256803243043592259612134561) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (369492064531775473864644823138601805730837815698262486476410256803243043592259612134561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (369492064531775473864644823138601805730837815698262486476410256803243043592259612134561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082F02AtanP3 * (q11EdgeS004G002082F02AtanDown ^ 2)) = q11EdgeS004G002082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F02AtanDown ^ 2) 3 q11EdgeS004G002082F02AtanP3 q11EdgeS004G002082F02AtanP4 q11EdgeS004G002082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9dbad2a959c4eece : q11EdgeS004G002082F02AtanP5 = N3.frac (1619967846038961542725154227897513293469239613542672387398151771667758574556644407714687623699833645276499049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G002082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F02AtanP5_exact : (q11EdgeS004G002082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G002082F02AtanP5 := by
  have hBridge1 : q11EdgeS004G002082F02AtanP5 = N3.frac (1619967846038961542725154227897513293469239613542672387398151771667758574556644407714687623699833645276499049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9dbad2a959c4eece
  have hBridge2 : q11EdgeS004G002082F02AtanP4 = N3.frac (369492064531775473864644823138601805730837815698262486476410256803243043592259612134561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_da23ec64197f01fb
  have hBridge3 : q11EdgeS004G002082F02AtanDown = N3.frac (66214124253) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66214124253 : Int) * (66214124253 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4384310250591722808009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G002082F02AtanDown * q11EdgeS004G002082F02AtanDown) = N3.frac (4384310250591722808009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F02AtanDown ^ 2) = (q11EdgeS004G002082F02AtanDown * q11EdgeS004G002082F02AtanDown) := pow_two q11EdgeS004G002082F02AtanDown
  have hBridge10 : (q11EdgeS004G002082F02AtanDown ^ 2) = N3.frac (4384310250591722808009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (369492064531775473864644823138601805730837815698262486476410256803243043592259612134561 : Int) * (4384310250591722808009 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1619967846038961542725154227897513293469239613542672387398151771667758574556644407714687623699833645276499049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082F02AtanP4 * (q11EdgeS004G002082F02AtanDown ^ 2)) = N3.frac (1619967846038961542725154227897513293469239613542672387398151771667758574556644407714687623699833645276499049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1619967846038961542725154227897513293469239613542672387398151771667758574556644407714687623699833645276499049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1619967846038961542725154227897513293469239613542672387398151771667758574556644407714687623699833645276499049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082F02AtanP4 * (q11EdgeS004G002082F02AtanDown ^ 2)) = q11EdgeS004G002082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F02AtanDown ^ 2) 4 q11EdgeS004G002082F02AtanP4 q11EdgeS004G002082F02AtanP5 q11EdgeS004G002082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b1bb3672acb3daf5 : q11EdgeS004G002082F02AtanP6 = N3.frac (7102441633017612913868172326281594367917560187641201505853215732995795744782089595096428835296765197488563966975136706491098083441) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G002082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F02AtanP6_exact : (q11EdgeS004G002082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G002082F02AtanP6 := by
  have hBridge1 : q11EdgeS004G002082F02AtanP6 = N3.frac (7102441633017612913868172326281594367917560187641201505853215732995795744782089595096428835296765197488563966975136706491098083441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b1bb3672acb3daf5
  have hBridge2 : q11EdgeS004G002082F02AtanP5 = N3.frac (1619967846038961542725154227897513293469239613542672387398151771667758574556644407714687623699833645276499049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9dbad2a959c4eece
  have hBridge3 : q11EdgeS004G002082F02AtanDown = N3.frac (66214124253) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66214124253 : Int) * (66214124253 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4384310250591722808009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G002082F02AtanDown * q11EdgeS004G002082F02AtanDown) = N3.frac (4384310250591722808009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F02AtanDown ^ 2) = (q11EdgeS004G002082F02AtanDown * q11EdgeS004G002082F02AtanDown) := pow_two q11EdgeS004G002082F02AtanDown
  have hBridge10 : (q11EdgeS004G002082F02AtanDown ^ 2) = N3.frac (4384310250591722808009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1619967846038961542725154227897513293469239613542672387398151771667758574556644407714687623699833645276499049 : Int) * (4384310250591722808009 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (7102441633017612913868172326281594367917560187641201505853215732995795744782089595096428835296765197488563966975136706491098083441 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082F02AtanP5 * (q11EdgeS004G002082F02AtanDown ^ 2)) = N3.frac (7102441633017612913868172326281594367917560187641201505853215732995795744782089595096428835296765197488563966975136706491098083441) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7102441633017612913868172326281594367917560187641201505853215732995795744782089595096428835296765197488563966975136706491098083441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (7102441633017612913868172326281594367917560187641201505853215732995795744782089595096428835296765197488563966975136706491098083441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082F02AtanP5 * (q11EdgeS004G002082F02AtanDown ^ 2)) = q11EdgeS004G002082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F02AtanDown ^ 2) 5 q11EdgeS004G002082F02AtanP5 q11EdgeS004G002082F02AtanP6 q11EdgeS004G002082F02AtanP5_exact hBridge19
def q11EdgeS004G002082F02AtanSeries : QI := ⟨((251365546584047438278233851349737669161470083195884755537302960899338999740068700895600730107122399842700270471235050478153826411716392363720048408029962483 : Rat) / (5005 * 2 ^ 507)), ((251365546586316824851403742058215020086764271404174364667357996112187150878136168576444287611879928237732364224744874258800985675250811720063694180020248333 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS004G002082F02AtanShifted : QI := ⟨((251365546584047438278233851349737669161470083195884755537302960899338999740068700895600730107122399842700270471235050478153826411716392363720048408029962483 : Rat) / (5005 * 2 ^ 507)), ((251365546586316824851403742058215020086764271404174364667357996112187150878136168576444287611879928237732364224744874258800985675250811720063694180020248333 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS004G002082F02AtanPositive : QI := ⟨((58034827959595965590376888201276513934853438396867745107206004276553822834127622388523985596866472998223527398119074699647446790718925850424278217977830873079640488639719 : Rat) / (95462799072265625 * 2 ^ 507)), ((58034827959639250704353466255775000884074485558831546962950087357126586206009876924029835306976202420396725802683897086900881534411930835772033087213023476019788307006233 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS004G002082F02AtanValue : QI := ⟨((199414427061 : Rat) / 137438953472), ((797657708245 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_3a98ca4c2e80311b : q11EdgeS004G002082F02AtanSeries.lo = N3.frac (251365546584047438278233851349737669161470083195884755537302960899338999740068700895600730107122399842700270471235050478153826411716392363720048408029962483) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G002082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e60cf2788896201a : q11EdgeS004G002082F02AtanSeries.hi = N3.frac (251365546586316824851403742058215020086764271404174364667357996112187150878136168576444287611879928237732364224744874258800985675250811720063694180020248333) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G002082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F02AtanSeries_exact : atser q11EdgeS004G002082F02AtanRatio = q11EdgeS004G002082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G002082F02AtanRatio q11EdgeS004G002082F02AtanDown q11EdgeS004G002082F02AtanUp q11EdgeS004G002082F02AtanH0 q11EdgeS004G002082F02AtanP6 q11EdgeS004G002082F02AtanSeries
    q11EdgeS004G002082F02AtanDown_exact q11EdgeS004G002082F02AtanUp_exact q11EdgeS004G002082F02AtanH0_exact q11EdgeS004G002082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082F02AtanDown = N3.frac (66214124253) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G002082F02AtanUp = N3.frac (132428248507) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G002082F02AtanH0 = N3.frac (966211266595542608298628445757260851855374455403208461912934134499499816679456817707727790622656183738470056931807645093) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5290812ce53b0353
  have hBridge7 : q11EdgeS004G002082F02AtanP6 = N3.frac (7102441633017612913868172326281594367917560187641201505853215732995795744782089595096428835296765197488563966975136706491098083441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b1bb3672acb3daf5
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (66214124253 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66214124253 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G002082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (66214124253 : Int) * (966211266595542608298628445757260851855374455403208461912934134499499816679456817707727790622656183738470056931807645093 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (63976832861005766561841092836851540721684389775910252311964038849554894827964275600247458566589724786957854405802695360083227740529 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G002082F02AtanDown * q11EdgeS004G002082F02AtanH0) = N3.frac (63976832861005766561841092836851540721684389775910252311964038849554894827964275600247458566589724786957854405802695360083227740529) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (66214124253 : Int) * (7102441633017612913868172326281594367917560187641201505853215732995795744782089595096428835296765197488563966975136706491098083441 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (470281952788308448816324549274425546944238327125080511490775533324198091371609956858693398416912082915473858055830290445262760135372535794573 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G002082F02AtanDown * q11EdgeS004G002082F02AtanP6) = N3.frac (470281952788308448816324549274425546944238327125080511490775533324198091371609956858693398416912082915473858055830290445262760135372535794573) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (470281952788308448816324549274425546944238327125080511490775533324198091371609956858693398416912082915473858055830290445262760135372535794573 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (470281952788308448816324549274425546944238327125080511490775533324198091371609956858693398416912082915473858055830290445262760135372535794573 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G002082F02AtanDown * q11EdgeS004G002082F02AtanP6) / (13 : Rat)) = N3.frac (470281952788308448816324549274425546944238327125080511490775533324198091371609956858693398416912082915473858055830290445262760135372535794573) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((63976832861005766561841092836851540721684389775910252311964038849554894827964275600247458566589724786957854405802695360083227740529 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (470281952788308448816324549274425546944238327125080511490775533324198091371609956858693398416912082915473858055830290445262760135372535794573 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (251365546584047438278233851349737669161470083195884755537302960899338999740068700895600730107122399842700270471235050478153826411716392363720048408029962483 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G002082F02AtanDown * q11EdgeS004G002082F02AtanH0) - ((q11EdgeS004G002082F02AtanDown * q11EdgeS004G002082F02AtanP6) / (13 : Rat))) = N3.frac (251365546584047438278233851349737669161470083195884755537302960899338999740068700895600730107122399842700270471235050478153826411716392363720048408029962483) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((63976832861005766561841092836851540721684389775910252311964038849554894827964275600247458566589724786957854405802695360083227740529 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (470281952788308448816324549274425546944238327125080511490775533324198091371609956858693398416912082915473858055830290445262760135372535794573 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (251365546584409555381880848855326239064411390867031819049189272893186896900728333425956869773903593759481292775079965348856815735359244689024285260591783693 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G002082F02AtanDown * q11EdgeS004G002082F02AtanH0) + ((q11EdgeS004G002082F02AtanDown * q11EdgeS004G002082F02AtanP6) / (13 : Rat))) = N3.frac (251365546584409555381880848855326239064411390867031819049189272893186896900728333425956869773903593759481292775079965348856815735359244689024285260591783693) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((132428248507 : Int) * 549755813888 - (66214124253 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G002082F02AtanUp - q11EdgeS004G002082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((251365546584409555381880848855326239064411390867031819049189272893186896900728333425956869773903593759481292775079965348856815735359244689024285260591783693 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (251365546586316824851403742058215020086764271404174364667357996112187150878136168576444287611879928237732364224744874258800985675250811720063694180020248333 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G002082F02AtanDown * q11EdgeS004G002082F02AtanH0) + ((q11EdgeS004G002082F02AtanDown * q11EdgeS004G002082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G002082F02AtanUp - q11EdgeS004G002082F02AtanDown)) = N3.frac (251365546586316824851403742058215020086764271404174364667357996112187150878136168576444287611879928237732364224744874258800985675250811720063694180020248333) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G002082F02AtanSeries.lo = N3.frac (251365546584047438278233851349737669161470083195884755537302960899338999740068700895600730107122399842700270471235050478153826411716392363720048408029962483) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3a98ca4c2e80311b
  have hBridge52 : q11EdgeS004G002082F02AtanSeries.hi = N3.frac (251365546586316824851403742058215020086764271404174364667357996112187150878136168576444287611879928237732364224744874258800985675250811720063694180020248333) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e60cf2788896201a
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (251365546584047438278233851349737669161470083195884755537302960899338999740068700895600730107122399842700270471235050478153826411716392363720048408029962483 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (251365546584047438278233851349737669161470083195884755537302960899338999740068700895600730107122399842700270471235050478153826411716392363720048408029962483 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G002082F02AtanDown * q11EdgeS004G002082F02AtanH0) - ((q11EdgeS004G002082F02AtanDown * q11EdgeS004G002082F02AtanP6) / (13 : Rat))) = q11EdgeS004G002082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (251365546586316824851403742058215020086764271404174364667357996112187150878136168576444287611879928237732364224744874258800985675250811720063694180020248333 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (251365546586316824851403742058215020086764271404174364667357996112187150878136168576444287611879928237732364224744874258800985675250811720063694180020248333 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G002082F02AtanDown * q11EdgeS004G002082F02AtanH0) + ((q11EdgeS004G002082F02AtanDown * q11EdgeS004G002082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G002082F02AtanUp - q11EdgeS004G002082F02AtanDown)) = q11EdgeS004G002082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_294811a62562bace : q11EdgeS004G002082F02AtanShifted.lo = N3.frac (251365546584047438278233851349737669161470083195884755537302960899338999740068700895600730107122399842700270471235050478153826411716392363720048408029962483) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G002082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d8a2fa14158469bd : q11EdgeS004G002082F02AtanShifted.hi = N3.frac (251365546586316824851403742058215020086764271404174364667357996112187150878136168576444287611879928237732364224744874258800985675250811720063694180020248333) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G002082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F02AtanShifted_exact : atanS q11EdgeS004G002082F02AtanReduced = q11EdgeS004G002082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G002082F02AtanReduced q11EdgeS004G002082F02AtanRatio q11EdgeS004G002082F02AtanIndex q11EdgeS004G002082F02AtanSeries q11EdgeS004G002082F02AtanShifted
    q11EdgeS004G002082F02AtanIndex_exact q11EdgeS004G002082F02AtanRatio_exact q11EdgeS004G002082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082F02AtanSeries.lo = N3.frac (251365546584047438278233851349737669161470083195884755537302960899338999740068700895600730107122399842700270471235050478153826411716392363720048408029962483) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3a98ca4c2e80311b
  have hBridge5 : q11EdgeS004G002082F02AtanSeries.hi = N3.frac (251365546586316824851403742058215020086764271404174364667357996112187150878136168576444287611879928237732364224744874258800985675250811720063694180020248333) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e60cf2788896201a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (251365546584047438278233851349737669161470083195884755537302960899338999740068700895600730107122399842700270471235050478153826411716392363720048408029962483 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (251365546584047438278233851349737669161470083195884755537302960899338999740068700895600730107122399842700270471235050478153826411716392363720048408029962483 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS004G002082F02AtanSeries.lo) = N3.frac (251365546584047438278233851349737669161470083195884755537302960899338999740068700895600730107122399842700270471235050478153826411716392363720048408029962483) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (251365546586316824851403742058215020086764271404174364667357996112187150878136168576444287611879928237732364224744874258800985675250811720063694180020248333 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (251365546586316824851403742058215020086764271404174364667357996112187150878136168576444287611879928237732364224744874258800985675250811720063694180020248333 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS004G002082F02AtanSeries.hi) = N3.frac (251365546586316824851403742058215020086764271404174364667357996112187150878136168576444287611879928237732364224744874258800985675250811720063694180020248333) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS004G002082F02AtanShifted.lo = N3.frac (251365546584047438278233851349737669161470083195884755537302960899338999740068700895600730107122399842700270471235050478153826411716392363720048408029962483) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_294811a62562bace
  have hBridge17 : q11EdgeS004G002082F02AtanShifted.hi = N3.frac (251365546586316824851403742058215020086764271404174364667357996112187150878136168576444287611879928237732364224744874258800985675250811720063694180020248333) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d8a2fa14158469bd
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (251365546584047438278233851349737669161470083195884755537302960899338999740068700895600730107122399842700270471235050478153826411716392363720048408029962483 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (251365546584047438278233851349737669161470083195884755537302960899338999740068700895600730107122399842700270471235050478153826411716392363720048408029962483 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS004G002082F02AtanSeries.lo) = q11EdgeS004G002082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (251365546586316824851403742058215020086764271404174364667357996112187150878136168576444287611879928237732364224744874258800985675250811720063694180020248333 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (251365546586316824851403742058215020086764271404174364667357996112187150878136168576444287611879928237732364224744874258800985675250811720063694180020248333 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS004G002082F02AtanSeries.hi) = q11EdgeS004G002082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS004G002082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_492ceae8e58c5f9a : q11EdgeS004G002082F02AtanPositive.lo = N3.frac (58034827959595965590376888201276513934853438396867745107206004276553822834127622388523985596866472998223527398119074699647446790718925850424278217977830873079640488639719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G002082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d847daafd8daa711 : q11EdgeS004G002082F02AtanPositive.hi = N3.frac (58034827959639250704353466255775000884074485558831546962950087357126586206009876924029835306976202420396725802683897086900881534411930835772033087213023476019788307006233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G002082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F02AtanPositive_exact : atanP q11EdgeS004G002082F02AtanMagnitude = q11EdgeS004G002082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G002082F02AtanMagnitude q11EdgeS004G002082F02AtanReduced q11EdgeS004G002082F02AtanShifted q11EdgeS004G002082F02AtanPositive
    q11EdgeS004G002082F02AtanReduced_exact q11EdgeS004G002082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082F02AtanMagnitude = N3.frac (1014746201765862359261) (122218864070000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (122218864070000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122218864069999999999 rfl
  have hInt7 : (1 : Int) * 122218864070000000000 < (1014746201765862359261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 892527337695862359260 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G002082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G002082F02AtanShifted.lo = N3.frac (251365546584047438278233851349737669161470083195884755537302960899338999740068700895600730107122399842700270471235050478153826411716392363720048408029962483) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_294811a62562bace
  have hBridge24 : q11EdgeS004G002082F02AtanShifted.hi = N3.frac (251365546586316824851403742058215020086764271404174364667357996112187150878136168576444287611879928237732364224744874258800985675250811720063694180020248333) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d8a2fa14158469bd
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (251365546586316824851403742058215020086764271404174364667357996112187150878136168576444287611879928237732364224744874258800985675250811720063694180020248333 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (58034827959595965590376888201276513934853438396867745107206004276553822834127622388523985596866472998223527398119074699647446790718925850424278217977830873079640488639719 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G002082F02AtanShifted.hi) = N3.frac (58034827959595965590376888201276513934853438396867745107206004276553822834127622388523985596866472998223527398119074699647446790718925850424278217977830873079640488639719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (251365546584047438278233851349737669161470083195884755537302960899338999740068700895600730107122399842700270471235050478153826411716392363720048408029962483 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (58034827959639250704353466255775000884074485558831546962950087357126586206009876924029835306976202420396725802683897086900881534411930835772033087213023476019788307006233 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G002082F02AtanShifted.lo) = N3.frac (58034827959639250704353466255775000884074485558831546962950087357126586206009876924029835306976202420396725802683897086900881534411930835772033087213023476019788307006233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G002082F02AtanPositive.lo = N3.frac (58034827959595965590376888201276513934853438396867745107206004276553822834127622388523985596866472998223527398119074699647446790718925850424278217977830873079640488639719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_492ceae8e58c5f9a
  have hBridge46 : q11EdgeS004G002082F02AtanPositive.hi = N3.frac (58034827959639250704353466255775000884074485558831546962950087357126586206009876924029835306976202420396725802683897086900881534411930835772033087213023476019788307006233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d847daafd8daa711
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (58034827959595965590376888201276513934853438396867745107206004276553822834127622388523985596866472998223527398119074699647446790718925850424278217977830873079640488639719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (58034827959595965590376888201276513934853438396867745107206004276553822834127622388523985596866472998223527398119074699647446790718925850424278217977830873079640488639719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G002082F02AtanShifted.hi) = q11EdgeS004G002082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (58034827959639250704353466255775000884074485558831546962950087357126586206009876924029835306976202420396725802683897086900881534411930835772033087213023476019788307006233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (58034827959639250704353466255775000884074485558831546962950087357126586206009876924029835306976202420396725802683897086900881534411930835772033087213023476019788307006233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G002082F02AtanShifted.lo) = q11EdgeS004G002082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G002082F02AtanValue_exact : atanI q11EdgeS004G002082F02AtanArgument = q11EdgeS004G002082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G002082F02AtanArgument q11EdgeS004G002082F02AtanMagnitude q11EdgeS004G002082F02AtanPositive q11EdgeS004G002082F02AtanValue
    q11EdgeS004G002082F02AtanMagnitude_exact q11EdgeS004G002082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082F02AtanArgument = N3.frac (1014746201765862359261) (122218864070000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (122218864070000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122218864069999999999 rfl
  have hInt7 : (0 : Int) * 122218864070000000000 ≤ (1014746201765862359261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1014746201765862359261 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G002082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G002082F02AtanPositive.lo = N3.frac (58034827959595965590376888201276513934853438396867745107206004276553822834127622388523985596866472998223527398119074699647446790718925850424278217977830873079640488639719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_492ceae8e58c5f9a
  have hBridge10 : q11EdgeS004G002082F02AtanPositive.hi = N3.frac (58034827959639250704353466255775000884074485558831546962950087357126586206009876924029835306976202420396725802683897086900881534411930835772033087213023476019788307006233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d847daafd8daa711
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1595315416488 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (58034827959595965590376888201276513934853438396867745107206004276553822834127622388523985596866472998223527398119074699647446790718925850424278217977830873079640488639719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 27341999361057142018042326565773844117161932532659216835957036084188032030207792692135711994629850017872816422222553303275919897763161062456478054856371749133473697234944 rfl
  have hInt13 : (58034827959595965590376888201276513934853438396867745107206004276553822834127622388523985596866472998223527398119074699647446790718925850424278217977830873079640488639719 : Int) * 1099511627776 < ((1595315416488 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12656340464431603244203802420120037125133705749678525525771170208099930984942100245341746042702059910203814080849805474558875925020423879515956712196428250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS004G002082F02AtanPositive.lo) = N3.frac (1595315416488) 1099511627776 := root129_rdn_cert (1595315416488 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1595315416490 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (58034827959639250704353466255775000884074485558831546962950087357126586206009876924029835306976202420396725802683897086900881534411930835772033087213023476019788307006233 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 34936145662425421795746822447005783164951185449027798075368447220628182357853502087424574505871225293070237836500463410330385139572561820300686331399943023354471207927807 rfl
  have hInt17 : (58034827959639250704353466255775000884074485558831546962950087357126586206009876924029835306976202420396725802683897086900881534411930835772033087213023476019788307006233 : Int) * 1099511627776 ≤ (1595315416490 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5062194163063323466499306538888098077344452833309944286359759071659780657296390850052883531460684635006392666571895367504410683211023121671748435652856976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS004G002082F02AtanPositive.hi) = N3.frac (1595315416490) 1099511627776 := root129_rup_cert (1595315416490 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G002082F02AtanValue.lo = N3.frac (199414427061) (137438953472) := rfl
  have hBridge20 : q11EdgeS004G002082F02AtanValue.hi = N3.frac (797657708245) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1595315416488 : Int) * 137438953472 = (199414427061 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G002082F02AtanPositive.lo) = q11EdgeS004G002082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1595315416490 : Int) * 549755813888 = (797657708245 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G002082F02AtanPositive.hi) = q11EdgeS004G002082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G002082F02 : EV := ⟨⟨((479924080555 : Rat) / 137438953472), ((3839392645413 : Rat) / 1099511627776)⟩, ⟨((1717973753523 : Rat) / 1099511627776), ((13421669951 : Rat) / 8589934592)⟩, ⟨((199414427061 : Rat) / 137438953472), ((797657708245 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G002082F02AtU_exact : edge q11EdgeS004G002082F02U q11EdgeS004G002082Y = q11EdgeS004G002082F02 := by
  refine q11Edge082_exact q11EdgeS004G002082F02U q11EdgeS004G002082Y q11EdgeS004G002082F02LogArgument q11EdgeS004G002082F02AtanArgument q11EdgeS004G002082F02LogValue q11EdgeS004G002082F02AtanValue q11EdgeS004G002082F02
    q11EdgeS004G002082F02LogArgument_exact q11EdgeS004G002082F02AtanArgument_exact q11EdgeS004G002082F02LogValue_exact q11EdgeS004G002082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082F02U = N3.frac (1014746201765862359261) (214242149019432445000) := rfl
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
  have hInt18 : (0 : Int) * 214242149019432445000 ≤ (1014746201765862359261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1014746201765862359261 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G002082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (42848429803886489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42848429803886488 rfl
  have hInt22 : (0 : Int) * 42848429803886489 ≤ (24443772814000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24443772814000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G002082F02LogValue.lo = N3.frac (1717973753523) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G002082F02LogValue.hi = N3.frac (13421669951) (4294967296) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1717973753523 : Int) * (1099511627776 : Int) = (1717973753523 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F02LogValue.lo) = N3.frac (1717973753523) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (13421669951 : Int) * (8589934592 : Int) = (13421669951 : Int) * 2 * 4294967296 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F02LogValue.hi) = N3.frac (13421669951) (8589934592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G002082F02AtanValue.lo = N3.frac (199414427061) (137438953472) := rfl
  have hBridge37 : q11EdgeS004G002082F02AtanValue.hi = N3.frac (797657708245) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1717973753523 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (618462125747 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F02LogValue.lo) - (1 : Rat)) = N3.frac (618462125747) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (235561734006584529857617592320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1014746201765862359261 : Int) * (618462125747 : Int) * (235561734006584529857617592320000 : Int) = (627582093037809399885170671992967 : Int) * 214242149019432445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G002082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F02LogValue.lo) - (1 : Rat))) = N3.frac (627582093037809399885170671992967) (235561734006584529857617592320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (46008151173161040987815936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (24443772814000000 : Int) * (199414427061 : Int) * (46008151173161040987815936 : Int) = (38081569929008263434796875 : Int) * 42848429803886489 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS004G002082Y * q11EdgeS004G002082F02AtanValue.lo) = N3.frac (38081569929008263434796875) (46008151173161040987815936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (235561734006584529857617592320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (46008151173161040987815936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (235561734006584529857617592320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((627582093037809399885170671992967 : Int) * 46008151173161040987815936 + (38081569929008263434796875 : Int) * 235561734006584529857617592320000) * (235561734006584529857617592320000 : Int) = (822559731074331708671330671992967 : Int) * 235561734006584529857617592320000 * 46008151173161040987815936 := rfl
  have hBridge57 : ((q11EdgeS004G002082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082F02AtanValue.lo)) = N3.frac (822559731074331708671330671992967) (235561734006584529857617592320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((13421669951 : Int) * 1 - (1 : Int) * 8589934592) * (8589934592 : Int) = (4831735359 : Int) * 8589934592 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F02LogValue.hi) - (1 : Rat)) = N3.frac (4831735359) (8589934592) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1840326046926441639512637440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1014746201765862359261 : Int) * (4831735359 : Int) * (1840326046926441639512637440000 : Int) = (4902985103483065400368534809699 : Int) * 214242149019432445000 * 8589934592 := rfl
  have hBridge67 : (q11EdgeS004G002082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F02LogValue.hi) - (1 : Rat))) = N3.frac (4902985103483065400368534809699) (1840326046926441639512637440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (184032604692644163951263744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (24443772814000000 : Int) * (797657708245 : Int) * (184032604692644163951263744 : Int) = (152326279716224020714296875 : Int) * 42848429803886489 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G002082Y * q11EdgeS004G002082F02AtanValue.hi) = N3.frac (152326279716224020714296875) (184032604692644163951263744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1840326046926441639512637440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (184032604692644163951263744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1840326046926441639512637440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((4902985103483065400368534809699 : Int) * 184032604692644163951263744 + (152326279716224020714296875 : Int) * 1840326046926441639512637440000) * (1840326046926441639512637440000 : Int) = (6426247900645305607511503559699 : Int) * 1840326046926441639512637440000 * 184032604692644163951263744 := rfl
  have hBridge77 : ((q11EdgeS004G002082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082F02AtanValue.hi)) = N3.frac (6426247900645305607511503559699) (1840326046926441639512637440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (235561734006584529857617592320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3839392644440 : Int) * 235561734006584529857617592320000 ≤ (822559731074331708671330671992967 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 114811790153656891192445493051392 rfl
  have hInt80 : (822559731074331708671330671992967 : Int) * 1099511627776 < ((3839392644440 : Int)+1) * 235561734006584529857617592320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120749943852927638665172099268607 rfl
  have hBridge81 : (rdn ((q11EdgeS004G002082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082F02AtanValue.lo))) = N3.frac (3839392644440) 1099511627776 := root129_rdn_cert (3839392644440 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1840326046926441639512637440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3839392645413 : Int)-1) * 1840326046926441639512637440000 < (6426247900645305607511503559699 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1103471227698324403030457319423 rfl
  have hInt84 : (6426247900645305607511503559699 : Int) * 1099511627776 ≤ (3839392645413 : Int) * 1840326046926441639512637440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 736854819228117236482180120576 rfl
  have hBridge85 : (rup ((q11EdgeS004G002082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082F02AtanValue.hi))) = N3.frac (3839392645413) 1099511627776 := root129_rup_cert (3839392645413 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G002082F02.g.lo = N3.frac (479924080555) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3839392644440 : Int) * 137438953472 = (479924080555 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G002082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082F02AtanValue.lo))) = q11EdgeS004G002082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G002082F02.g.hi = N3.frac (3839392645413) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3839392645413 : Int) * 1099511627776 = (3839392645413 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G002082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082F02AtanValue.hi))) = q11EdgeS004G002082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G002082F02.l.lo = N3.frac (1717973753523) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1717973753523 : Int) * 1099511627776 = (1717973753523 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F02LogValue.lo) = q11EdgeS004G002082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G002082F02.l.hi = N3.frac (13421669951) (8589934592) := rfl
  have hInt102 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (13421669951 : Int) * 8589934592 = (13421669951 : Int) * 8589934592 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F02LogValue.hi) = q11EdgeS004G002082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G002082F02.a.lo = N3.frac (199414427061) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (199414427061 : Int) * 137438953472 = (199414427061 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS004G002082F02AtanValue.lo = q11EdgeS004G002082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G002082F02.a.hi = N3.frac (797657708245) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (797657708245 : Int) * 549755813888 = (797657708245 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G002082F02AtanValue.hi = q11EdgeS004G002082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G002082F02_exact : edge (q11EdgeS004G002082X + frequencyEdge 2) q11EdgeS004G002082Y = q11EdgeS004G002082F02 := by
  rw [q11EdgeS004G002082F02U_exact]
  exact q11EdgeS004G002082F02AtU_exact

end Li2Lean.P0.Q11Data
end
