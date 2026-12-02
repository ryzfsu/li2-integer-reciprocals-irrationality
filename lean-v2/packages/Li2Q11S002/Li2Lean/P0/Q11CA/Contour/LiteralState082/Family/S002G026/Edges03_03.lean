/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G026.Coordinates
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
def q11EdgeS002G026082P03U : Rat := ((2220255619962859524951 : Rat) / 1258377683226445401250)
def q11EdgeS002G026082P03LogArgument : Rat := ((4984451778736414613956261614126865391552401 : Rat) / 1583514393642356167753238127247273501562500)
def q11EdgeS002G026082P03AtanArgument : Rat := ((2220255619962859524951 : Rat) / 234343254137500000000)
theorem q11EdgeS002G026082P03U_exact : q11EdgeS002G026082X - pinnedEdge 3 = q11EdgeS002G026082P03U := by
  have hBridge1 : q11EdgeS002G026082X = N3.frac (12026966687917551602929) (5033510732905781605000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1258377683226445401250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026966687917551602929 : Int) * 32 - (20 : Int) * 5033510732905781605000) * (1258377683226445401250 : Int) = (2220255619962859524951 : Int) * 5033510732905781605000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G026082X - pinnedEdge 3) = N3.frac (2220255619962859524951) (1258377683226445401250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G026082P03U = N3.frac (2220255619962859524951) (1258377683226445401250) := rfl
  have hInt9 : (1258377683226445401250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1258377683226445401250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2220255619962859524951 : Int) * 1258377683226445401250 = (2220255619962859524951 : Int) * 1258377683226445401250 := rfl
  have hBridge12 : (q11EdgeS002G026082X - pinnedEdge 3) = q11EdgeS002G026082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G026082P03LogArgument_exact : q11EdgeS002G026082P03U ^ 2 + q11EdgeS002G026082Y ^ 2 = q11EdgeS002G026082P03LogArgument := by
  have hBridge1 : q11EdgeS002G026082P03U = N3.frac (2220255619962859524951) (1258377683226445401250) := rfl
  have hInt2 : (1258377683226445401250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1258377683226445401250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1583514393642356167753238127247273501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2220255619962859524951 : Int) * (2220255619962859524951 : Int) * (1583514393642356167753238127247273501562500 : Int) = (4929535017976661703087355364126865391552401 : Int) * 1258377683226445401250 * 1258377683226445401250 := rfl
  have hBridge6 : (q11EdgeS002G026082P03U * q11EdgeS002G026082P03U) = N3.frac (4929535017976661703087355364126865391552401) (1583514393642356167753238127247273501562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P03U ^ 2) = (q11EdgeS002G026082P03U * q11EdgeS002G026082P03U) := pow_two q11EdgeS002G026082P03U
  have hBridge8 : (q11EdgeS002G026082P03U ^ 2) = N3.frac (4929535017976661703087355364126865391552401) (1583514393642356167753238127247273501562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082Y = N3.frac (187474603310000000) (1006702146581156321) := rfl
  have hInt10 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1013449211931107947362072401438255041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (187474603310000000 : Int) * (187474603310000000 : Int) * (1013449211931107947362072401438255041 : Int) = (35146726886241862956100000000000000 : Int) * 1006702146581156321 * 1006702146581156321 := rfl
  have hBridge14 : (q11EdgeS002G026082Y * q11EdgeS002G026082Y) = N3.frac (35146726886241862956100000000000000) (1013449211931107947362072401438255041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G026082Y ^ 2) = (q11EdgeS002G026082Y * q11EdgeS002G026082Y) := pow_two q11EdgeS002G026082Y
  have hBridge16 : (q11EdgeS002G026082Y ^ 2) = N3.frac (35146726886241862956100000000000000) (1013449211931107947362072401438255041) := hBridge15.trans hBridge14
  have hInt17 : (1583514393642356167753238127247273501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1013449211931107947362072401438255041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1583514393642356167753238127247273501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4929535017976661703087355364126865391552401 : Int) * 1013449211931107947362072401438255041 + (35146726886241862956100000000000000 : Int) * 1583514393642356167753238127247273501562500) * (1583514393642356167753238127247273501562500 : Int) = (4984451778736414613956261614126865391552401 : Int) * 1583514393642356167753238127247273501562500 * 1013449211931107947362072401438255041 := rfl
  have hBridge21 : ((q11EdgeS002G026082P03U ^ 2) + (q11EdgeS002G026082Y ^ 2)) = N3.frac (4984451778736414613956261614126865391552401) (1583514393642356167753238127247273501562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G026082P03LogArgument = N3.frac (4984451778736414613956261614126865391552401) (1583514393642356167753238127247273501562500) := rfl
  have hInt23 : (1583514393642356167753238127247273501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1583514393642356167753238127247273501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4984451778736414613956261614126865391552401 : Int) * 1583514393642356167753238127247273501562500 = (4984451778736414613956261614126865391552401 : Int) * 1583514393642356167753238127247273501562500 := rfl
  have hBridge26 : ((q11EdgeS002G026082P03U ^ 2) + (q11EdgeS002G026082Y ^ 2)) = q11EdgeS002G026082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G026082P03AtanArgument_exact : q11EdgeS002G026082P03U / q11EdgeS002G026082Y = q11EdgeS002G026082P03AtanArgument := by
  have hBridge1 : q11EdgeS002G026082P03U = N3.frac (2220255619962859524951) (1258377683226445401250) := rfl
  have hBridge2 : q11EdgeS002G026082Y = N3.frac (187474603310000000) (1006702146581156321) := rfl
  have hInt3 : (1258377683226445401250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (234343254137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (187474603310000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2220255619962859524951 : Int) * 1006702146581156321 * (234343254137500000000 : Int) = (2220255619962859524951 : Int) * 1258377683226445401250 * (187474603310000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G026082P03U / q11EdgeS002G026082Y) = N3.frac (2220255619962859524951) (234343254137500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G026082P03AtanArgument = N3.frac (2220255619962859524951) (234343254137500000000) := rfl
  have hInt10 : (234343254137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (234343254137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2220255619962859524951 : Int) * 234343254137500000000 = (2220255619962859524951 : Int) * 234343254137500000000 := rfl
  have hBridge13 : (q11EdgeS002G026082P03U / q11EdgeS002G026082Y) = q11EdgeS002G026082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G026082P03LogK : Int := 2
def q11EdgeS002G026082P03LogDown : Rat := ((3379833089 : Rat) / 4294967296)
def q11EdgeS002G026082P03LogUp : Rat := ((865237270785 : Rat) / 1099511627776)
def q11EdgeS002G026082P03LogY : Rat := ((-915134207 : Rat) / 7674800385)
theorem q11EdgeS002G026082P03LogK_exact : logRed q11EdgeS002G026082P03LogArgument = q11EdgeS002G026082P03LogK := by
  have hBridge1 : q11EdgeS002G026082P03LogArgument = N3.frac (4984451778736414613956261614126865391552401) (1583514393642356167753238127247273501562500) := rfl
  have hInt2 : (1583514393642356167753238127247273501562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (223512785170293572014742213882863134895101 : Int) * 4984451778736414613956261614126865391552401 + (-703554513988220710669194418536820270743155 : Int) * 1583514393642356167753238127247273501562500 = 1 := rfl
  have hBridge4 : q11EdgeS002G026082P03LogArgument.num = (4984451778736414613956261614126865391552401 : Int) ∧ q11EdgeS002G026082P03LogArgument.den = (1583514393642356167753238127247273501562500 : Nat) := N3.canonical hInt2 (223512785170293572014742213882863134895101) (-703554513988220710669194418536820270743155) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4984451778736414613956261614126865391552401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4984451778736414613956261614126865391552401 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4984451778736414613956261614126865391552401 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1583514393642356167753238127247273501562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1583514393642356167753238127247273501562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1583514393642356167753238127247273501562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1583514393642356167753238127247273501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3167028787284712335506476254494547003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4984451778736414613956261614126865391552401 : Int) * 1 * (3167028787284712335506476254494547003125000 : Int) = (4984451778736414613956261614126865391552401 : Int) * 1583514393642356167753238127247273501562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G026082P03LogArgument / pow2z (1 : Int)) = N3.frac (4984451778736414613956261614126865391552401) (3167028787284712335506476254494547003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3167028787284712335506476254494547003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3167028787284712335506476254494547003124999 rfl
  have hInt41 : (4 : Int) * 3167028787284712335506476254494547003125000 < (4984451778736414613956261614126865391552401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2285240187070394499842879824402408162157202 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G026082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G026082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G026082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4984451778736414613956261614126865391552401 : Int) - (Nat.log2 1583514393642356167753238127247273501562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G026082P03LogArgument (1) he hBridge42
theorem q11EdgeS002G026082P03LogDown_exact : rdn (q11EdgeS002G026082P03LogArgument / pow2z q11EdgeS002G026082P03LogK) = q11EdgeS002G026082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G026082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G026082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G026082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P03LogArgument = N3.frac (4984451778736414613956261614126865391552401) (1583514393642356167753238127247273501562500) := rfl
  have hInt10 : (1583514393642356167753238127247273501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6334057574569424671012952508989094006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4984451778736414613956261614126865391552401 : Int) * 1 * (6334057574569424671012952508989094006250000 : Int) = (4984451778736414613956261614126865391552401 : Int) * 1583514393642356167753238127247273501562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P03LogArgument / pow2z q11EdgeS002G026082P03LogK) = N3.frac (4984451778736414613956261614126865391552401) (6334057574569424671012952508989094006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6334057574569424671012952508989094006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (865237270784 : Int) * 6334057574569424671012952508989094006250000 ≤ (4984451778736414613956261614126865391552401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 282250356759749024806038849657384711090176 rfl
  have hInt18 : (4984451778736414613956261614126865391552401 : Int) * 1099511627776 < ((865237270784 : Int)+1) * 6334057574569424671012952508989094006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6051807217809675646206913659331709295159823 rfl
  have hBridge19 : (rdn (q11EdgeS002G026082P03LogArgument / pow2z q11EdgeS002G026082P03LogK)) = N3.frac (865237270784) 1099511627776 := root129_rdn_cert (865237270784 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G026082P03LogDown = N3.frac (3379833089) (4294967296) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (865237270784 : Int) * 4294967296 = (3379833089 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G026082P03LogArgument / pow2z q11EdgeS002G026082P03LogK)) = q11EdgeS002G026082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G026082P03LogUp_exact : rup (q11EdgeS002G026082P03LogArgument / pow2z q11EdgeS002G026082P03LogK) = q11EdgeS002G026082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G026082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G026082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G026082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P03LogArgument = N3.frac (4984451778736414613956261614126865391552401) (1583514393642356167753238127247273501562500) := rfl
  have hInt10 : (1583514393642356167753238127247273501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6334057574569424671012952508989094006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4984451778736414613956261614126865391552401 : Int) * 1 * (6334057574569424671012952508989094006250000 : Int) = (4984451778736414613956261614126865391552401 : Int) * 1583514393642356167753238127247273501562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P03LogArgument / pow2z q11EdgeS002G026082P03LogK) = N3.frac (4984451778736414613956261614126865391552401) (6334057574569424671012952508989094006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6334057574569424671012952508989094006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((865237270785 : Int)-1) * 6334057574569424671012952508989094006250000 < (4984451778736414613956261614126865391552401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 282250356759749024806038849657384711090175 rfl
  have hInt18 : (4984451778736414613956261614126865391552401 : Int) * 1099511627776 ≤ (865237270785 : Int) * 6334057574569424671012952508989094006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6051807217809675646206913659331709295159824 rfl
  have hBridge19 : (rup (q11EdgeS002G026082P03LogArgument / pow2z q11EdgeS002G026082P03LogK)) = N3.frac (865237270785) 1099511627776 := root129_rup_cert (865237270785 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G026082P03LogUp = N3.frac (865237270785) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (865237270785 : Int) * 1099511627776 = (865237270785 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G026082P03LogArgument / pow2z q11EdgeS002G026082P03LogK)) = q11EdgeS002G026082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G026082P03LogY_exact : logCoordinate q11EdgeS002G026082P03LogDown = q11EdgeS002G026082P03LogY := by
  have hBridge1 : q11EdgeS002G026082P03LogDown = N3.frac (3379833089) (4294967296) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3379833089 : Int) * 1 - (1 : Int) * 4294967296) * (4294967296 : Int) = (-915134207 : Int) * 4294967296 * 1 := rfl
  have hBridge7 : (q11EdgeS002G026082P03LogDown - (1 : Rat)) = N3.frac (-915134207) (4294967296) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((3379833089 : Int) * 1 + (1 : Int) * 4294967296) * (4294967296 : Int) = (7674800385 : Int) * 4294967296 * 1 := rfl
  have hBridge13 : (q11EdgeS002G026082P03LogDown + (1 : Rat)) = N3.frac (7674800385) (4294967296) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7674800385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7674800385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-915134207 : Int) * 4294967296 * (7674800385 : Int) = (-915134207 : Int) * 4294967296 * (7674800385 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G026082P03LogDown - (1 : Rat)) / (q11EdgeS002G026082P03LogDown + (1 : Rat))) = N3.frac (-915134207) (7674800385) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G026082P03LogDown = ((q11EdgeS002G026082P03LogDown - (1 : Rat)) / (q11EdgeS002G026082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G026082P03LogDown = N3.frac (-915134207) (7674800385) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G026082P03LogY = N3.frac (-915134207) (7674800385) := rfl
  have hInt23 : (7674800385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7674800385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-915134207 : Int) * 7674800385 = (-915134207 : Int) * 7674800385 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G026082P03LogDown = q11EdgeS002G026082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G026082P03LogH0 : Rat := ((870747240264797470545158230589573603211334350274465353637723083899768255734369344135514623810996836 : Rat) / 866604744519611219186484503487174043938119808877563897592090851634176824701800063295980259482421875)
def q11EdgeS002G026082P03LogH1 : Rat := ((4946437119081751794805431634424433224477445112953535207948082838857412959112689 : Rat) / 14712513862702482276785437582091409629954283555966050541899588713642554882421875)
def q11EdgeS002G026082P03LogH2 : Rat := ((50468435149009373469377680324315672236507662572272660981536 : Rat) / 249777151035796436327709229448045407675109904778023786421875)
def q11EdgeS002G026082P03LogH3 : Rat := ((612564705609746135791935589592796020489 : Rat) / 4240514283403308893787147106813097461875)
def q11EdgeS002G026082P03LogH4 : Rat := ((8092165506135201236 : Rat) / 71992018938395292275)
def q11EdgeS002G026082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G026082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G026082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G026082P03LogP1 : Rat := ((837470616821518849 : Rat) / 58902560949596148225)
def q11EdgeS002G026082P03LogP2 : Rat := ((701357034039415249730175187262284801 : Rat) / 3469511686420889094916756723756170650625)
def q11EdgeS002G026082P03LogP3 : Rat := ((587365907909100080813437884455842086268979086827714049 : Rat) / 204363123574742538813580278639309879006908103909292188890625)
def q11EdgeS002G026082P03LogP4 : Rat := ((491901689196565481291803501188633371357565439574173574303658890835609601 : Rat) / 12037511342211121862824448930802062424508050182154041352463299856616635812890625)
def q11EdgeS002G026082P03LogP5 : Rat := ((411953211066994748231701362835374967139633304061150648324161107250132555772870863626869249 : Rat) / 709040245516045542970760048307687854131188934536188643484437969518871947483290960878529303212890625)
def q11EdgeS002G026082P03LogP6 : Rat := ((344998709773881436867979438518133069229657080654171509355218076398879189283454970566003361423868974911974401 : Rat) / 41764286277225489636112947029758947962928920026446589819467129290673564603012152597742803991466071246254054668212890625)
theorem q11EdgeS002G026082P03LogH6_exact : hsum (q11EdgeS002G026082P03LogY ^ 2) 6 0 = q11EdgeS002G026082P03LogH6 := by
  have hBridge1 : q11EdgeS002G026082P03LogY = N3.frac (-915134207) (7674800385) := rfl
  have hInt2 : (7674800385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (7674800385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (58902560949596148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-915134207 : Int) * (-915134207 : Int) * (58902560949596148225 : Int) = (837470616821518849 : Int) * 7674800385 * 7674800385 := rfl
  have hBridge6 : (q11EdgeS002G026082P03LogY * q11EdgeS002G026082P03LogY) = N3.frac (837470616821518849) (58902560949596148225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P03LogY ^ 2) = (q11EdgeS002G026082P03LogY * q11EdgeS002G026082P03LogY) := pow_two q11EdgeS002G026082P03LogY
  have hBridge8 : (q11EdgeS002G026082P03LogY ^ 2) = N3.frac (837470616821518849) (58902560949596148225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G026082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G026082P03LogH5_exact : hsum (q11EdgeS002G026082P03LogY ^ 2) 5 1 = q11EdgeS002G026082P03LogH5 := by
  have hBridge1 : q11EdgeS002G026082P03LogY = N3.frac (-915134207) (7674800385) := rfl
  have hInt2 : (7674800385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (7674800385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (58902560949596148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-915134207 : Int) * (-915134207 : Int) * (58902560949596148225 : Int) = (837470616821518849 : Int) * 7674800385 * 7674800385 := rfl
  have hBridge6 : (q11EdgeS002G026082P03LogY * q11EdgeS002G026082P03LogY) = N3.frac (837470616821518849) (58902560949596148225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P03LogY ^ 2) = (q11EdgeS002G026082P03LogY * q11EdgeS002G026082P03LogY) := pow_two q11EdgeS002G026082P03LogY
  have hBridge8 : (q11EdgeS002G026082P03LogY ^ 2) = N3.frac (837470616821518849) (58902560949596148225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (58902560949596148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (837470616821518849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 58902560949596148225 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G026082P03LogY ^ 2) * q11EdgeS002G026082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G026082P03LogY ^ 2) * q11EdgeS002G026082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G026082P03LogY ^ 2) * q11EdgeS002G026082P03LogH6)) = q11EdgeS002G026082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082P03LogY ^ 2) 5 0 q11EdgeS002G026082P03LogH6 q11EdgeS002G026082P03LogH5 q11EdgeS002G026082P03LogH6_exact hBridge32
theorem q11EdgeS002G026082P03LogH4_exact : hsum (q11EdgeS002G026082P03LogY ^ 2) 4 2 = q11EdgeS002G026082P03LogH4 := by
  have hBridge1 : q11EdgeS002G026082P03LogY = N3.frac (-915134207) (7674800385) := rfl
  have hInt2 : (7674800385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (7674800385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (58902560949596148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-915134207 : Int) * (-915134207 : Int) * (58902560949596148225 : Int) = (837470616821518849 : Int) * 7674800385 * 7674800385 := rfl
  have hBridge6 : (q11EdgeS002G026082P03LogY * q11EdgeS002G026082P03LogY) = N3.frac (837470616821518849) (58902560949596148225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P03LogY ^ 2) = (q11EdgeS002G026082P03LogY * q11EdgeS002G026082P03LogY) := pow_two q11EdgeS002G026082P03LogY
  have hBridge8 : (q11EdgeS002G026082P03LogY ^ 2) = N3.frac (837470616821518849) (58902560949596148225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P03LogH4 = N3.frac (8092165506135201236) (71992018938395292275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (58902560949596148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (647928170445557630475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (837470616821518849 : Int) * (1 : Int) * (647928170445557630475 : Int) = (837470616821518849 : Int) * 58902560949596148225 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G026082P03LogY ^ 2) * q11EdgeS002G026082P03LogH5) = N3.frac (837470616821518849) (647928170445557630475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (647928170445557630475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (71992018938395292275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 647928170445557630475 + (837470616821518849 : Int) * 9) * (71992018938395292275 : Int) = (8092165506135201236 : Int) * 9 * 647928170445557630475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G026082P03LogY ^ 2) * q11EdgeS002G026082P03LogH5)) = N3.frac (8092165506135201236) (71992018938395292275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (71992018938395292275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (71992018938395292275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8092165506135201236 : Int) * 71992018938395292275 = (8092165506135201236 : Int) * 71992018938395292275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G026082P03LogY ^ 2) * q11EdgeS002G026082P03LogH5)) = q11EdgeS002G026082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082P03LogY ^ 2) 4 1 q11EdgeS002G026082P03LogH5 q11EdgeS002G026082P03LogH4 q11EdgeS002G026082P03LogH5_exact hBridge32
theorem q11EdgeS002G026082P03LogH3_exact : hsum (q11EdgeS002G026082P03LogY ^ 2) 3 3 = q11EdgeS002G026082P03LogH3 := by
  have hBridge1 : q11EdgeS002G026082P03LogY = N3.frac (-915134207) (7674800385) := rfl
  have hInt2 : (7674800385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (7674800385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (58902560949596148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-915134207 : Int) * (-915134207 : Int) * (58902560949596148225 : Int) = (837470616821518849 : Int) * 7674800385 * 7674800385 := rfl
  have hBridge6 : (q11EdgeS002G026082P03LogY * q11EdgeS002G026082P03LogY) = N3.frac (837470616821518849) (58902560949596148225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P03LogY ^ 2) = (q11EdgeS002G026082P03LogY * q11EdgeS002G026082P03LogY) := pow_two q11EdgeS002G026082P03LogY
  have hBridge8 : (q11EdgeS002G026082P03LogY ^ 2) = N3.frac (837470616821518849) (58902560949596148225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P03LogH3 = N3.frac (612564705609746135791935589592796020489) (4240514283403308893787147106813097461875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082P03LogH4 = N3.frac (8092165506135201236) (71992018938395292275) := rfl
  have hInt19 : (58902560949596148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (71992018938395292275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4240514283403308893787147106813097461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (837470616821518849 : Int) * (8092165506135201236 : Int) * (4240514283403308893787147106813097461875 : Int) = (6776950837844865250914574333782097364 : Int) * 58902560949596148225 * 71992018938395292275 := rfl
  have hBridge23 : ((q11EdgeS002G026082P03LogY ^ 2) * q11EdgeS002G026082P03LogH4) = N3.frac (6776950837844865250914574333782097364) (4240514283403308893787147106813097461875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4240514283403308893787147106813097461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4240514283403308893787147106813097461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4240514283403308893787147106813097461875 + (6776950837844865250914574333782097364 : Int) * 7) * (4240514283403308893787147106813097461875 : Int) = (612564705609746135791935589592796020489 : Int) * 7 * 4240514283403308893787147106813097461875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G026082P03LogY ^ 2) * q11EdgeS002G026082P03LogH4)) = N3.frac (612564705609746135791935589592796020489) (4240514283403308893787147106813097461875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4240514283403308893787147106813097461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4240514283403308893787147106813097461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (612564705609746135791935589592796020489 : Int) * 4240514283403308893787147106813097461875 = (612564705609746135791935589592796020489 : Int) * 4240514283403308893787147106813097461875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G026082P03LogY ^ 2) * q11EdgeS002G026082P03LogH4)) = q11EdgeS002G026082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082P03LogY ^ 2) 3 2 q11EdgeS002G026082P03LogH4 q11EdgeS002G026082P03LogH3 q11EdgeS002G026082P03LogH4_exact hBridge32
theorem q11EdgeS002G026082P03LogH2_exact : hsum (q11EdgeS002G026082P03LogY ^ 2) 2 4 = q11EdgeS002G026082P03LogH2 := by
  have hBridge1 : q11EdgeS002G026082P03LogY = N3.frac (-915134207) (7674800385) := rfl
  have hInt2 : (7674800385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (7674800385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (58902560949596148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-915134207 : Int) * (-915134207 : Int) * (58902560949596148225 : Int) = (837470616821518849 : Int) * 7674800385 * 7674800385 := rfl
  have hBridge6 : (q11EdgeS002G026082P03LogY * q11EdgeS002G026082P03LogY) = N3.frac (837470616821518849) (58902560949596148225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P03LogY ^ 2) = (q11EdgeS002G026082P03LogY * q11EdgeS002G026082P03LogY) := pow_two q11EdgeS002G026082P03LogY
  have hBridge8 : (q11EdgeS002G026082P03LogY ^ 2) = N3.frac (837470616821518849) (58902560949596148225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P03LogH2 = N3.frac (50468435149009373469377680324315672236507662572272660981536) (249777151035796436327709229448045407675109904778023786421875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082P03LogH3 = N3.frac (612564705609746135791935589592796020489) (4240514283403308893787147106813097461875) := rfl
  have hInt19 : (58902560949596148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4240514283403308893787147106813097461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (249777151035796436327709229448045407675109904778023786421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (837470616821518849 : Int) * (612564705609746135791935589592796020489 : Int) * (249777151035796436327709229448045407675109904778023786421875 : Int) = (513004941850086203835834434706590701485681616667903697161 : Int) * 58902560949596148225 * 4240514283403308893787147106813097461875 := rfl
  have hBridge23 : ((q11EdgeS002G026082P03LogY ^ 2) * q11EdgeS002G026082P03LogH3) = N3.frac (513004941850086203835834434706590701485681616667903697161) (249777151035796436327709229448045407675109904778023786421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (249777151035796436327709229448045407675109904778023786421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (249777151035796436327709229448045407675109904778023786421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 249777151035796436327709229448045407675109904778023786421875 + (513004941850086203835834434706590701485681616667903697161 : Int) * 5) * (249777151035796436327709229448045407675109904778023786421875 : Int) = (50468435149009373469377680324315672236507662572272660981536 : Int) * 5 * 249777151035796436327709229448045407675109904778023786421875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G026082P03LogY ^ 2) * q11EdgeS002G026082P03LogH3)) = N3.frac (50468435149009373469377680324315672236507662572272660981536) (249777151035796436327709229448045407675109904778023786421875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (249777151035796436327709229448045407675109904778023786421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (249777151035796436327709229448045407675109904778023786421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50468435149009373469377680324315672236507662572272660981536 : Int) * 249777151035796436327709229448045407675109904778023786421875 = (50468435149009373469377680324315672236507662572272660981536 : Int) * 249777151035796436327709229448045407675109904778023786421875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G026082P03LogY ^ 2) * q11EdgeS002G026082P03LogH3)) = q11EdgeS002G026082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082P03LogY ^ 2) 2 3 q11EdgeS002G026082P03LogH3 q11EdgeS002G026082P03LogH2 q11EdgeS002G026082P03LogH3_exact hBridge32
theorem q11EdgeS002G026082P03LogH1_exact : hsum (q11EdgeS002G026082P03LogY ^ 2) 1 5 = q11EdgeS002G026082P03LogH1 := by
  have hBridge1 : q11EdgeS002G026082P03LogY = N3.frac (-915134207) (7674800385) := rfl
  have hInt2 : (7674800385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (7674800385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (58902560949596148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-915134207 : Int) * (-915134207 : Int) * (58902560949596148225 : Int) = (837470616821518849 : Int) * 7674800385 * 7674800385 := rfl
  have hBridge6 : (q11EdgeS002G026082P03LogY * q11EdgeS002G026082P03LogY) = N3.frac (837470616821518849) (58902560949596148225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P03LogY ^ 2) = (q11EdgeS002G026082P03LogY * q11EdgeS002G026082P03LogY) := pow_two q11EdgeS002G026082P03LogY
  have hBridge8 : (q11EdgeS002G026082P03LogY ^ 2) = N3.frac (837470616821518849) (58902560949596148225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P03LogH1 = N3.frac (4946437119081751794805431634424433224477445112953535207948082838857412959112689) (14712513862702482276785437582091409629954283555966050541899588713642554882421875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082P03LogH2 = N3.frac (50468435149009373469377680324315672236507662572272660981536) (249777151035796436327709229448045407675109904778023786421875) := rfl
  have hInt19 : (58902560949596148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (249777151035796436327709229448045407675109904778023786421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14712513862702482276785437582091409629954283555966050541899588713642554882421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (837470616821518849 : Int) * (50468435149009373469377680324315672236507662572272660981536 : Int) * (14712513862702482276785437582091409629954283555966050541899588713642554882421875 : Int) = (42265831514257702543619107060630014492683927631518360648219934309894664972064 : Int) * 58902560949596148225 * 249777151035796436327709229448045407675109904778023786421875 := rfl
  have hBridge23 : ((q11EdgeS002G026082P03LogY ^ 2) * q11EdgeS002G026082P03LogH2) = N3.frac (42265831514257702543619107060630014492683927631518360648219934309894664972064) (14712513862702482276785437582091409629954283555966050541899588713642554882421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14712513862702482276785437582091409629954283555966050541899588713642554882421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14712513862702482276785437582091409629954283555966050541899588713642554882421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14712513862702482276785437582091409629954283555966050541899588713642554882421875 + (42265831514257702543619107060630014492683927631518360648219934309894664972064 : Int) * 3) * (14712513862702482276785437582091409629954283555966050541899588713642554882421875 : Int) = (4946437119081751794805431634424433224477445112953535207948082838857412959112689 : Int) * 3 * 14712513862702482276785437582091409629954283555966050541899588713642554882421875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G026082P03LogY ^ 2) * q11EdgeS002G026082P03LogH2)) = N3.frac (4946437119081751794805431634424433224477445112953535207948082838857412959112689) (14712513862702482276785437582091409629954283555966050541899588713642554882421875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14712513862702482276785437582091409629954283555966050541899588713642554882421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14712513862702482276785437582091409629954283555966050541899588713642554882421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4946437119081751794805431634424433224477445112953535207948082838857412959112689 : Int) * 14712513862702482276785437582091409629954283555966050541899588713642554882421875 = (4946437119081751794805431634424433224477445112953535207948082838857412959112689 : Int) * 14712513862702482276785437582091409629954283555966050541899588713642554882421875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G026082P03LogY ^ 2) * q11EdgeS002G026082P03LogH2)) = q11EdgeS002G026082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082P03LogY ^ 2) 1 4 q11EdgeS002G026082P03LogH2 q11EdgeS002G026082P03LogH1 q11EdgeS002G026082P03LogH2_exact hBridge32
theorem q11EdgeS002G026082P03LogH0_exact : hsum (q11EdgeS002G026082P03LogY ^ 2) 0 6 = q11EdgeS002G026082P03LogH0 := by
  have hBridge1 : q11EdgeS002G026082P03LogY = N3.frac (-915134207) (7674800385) := rfl
  have hInt2 : (7674800385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (7674800385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (58902560949596148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-915134207 : Int) * (-915134207 : Int) * (58902560949596148225 : Int) = (837470616821518849 : Int) * 7674800385 * 7674800385 := rfl
  have hBridge6 : (q11EdgeS002G026082P03LogY * q11EdgeS002G026082P03LogY) = N3.frac (837470616821518849) (58902560949596148225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P03LogY ^ 2) = (q11EdgeS002G026082P03LogY * q11EdgeS002G026082P03LogY) := pow_two q11EdgeS002G026082P03LogY
  have hBridge8 : (q11EdgeS002G026082P03LogY ^ 2) = N3.frac (837470616821518849) (58902560949596148225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P03LogH0 = N3.frac (870747240264797470545158230589573603211334350274465353637723083899768255734369344135514623810996836) (866604744519611219186484503487174043938119808877563897592090851634176824701800063295980259482421875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082P03LogH1 = N3.frac (4946437119081751794805431634424433224477445112953535207948082838857412959112689) (14712513862702482276785437582091409629954283555966050541899588713642554882421875) := rfl
  have hInt19 : (58902560949596148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14712513862702482276785437582091409629954283555966050541899588713642554882421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (866604744519611219186484503487174043938119808877563897592090851634176824701800063295980259482421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (837470616821518849 : Int) * (4946437119081751794805431634424433224477445112953535207948082838857412959112689 : Int) * (866604744519611219186484503487174043938119808877563897592090851634176824701800063295980259482421875 : Int) = (4142495745186251358673727102399559273214541396901456045632232265591431032569280839534364328574961 : Int) * 58902560949596148225 * 14712513862702482276785437582091409629954283555966050541899588713642554882421875 := rfl
  have hBridge23 : ((q11EdgeS002G026082P03LogY ^ 2) * q11EdgeS002G026082P03LogH1) = N3.frac (4142495745186251358673727102399559273214541396901456045632232265591431032569280839534364328574961) (866604744519611219186484503487174043938119808877563897592090851634176824701800063295980259482421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (866604744519611219186484503487174043938119808877563897592090851634176824701800063295980259482421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (866604744519611219186484503487174043938119808877563897592090851634176824701800063295980259482421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 866604744519611219186484503487174043938119808877563897592090851634176824701800063295980259482421875 + (4142495745186251358673727102399559273214541396901456045632232265591431032569280839534364328574961 : Int) * 1) * (866604744519611219186484503487174043938119808877563897592090851634176824701800063295980259482421875 : Int) = (870747240264797470545158230589573603211334350274465353637723083899768255734369344135514623810996836 : Int) * 1 * 866604744519611219186484503487174043938119808877563897592090851634176824701800063295980259482421875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G026082P03LogY ^ 2) * q11EdgeS002G026082P03LogH1)) = N3.frac (870747240264797470545158230589573603211334350274465353637723083899768255734369344135514623810996836) (866604744519611219186484503487174043938119808877563897592090851634176824701800063295980259482421875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (866604744519611219186484503487174043938119808877563897592090851634176824701800063295980259482421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (866604744519611219186484503487174043938119808877563897592090851634176824701800063295980259482421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (870747240264797470545158230589573603211334350274465353637723083899768255734369344135514623810996836 : Int) * 866604744519611219186484503487174043938119808877563897592090851634176824701800063295980259482421875 = (870747240264797470545158230589573603211334350274465353637723083899768255734369344135514623810996836 : Int) * 866604744519611219186484503487174043938119808877563897592090851634176824701800063295980259482421875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G026082P03LogY ^ 2) * q11EdgeS002G026082P03LogH1)) = q11EdgeS002G026082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082P03LogY ^ 2) 0 5 q11EdgeS002G026082P03LogH1 q11EdgeS002G026082P03LogH0 q11EdgeS002G026082P03LogH1_exact hBridge32
theorem q11EdgeS002G026082P03LogP0_exact : (q11EdgeS002G026082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G026082P03LogP0 := by
  have hBridge1 : q11EdgeS002G026082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G026082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G026082P03LogP1_exact : (q11EdgeS002G026082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G026082P03LogP1 := by
  have hBridge1 : q11EdgeS002G026082P03LogP1 = N3.frac (837470616821518849) (58902560949596148225) := rfl
  have hBridge2 : q11EdgeS002G026082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G026082P03LogY = N3.frac (-915134207) (7674800385) := rfl
  have hInt4 : (7674800385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7674800385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (58902560949596148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-915134207 : Int) * (-915134207 : Int) * (58902560949596148225 : Int) = (837470616821518849 : Int) * 7674800385 * 7674800385 := rfl
  have hBridge8 : (q11EdgeS002G026082P03LogY * q11EdgeS002G026082P03LogY) = N3.frac (837470616821518849) (58902560949596148225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P03LogY ^ 2) = (q11EdgeS002G026082P03LogY * q11EdgeS002G026082P03LogY) := pow_two q11EdgeS002G026082P03LogY
  have hBridge10 : (q11EdgeS002G026082P03LogY ^ 2) = N3.frac (837470616821518849) (58902560949596148225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (58902560949596148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58902560949596148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (837470616821518849 : Int) * (58902560949596148225 : Int) = (837470616821518849 : Int) * 1 * 58902560949596148225 := rfl
  have hBridge15 : (q11EdgeS002G026082P03LogP0 * (q11EdgeS002G026082P03LogY ^ 2)) = N3.frac (837470616821518849) (58902560949596148225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58902560949596148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58902560949596148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (837470616821518849 : Int) * 58902560949596148225 = (837470616821518849 : Int) * 58902560949596148225 := rfl
  have hBridge19 : (q11EdgeS002G026082P03LogP0 * (q11EdgeS002G026082P03LogY ^ 2)) = q11EdgeS002G026082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P03LogY ^ 2) 0 q11EdgeS002G026082P03LogP0 q11EdgeS002G026082P03LogP1 q11EdgeS002G026082P03LogP0_exact hBridge19
theorem q11EdgeS002G026082P03LogP2_exact : (q11EdgeS002G026082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G026082P03LogP2 := by
  have hBridge1 : q11EdgeS002G026082P03LogP2 = N3.frac (701357034039415249730175187262284801) (3469511686420889094916756723756170650625) := rfl
  have hBridge2 : q11EdgeS002G026082P03LogP1 = N3.frac (837470616821518849) (58902560949596148225) := rfl
  have hBridge3 : q11EdgeS002G026082P03LogY = N3.frac (-915134207) (7674800385) := rfl
  have hInt4 : (7674800385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7674800385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (58902560949596148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-915134207 : Int) * (-915134207 : Int) * (58902560949596148225 : Int) = (837470616821518849 : Int) * 7674800385 * 7674800385 := rfl
  have hBridge8 : (q11EdgeS002G026082P03LogY * q11EdgeS002G026082P03LogY) = N3.frac (837470616821518849) (58902560949596148225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P03LogY ^ 2) = (q11EdgeS002G026082P03LogY * q11EdgeS002G026082P03LogY) := pow_two q11EdgeS002G026082P03LogY
  have hBridge10 : (q11EdgeS002G026082P03LogY ^ 2) = N3.frac (837470616821518849) (58902560949596148225) := hBridge9.trans hBridge8
  have hInt11 : (58902560949596148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (58902560949596148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3469511686420889094916756723756170650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (837470616821518849 : Int) * (837470616821518849 : Int) * (3469511686420889094916756723756170650625 : Int) = (701357034039415249730175187262284801 : Int) * 58902560949596148225 * 58902560949596148225 := rfl
  have hBridge15 : (q11EdgeS002G026082P03LogP1 * (q11EdgeS002G026082P03LogY ^ 2)) = N3.frac (701357034039415249730175187262284801) (3469511686420889094916756723756170650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3469511686420889094916756723756170650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3469511686420889094916756723756170650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (701357034039415249730175187262284801 : Int) * 3469511686420889094916756723756170650625 = (701357034039415249730175187262284801 : Int) * 3469511686420889094916756723756170650625 := rfl
  have hBridge19 : (q11EdgeS002G026082P03LogP1 * (q11EdgeS002G026082P03LogY ^ 2)) = q11EdgeS002G026082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P03LogY ^ 2) 1 q11EdgeS002G026082P03LogP1 q11EdgeS002G026082P03LogP2 q11EdgeS002G026082P03LogP1_exact hBridge19
theorem q11EdgeS002G026082P03LogP3_exact : (q11EdgeS002G026082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G026082P03LogP3 := by
  have hBridge1 : q11EdgeS002G026082P03LogP3 = N3.frac (587365907909100080813437884455842086268979086827714049) (204363123574742538813580278639309879006908103909292188890625) := rfl
  have hBridge2 : q11EdgeS002G026082P03LogP2 = N3.frac (701357034039415249730175187262284801) (3469511686420889094916756723756170650625) := rfl
  have hBridge3 : q11EdgeS002G026082P03LogY = N3.frac (-915134207) (7674800385) := rfl
  have hInt4 : (7674800385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7674800385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (58902560949596148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-915134207 : Int) * (-915134207 : Int) * (58902560949596148225 : Int) = (837470616821518849 : Int) * 7674800385 * 7674800385 := rfl
  have hBridge8 : (q11EdgeS002G026082P03LogY * q11EdgeS002G026082P03LogY) = N3.frac (837470616821518849) (58902560949596148225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P03LogY ^ 2) = (q11EdgeS002G026082P03LogY * q11EdgeS002G026082P03LogY) := pow_two q11EdgeS002G026082P03LogY
  have hBridge10 : (q11EdgeS002G026082P03LogY ^ 2) = N3.frac (837470616821518849) (58902560949596148225) := hBridge9.trans hBridge8
  have hInt11 : (3469511686420889094916756723756170650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (58902560949596148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (204363123574742538813580278639309879006908103909292188890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (701357034039415249730175187262284801 : Int) * (837470616821518849 : Int) * (204363123574742538813580278639309879006908103909292188890625 : Int) = (587365907909100080813437884455842086268979086827714049 : Int) * 3469511686420889094916756723756170650625 * 58902560949596148225 := rfl
  have hBridge15 : (q11EdgeS002G026082P03LogP2 * (q11EdgeS002G026082P03LogY ^ 2)) = N3.frac (587365907909100080813437884455842086268979086827714049) (204363123574742538813580278639309879006908103909292188890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (204363123574742538813580278639309879006908103909292188890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (204363123574742538813580278639309879006908103909292188890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (587365907909100080813437884455842086268979086827714049 : Int) * 204363123574742538813580278639309879006908103909292188890625 = (587365907909100080813437884455842086268979086827714049 : Int) * 204363123574742538813580278639309879006908103909292188890625 := rfl
  have hBridge19 : (q11EdgeS002G026082P03LogP2 * (q11EdgeS002G026082P03LogY ^ 2)) = q11EdgeS002G026082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P03LogY ^ 2) 2 q11EdgeS002G026082P03LogP2 q11EdgeS002G026082P03LogP3 q11EdgeS002G026082P03LogP2_exact hBridge19
theorem q11EdgeS002G026082P03LogP4_exact : (q11EdgeS002G026082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G026082P03LogP4 := by
  have hBridge1 : q11EdgeS002G026082P03LogP4 = N3.frac (491901689196565481291803501188633371357565439574173574303658890835609601) (12037511342211121862824448930802062424508050182154041352463299856616635812890625) := rfl
  have hBridge2 : q11EdgeS002G026082P03LogP3 = N3.frac (587365907909100080813437884455842086268979086827714049) (204363123574742538813580278639309879006908103909292188890625) := rfl
  have hBridge3 : q11EdgeS002G026082P03LogY = N3.frac (-915134207) (7674800385) := rfl
  have hInt4 : (7674800385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7674800385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (58902560949596148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-915134207 : Int) * (-915134207 : Int) * (58902560949596148225 : Int) = (837470616821518849 : Int) * 7674800385 * 7674800385 := rfl
  have hBridge8 : (q11EdgeS002G026082P03LogY * q11EdgeS002G026082P03LogY) = N3.frac (837470616821518849) (58902560949596148225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P03LogY ^ 2) = (q11EdgeS002G026082P03LogY * q11EdgeS002G026082P03LogY) := pow_two q11EdgeS002G026082P03LogY
  have hBridge10 : (q11EdgeS002G026082P03LogY ^ 2) = N3.frac (837470616821518849) (58902560949596148225) := hBridge9.trans hBridge8
  have hInt11 : (204363123574742538813580278639309879006908103909292188890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (58902560949596148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12037511342211121862824448930802062424508050182154041352463299856616635812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (587365907909100080813437884455842086268979086827714049 : Int) * (837470616821518849 : Int) * (12037511342211121862824448930802062424508050182154041352463299856616635812890625 : Int) = (491901689196565481291803501188633371357565439574173574303658890835609601 : Int) * 204363123574742538813580278639309879006908103909292188890625 * 58902560949596148225 := rfl
  have hBridge15 : (q11EdgeS002G026082P03LogP3 * (q11EdgeS002G026082P03LogY ^ 2)) = N3.frac (491901689196565481291803501188633371357565439574173574303658890835609601) (12037511342211121862824448930802062424508050182154041352463299856616635812890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12037511342211121862824448930802062424508050182154041352463299856616635812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12037511342211121862824448930802062424508050182154041352463299856616635812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (491901689196565481291803501188633371357565439574173574303658890835609601 : Int) * 12037511342211121862824448930802062424508050182154041352463299856616635812890625 = (491901689196565481291803501188633371357565439574173574303658890835609601 : Int) * 12037511342211121862824448930802062424508050182154041352463299856616635812890625 := rfl
  have hBridge19 : (q11EdgeS002G026082P03LogP3 * (q11EdgeS002G026082P03LogY ^ 2)) = q11EdgeS002G026082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P03LogY ^ 2) 3 q11EdgeS002G026082P03LogP3 q11EdgeS002G026082P03LogP4 q11EdgeS002G026082P03LogP3_exact hBridge19
theorem q11EdgeS002G026082P03LogP5_exact : (q11EdgeS002G026082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G026082P03LogP5 := by
  have hBridge1 : q11EdgeS002G026082P03LogP5 = N3.frac (411953211066994748231701362835374967139633304061150648324161107250132555772870863626869249) (709040245516045542970760048307687854131188934536188643484437969518871947483290960878529303212890625) := rfl
  have hBridge2 : q11EdgeS002G026082P03LogP4 = N3.frac (491901689196565481291803501188633371357565439574173574303658890835609601) (12037511342211121862824448930802062424508050182154041352463299856616635812890625) := rfl
  have hBridge3 : q11EdgeS002G026082P03LogY = N3.frac (-915134207) (7674800385) := rfl
  have hInt4 : (7674800385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7674800385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (58902560949596148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-915134207 : Int) * (-915134207 : Int) * (58902560949596148225 : Int) = (837470616821518849 : Int) * 7674800385 * 7674800385 := rfl
  have hBridge8 : (q11EdgeS002G026082P03LogY * q11EdgeS002G026082P03LogY) = N3.frac (837470616821518849) (58902560949596148225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P03LogY ^ 2) = (q11EdgeS002G026082P03LogY * q11EdgeS002G026082P03LogY) := pow_two q11EdgeS002G026082P03LogY
  have hBridge10 : (q11EdgeS002G026082P03LogY ^ 2) = N3.frac (837470616821518849) (58902560949596148225) := hBridge9.trans hBridge8
  have hInt11 : (12037511342211121862824448930802062424508050182154041352463299856616635812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (58902560949596148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (709040245516045542970760048307687854131188934536188643484437969518871947483290960878529303212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (491901689196565481291803501188633371357565439574173574303658890835609601 : Int) * (837470616821518849 : Int) * (709040245516045542970760048307687854131188934536188643484437969518871947483290960878529303212890625 : Int) = (411953211066994748231701362835374967139633304061150648324161107250132555772870863626869249 : Int) * 12037511342211121862824448930802062424508050182154041352463299856616635812890625 * 58902560949596148225 := rfl
  have hBridge15 : (q11EdgeS002G026082P03LogP4 * (q11EdgeS002G026082P03LogY ^ 2)) = N3.frac (411953211066994748231701362835374967139633304061150648324161107250132555772870863626869249) (709040245516045542970760048307687854131188934536188643484437969518871947483290960878529303212890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (709040245516045542970760048307687854131188934536188643484437969518871947483290960878529303212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (709040245516045542970760048307687854131188934536188643484437969518871947483290960878529303212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (411953211066994748231701362835374967139633304061150648324161107250132555772870863626869249 : Int) * 709040245516045542970760048307687854131188934536188643484437969518871947483290960878529303212890625 = (411953211066994748231701362835374967139633304061150648324161107250132555772870863626869249 : Int) * 709040245516045542970760048307687854131188934536188643484437969518871947483290960878529303212890625 := rfl
  have hBridge19 : (q11EdgeS002G026082P03LogP4 * (q11EdgeS002G026082P03LogY ^ 2)) = q11EdgeS002G026082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P03LogY ^ 2) 4 q11EdgeS002G026082P03LogP4 q11EdgeS002G026082P03LogP5 q11EdgeS002G026082P03LogP4_exact hBridge19
theorem q11EdgeS002G026082P03LogP6_exact : (q11EdgeS002G026082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G026082P03LogP6 := by
  have hBridge1 : q11EdgeS002G026082P03LogP6 = N3.frac (344998709773881436867979438518133069229657080654171509355218076398879189283454970566003361423868974911974401) (41764286277225489636112947029758947962928920026446589819467129290673564603012152597742803991466071246254054668212890625) := rfl
  have hBridge2 : q11EdgeS002G026082P03LogP5 = N3.frac (411953211066994748231701362835374967139633304061150648324161107250132555772870863626869249) (709040245516045542970760048307687854131188934536188643484437969518871947483290960878529303212890625) := rfl
  have hBridge3 : q11EdgeS002G026082P03LogY = N3.frac (-915134207) (7674800385) := rfl
  have hInt4 : (7674800385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7674800385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (58902560949596148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-915134207 : Int) * (-915134207 : Int) * (58902560949596148225 : Int) = (837470616821518849 : Int) * 7674800385 * 7674800385 := rfl
  have hBridge8 : (q11EdgeS002G026082P03LogY * q11EdgeS002G026082P03LogY) = N3.frac (837470616821518849) (58902560949596148225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P03LogY ^ 2) = (q11EdgeS002G026082P03LogY * q11EdgeS002G026082P03LogY) := pow_two q11EdgeS002G026082P03LogY
  have hBridge10 : (q11EdgeS002G026082P03LogY ^ 2) = N3.frac (837470616821518849) (58902560949596148225) := hBridge9.trans hBridge8
  have hInt11 : (709040245516045542970760048307687854131188934536188643484437969518871947483290960878529303212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (58902560949596148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (41764286277225489636112947029758947962928920026446589819467129290673564603012152597742803991466071246254054668212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (411953211066994748231701362835374967139633304061150648324161107250132555772870863626869249 : Int) * (837470616821518849 : Int) * (41764286277225489636112947029758947962928920026446589819467129290673564603012152597742803991466071246254054668212890625 : Int) = (344998709773881436867979438518133069229657080654171509355218076398879189283454970566003361423868974911974401 : Int) * 709040245516045542970760048307687854131188934536188643484437969518871947483290960878529303212890625 * 58902560949596148225 := rfl
  have hBridge15 : (q11EdgeS002G026082P03LogP5 * (q11EdgeS002G026082P03LogY ^ 2)) = N3.frac (344998709773881436867979438518133069229657080654171509355218076398879189283454970566003361423868974911974401) (41764286277225489636112947029758947962928920026446589819467129290673564603012152597742803991466071246254054668212890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (41764286277225489636112947029758947962928920026446589819467129290673564603012152597742803991466071246254054668212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (41764286277225489636112947029758947962928920026446589819467129290673564603012152597742803991466071246254054668212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (344998709773881436867979438518133069229657080654171509355218076398879189283454970566003361423868974911974401 : Int) * 41764286277225489636112947029758947962928920026446589819467129290673564603012152597742803991466071246254054668212890625 = (344998709773881436867979438518133069229657080654171509355218076398879189283454970566003361423868974911974401 : Int) * 41764286277225489636112947029758947962928920026446589819467129290673564603012152597742803991466071246254054668212890625 := rfl
  have hBridge19 : (q11EdgeS002G026082P03LogP5 * (q11EdgeS002G026082P03LogY ^ 2)) = q11EdgeS002G026082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P03LogY ^ 2) 5 q11EdgeS002G026082P03LogP5 q11EdgeS002G026082P03LogP6 q11EdgeS002G026082P03LogP5_exact hBridge19
def q11EdgeS002G026082P03LogPositive : QI := ⟨((1260784416043 : Rat) / 1099511627776), ((1260784416049 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G026082P03LogPositive_exact : logPos q11EdgeS002G026082P03LogArgument q11EdgeS002G026082P03LogK = q11EdgeS002G026082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G026082P03LogArgument q11EdgeS002G026082P03LogK q11EdgeS002G026082P03LogDown q11EdgeS002G026082P03LogUp q11EdgeS002G026082P03LogY q11EdgeS002G026082P03LogH0 q11EdgeS002G026082P03LogP6 q11EdgeS002G026082P03LogPositive
    q11EdgeS002G026082P03LogDown_exact q11EdgeS002G026082P03LogUp_exact q11EdgeS002G026082P03LogY_exact q11EdgeS002G026082P03LogH0_exact q11EdgeS002G026082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P03LogDown = N3.frac (3379833089) (4294967296) := rfl
  have hBridge5 : q11EdgeS002G026082P03LogUp = N3.frac (865237270785) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G026082P03LogY = N3.frac (-915134207) (7674800385) := rfl
  have hBridge7 : q11EdgeS002G026082P03LogH0 = N3.frac (870747240264797470545158230589573603211334350274465353637723083899768255734369344135514623810996836) (866604744519611219186484503487174043938119808877563897592090851634176824701800063295980259482421875) := rfl
  have hBridge8 : q11EdgeS002G026082P03LogP6 = N3.frac (344998709773881436867979438518133069229657080654171509355218076398879189283454970566003361423868974911974401) (41764286277225489636112947029758947962928920026446589819467129290673564603012152597742803991466071246254054668212890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (4294967296 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4294967295 rfl
  have hInt11 : (0 : Int) * 4294967296 < (3379833089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3379833088 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G026082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (7674800385 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7674800384 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-915134207 : Int) * 1 < (0 : Int) * 7674800385 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 915134206 rfl
  have hBridge16 : q11EdgeS002G026082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G026082P03LogY) = N3.frac (915134207) (7674800385) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-915134207) (7674800385))
  have hInt18 : (7674800385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (866604744519611219186484503487174043938119808877563897592090851634176824701800063295980259482421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6651018426881938825062750654159897194978288825349653819101879441076958173379452635977013664428091306982421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-915134207 : Int) * (870747240264797470545158230589573603211334350274465353637723083899768255734369344135514623810996836 : Int) * (6651018426881938825062750654159897194978288825349653819101879441076958173379452635977013664428091306982421875 : Int) = (-796850585217163903222949235040112581842937114050283083750232279670208890195245292390564275798179907392369052 : Int) * 7674800385 * 866604744519611219186484503487174043938119808877563897592090851634176824701800063295980259482421875 := rfl
  have hBridge22 : (q11EdgeS002G026082P03LogY * q11EdgeS002G026082P03LogH0) = N3.frac (-796850585217163903222949235040112581842937114050283083750232279670208890195245292390564275798179907392369052) (6651018426881938825062750654159897194978288825349653819101879441076958173379452635977013664428091306982421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6651018426881938825062750654159897194978288825349653819101879441076958173379452635977013664428091306982421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6651018426881938825062750654159897194978288825349653819101879441076958173379452635977013664428091306982421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-796850585217163903222949235040112581842937114050283083750232279670208890195245292390564275798179907392369052 : Int) * (6651018426881938825062750654159897194978288825349653819101879441076958173379452635977013664428091306982421875 : Int) = (-1593701170434327806445898470080225163685874228100566167500464559340417780390490584781128551596359814784738104 : Int) * 1 * 6651018426881938825062750654159897194978288825349653819101879441076958173379452635977013664428091306982421875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G026082P03LogY * q11EdgeS002G026082P03LogH0)) = N3.frac (-1593701170434327806445898470080225163685874228100566167500464559340417780390490584781128551596359814784738104) (6651018426881938825062750654159897194978288825349653819101879441076958173379452635977013664428091306982421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7674800385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (41764286277225489636112947029758947962928920026446589819467129290673564603012152597742803991466071246254054668212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (320532560399700404591053155767478580283081841146606497728383404374906250524520040916835222204683340315188048575411340230712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (915134207 : Int) * (344998709773881436867979438518133069229657080654171509355218076398879189283454970566003361423868974911974401 : Int) * (320532560399700404591053155767478580283081841146606497728383404374906250524520040916835222204683340315188048575411340230712890625 : Int) = (315720120684944138040198927160596961429958333386390285455780575657353722573717462709127827315966725227972588263435007 : Int) * 7674800385 * 41764286277225489636112947029758947962928920026446589819467129290673564603012152597742803991466071246254054668212890625 := rfl
  have hBridge32 : ((-q11EdgeS002G026082P03LogY) * q11EdgeS002G026082P03LogP6) = N3.frac (315720120684944138040198927160596961429958333386390285455780575657353722573717462709127827315966725227972588263435007) (320532560399700404591053155767478580283081841146606497728383404374906250524520040916835222204683340315188048575411340230712890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (7674800385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (7674800385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (58902560949596148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-915134207 : Int) * (-915134207 : Int) * (58902560949596148225 : Int) = (837470616821518849 : Int) * 7674800385 * 7674800385 := rfl
  have hBridge37 : (q11EdgeS002G026082P03LogY * q11EdgeS002G026082P03LogY) = N3.frac (837470616821518849) (58902560949596148225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G026082P03LogY ^ 2) = (q11EdgeS002G026082P03LogY * q11EdgeS002G026082P03LogY) := pow_two q11EdgeS002G026082P03LogY
  have hBridge39 : (q11EdgeS002G026082P03LogY ^ 2) = N3.frac (837470616821518849) (58902560949596148225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (58902560949596148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (58902560949596148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 58902560949596148225 - (837470616821518849 : Int) * 1) * (58902560949596148225 : Int) = (58065090332774629376 : Int) * 1 * 58902560949596148225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G026082P03LogY ^ 2)) = N3.frac (58065090332774629376) (58902560949596148225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (320532560399700404591053155767478580283081841146606497728383404374906250524520040916835222204683340315188048575411340230712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (58902560949596148225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (315975261077875954824829052890839589553173552138159638570606375417393398279671888280626775487744997721043551678732697600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (58065090332774629376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (315720120684944138040198927160596961429958333386390285455780575657353722573717462709127827315966725227972588263435007 : Int) * 58902560949596148225 * (315975261077875954824829052890839589553173552138159638570606375417393398279671888280626775487744997721043551678732697600000000000 : Int) = (315720120684944138040198927160596961429958333386390285455780575657353722573717462709127827315966725227972588263435007 : Int) * 320532560399700404591053155767478580283081841146606497728383404374906250524520040916835222204683340315188048575411340230712890625 * (58065090332774629376 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G026082P03LogY) * q11EdgeS002G026082P03LogP6) / ((1 : Rat) - (q11EdgeS002G026082P03LogY ^ 2))) = N3.frac (315720120684944138040198927160596961429958333386390285455780575657353722573717462709127827315966725227972588263435007) (315975261077875954824829052890839589553173552138159638570606375417393398279671888280626775487744997721043551678732697600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (315975261077875954824829052890839589553173552138159638570606375417393398279671888280626775487744997721043551678732697600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (157987630538937977412414526445419794776586776069079819285303187708696699139835944140313387743872498860521775839366348800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (315720120684944138040198927160596961429958333386390285455780575657353722573717462709127827315966725227972588263435007 : Int) * (157987630538937977412414526445419794776586776069079819285303187708696699139835944140313387743872498860521775839366348800000000000 : Int) = (315720120684944138040198927160596961429958333386390285455780575657353722573717462709127827315966725227972588263435007 : Int) * 1 * 315975261077875954824829052890839589553173552138159638570606375417393398279671888280626775487744997721043551678732697600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G026082P03LogY) * q11EdgeS002G026082P03LogP6) / ((1 : Rat) - (q11EdgeS002G026082P03LogY ^ 2)))) = N3.frac (315720120684944138040198927160596961429958333386390285455780575657353722573717462709127827315966725227972588263435007) (157987630538937977412414526445419794776586776069079819285303187708696699139835944140313387743872498860521775839366348800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G026082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G026082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G026082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G026082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((865237270785 : Int) * 4294967296 - (3379833089 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 4294967296 := rfl
  have hBridge71 : (q11EdgeS002G026082P03LogUp - q11EdgeS002G026082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (865237270784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3379833089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 4294967296 * (865237270784 : Int) = (1 : Int) * 1099511627776 * (3379833089 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G026082P03LogUp - q11EdgeS002G026082P03LogDown) / q11EdgeS002G026082P03LogDown) = N3.frac (1) (865237270784) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (6651018426881938825062750654159897194978288825349653819101879441076958173379452635977013664428091306982421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (157987630538937977412414526445419794776586776069079819285303187708696699139835944140313387743872498860521775839366348800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (347572787185663550307311958179923548508490907351975602427667012959132738107639077108689453036519497493147906846605967360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1593701170434327806445898470080225163685874228100566167500464559340417780390490584781128551596359814784738104 : Int) * 157987630538937977412414526445419794776586776069079819285303187708696699139835944140313387743872498860521775839366348800000000000 - (315720120684944138040198927160596961429958333386390285455780575657353722573717462709127827315966725227972588263435007 : Int) * 6651018426881938825062750654159897194978288825349653819101879441076958173379452635977013664428091306982421875) * (347572787185663550307311958179923548508490907351975602427667012959132738107639077108689453036519497493147906846605967360000000000 : Int) = (-83284562182940693813854944684104395313114948669127978852077045101081893454920459341985610517792933759009658031330068696022005809 : Int) * 6651018426881938825062750654159897194978288825349653819101879441076958173379452635977013664428091306982421875 * 157987630538937977412414526445419794776586776069079819285303187708696699139835944140313387743872498860521775839366348800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G026082P03LogY * q11EdgeS002G026082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G026082P03LogY) * q11EdgeS002G026082P03LogP6) / ((1 : Rat) - (q11EdgeS002G026082P03LogY ^ 2))))) = N3.frac (-83284562182940693813854944684104395313114948669127978852077045101081893454920459341985610517792933759009658031330068696022005809) (347572787185663550307311958179923548508490907351975602427667012959132738107639077108689453036519497493147906846605967360000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G026082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (347572787185663550307311958179923548508490907351975602427667012959132738107639077108689453036519497493147906846605967360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (16971327499299978042349216708004079517016157585545683712288428367145153227912064311947727199048803588532612638994432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-83284562182940693813854944684104395313114948669127978852077045101081893454920459341985610517792933759009658031330068696022005809 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 347572787185663550307311958179923548508490907351975602427667012959132738107639077108689453036519497493147906846605967360000000000) * (16971327499299978042349216708004079517016157585545683712288428367145153227912064311947727199048803588532612638994432000000000000000000000 : Int) = (19460626600159592898728458413469363522294693328036202811956355496943393346716217080112718036337392318631456265870766116729854789567754163 : Int) * 347572787185663550307311958179923548508490907351975602427667012959132738107639077108689453036519497493147906846605967360000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G026082P03LogY * q11EdgeS002G026082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G026082P03LogY) * q11EdgeS002G026082P03LogP6) / ((1 : Rat) - (q11EdgeS002G026082P03LogY ^ 2))))) + ((q11EdgeS002G026082P03LogK : Rat) * L2.lo)) = N3.frac (19460626600159592898728458413469363522294693328036202811956355496943393346716217080112718036337392318631456265870766116729854789567754163) (16971327499299978042349216708004079517016157585545683712288428367145153227912064311947727199048803588532612638994432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (6651018426881938825062750654159897194978288825349653819101879441076958173379452635977013664428091306982421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (157987630538937977412414526445419794776586776069079819285303187708696699139835944140313387743872498860521775839366348800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1737863935928317751536559790899617742542454536759878012138335064795663690538195385543447265182597487465739534233029836800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1593701170434327806445898470080225163685874228100566167500464559340417780390490584781128551596359814784738104 : Int) * 157987630538937977412414526445419794776586776069079819285303187708696699139835944140313387743872498860521775839366348800000000000 + (315720120684944138040198927160596961429958333386390285455780575657353722573717462709127827315966725227972588263435007 : Int) * 6651018426881938825062750654159897194978288825349653819101879441076958173379452635977013664428091306982421875) * (1737863935928317751536559790899617742542454536759878012138335064795663690538195385543447265182597487465739534233029836800000000000 : Int) = (-416422810907757626414205952383637600168041610194180810925884639225382294610140514813306268409363856594097022201634946538314458891 : Int) * 6651018426881938825062750654159897194978288825349653819101879441076958173379452635977013664428091306982421875 * 157987630538937977412414526445419794776586776069079819285303187708696699139835944140313387743872498860521775839366348800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G026082P03LogY * q11EdgeS002G026082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G026082P03LogY) * q11EdgeS002G026082P03LogP6) / ((1 : Rat) - (q11EdgeS002G026082P03LogY ^ 2))))) = N3.frac (-416422810907757626414205952383637600168041610194180810925884639225382294610140514813306268409363856594097022201634946538314458891) (1737863935928317751536559790899617742542454536759878012138335064795663690538195385543447265182597487465739534233029836800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1737863935928317751536559790899617742542454536759878012138335064795663690538195385543447265182597487465739534233029836800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (865237270784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1737863935928317751536559790899617742542454536759878012138335064795663690538195385543447265182597487465739534233029836800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-416422810907757626414205952383637600168041610194180810925884639225382294610140514813306268409363856594097022201634946538314458891 : Int) * 865237270784 + (1 : Int) * 1737863935928317751536559790899617742542454536759878012138335064795663690538195385543447265182597487465739534233029836800000000000) * (1737863935928317751536559790899617742542454536759878012138335064795663690538195385543447265182597487465739534233029836800000000000 : Int) = (-416422810905749086104385939488634048505019936106177803321085645707712945777140181615146722926323853467001913323785551338314458891 : Int) * 1737863935928317751536559790899617742542454536759878012138335064795663690538195385543447265182597487465739534233029836800000000000 * 865237270784 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G026082P03LogY * q11EdgeS002G026082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G026082P03LogY) * q11EdgeS002G026082P03LogP6) / ((1 : Rat) - (q11EdgeS002G026082P03LogY ^ 2))))) + ((q11EdgeS002G026082P03LogUp - q11EdgeS002G026082P03LogDown) / q11EdgeS002G026082P03LogDown)) = N3.frac (-416422810905749086104385939488634048505019936106177803321085645707712945777140181615146722926323853467001913323785551338314458891) (1737863935928317751536559790899617742542454536759878012138335064795663690538195385543447265182597487465739534233029836800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G026082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1737863935928317751536559790899617742542454536759878012138335064795663690538195385543447265182597487465739534233029836800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (16971327499299978042349216708004079517016157585545683712288428367145153227912064311947727199048803588532612638994432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-416422810905749086104385939488634048505019936106177803321085645707712945777140181615146722926323853467001913323785551338314458891 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1737863935928317751536559790899617742542454536759878012138335064795663690538195385543447265182597487465739534233029836800000000000) * (16971327499299978042349216708004079517016157585545683712288428367145153227912064311947727199048803588532612638994432000000000000000000000 : Int) = (19460626600247038044903893099052806525845747300900082952819485271076364806889447404569482265279943159443304619027308959666642379630899277 : Int) * 1737863935928317751536559790899617742542454536759878012138335064795663690538195385543447265182597487465739534233029836800000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G026082P03LogY * q11EdgeS002G026082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G026082P03LogY) * q11EdgeS002G026082P03LogP6) / ((1 : Rat) - (q11EdgeS002G026082P03LogY ^ 2))))) + ((q11EdgeS002G026082P03LogUp - q11EdgeS002G026082P03LogDown) / q11EdgeS002G026082P03LogDown)) + ((q11EdgeS002G026082P03LogK : Rat) * L2.hi)) = N3.frac (19460626600247038044903893099052806525845747300900082952819485271076364806889447404569482265279943159443304619027308959666642379630899277) (16971327499299978042349216708004079517016157585545683712288428367145153227912064311947727199048803588532612638994432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (16971327499299978042349216708004079517016157585545683712288428367145153227912064311947727199048803588532612638994432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1260784416043 : Int) * 16971327499299978042349216708004079517016157585545683712288428367145153227912064311947727199048803588532612638994432000000000000000000000 ≤ (19460626600159592898728458413469363522294693328036202811956355496943393346716217080112718036337392318631456265870766116729854789567754163 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2968382056438119729440091981961404587932434535458285455417791706127694398032581099226687967698454209204567209356489733751323200730431488 rfl
  have hInt115 : (19460626600159592898728458413469363522294693328036202811956355496943393346716217080112718036337392318631456265870766116729854789567754163 : Int) * 1099511627776 < ((1260784416043 : Int)+1) * 16971327499299978042349216708004079517016157585545683712288428367145153227912064311947727199048803588532612638994432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14002945442861858312909124726042674929083723050087398256870636661017458829879483212721039231350349379328045429637942266248676799269568511 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G026082P03LogY * q11EdgeS002G026082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G026082P03LogY) * q11EdgeS002G026082P03LogP6) / ((1 : Rat) - (q11EdgeS002G026082P03LogY ^ 2))))) + ((q11EdgeS002G026082P03LogK : Rat) * L2.lo))) = N3.frac (1260784416043) 1099511627776 := root129_rdn_cert (1260784416043 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (16971327499299978042349216708004079517016157585545683712288428367145153227912064311947727199048803588532612638994432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1260784416049 : Int)-1) * 16971327499299978042349216708004079517016157585545683712288428367145153227912064311947727199048803588532612638994432000000000000000000000 < (19460626600247038044903893099052806525845747300900082952819485271076364806889447404569482265279943159443304619027308959666642379630899277 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14258699572400681527916185550878909026848232763509858472850319117221957242093719837961658143127272392956832996494357156436210120971517951 rfl
  have hInt119 : (19460626600247038044903893099052806525845747300900082952819485271076364806889447404569482265279943159443304619027308959666642379630899277 : Int) * 1099511627776 ≤ (1260784416049 : Int) * 16971327499299978042349216708004079517016157585545683712288428367145153227912064311947727199048803588532612638994432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2712627926899296514433031157125170490167924822035825239438109249923195985818344473986069055921531195575779642500074843563789879028482048 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G026082P03LogY * q11EdgeS002G026082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G026082P03LogY) * q11EdgeS002G026082P03LogP6) / ((1 : Rat) - (q11EdgeS002G026082P03LogY ^ 2))))) + ((q11EdgeS002G026082P03LogUp - q11EdgeS002G026082P03LogDown) / q11EdgeS002G026082P03LogDown)) + ((q11EdgeS002G026082P03LogK : Rat) * L2.hi))) = N3.frac (1260784416049) 1099511627776 := root129_rup_cert (1260784416049 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G026082P03LogPositive.lo = N3.frac (1260784416043) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G026082P03LogPositive.hi = N3.frac (1260784416049) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1260784416043 : Int) * 1099511627776 = (1260784416043 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G026082P03LogY * q11EdgeS002G026082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G026082P03LogY) * q11EdgeS002G026082P03LogP6) / ((1 : Rat) - (q11EdgeS002G026082P03LogY ^ 2))))) + ((q11EdgeS002G026082P03LogK : Rat) * L2.lo))) = q11EdgeS002G026082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1260784416049 : Int) * 1099511627776 = (1260784416049 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G026082P03LogY * q11EdgeS002G026082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G026082P03LogY) * q11EdgeS002G026082P03LogP6) / ((1 : Rat) - (q11EdgeS002G026082P03LogY ^ 2))))) + ((q11EdgeS002G026082P03LogUp - q11EdgeS002G026082P03LogDown) / q11EdgeS002G026082P03LogDown)) + ((q11EdgeS002G026082P03LogK : Rat) * L2.hi))) = q11EdgeS002G026082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G026082P03LogValue : QI := ⟨((1260784416043 : Rat) / 1099511627776), ((1260784416049 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G026082P03LogValue_exact : logI q11EdgeS002G026082P03LogArgument = q11EdgeS002G026082P03LogValue := by
  refine q11LogI082_exact q11EdgeS002G026082P03LogArgument q11EdgeS002G026082P03LogK q11EdgeS002G026082P03LogPositive q11EdgeS002G026082P03LogValue q11EdgeS002G026082P03LogK_exact q11EdgeS002G026082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P03LogArgument = N3.frac (4984451778736414613956261614126865391552401) (1583514393642356167753238127247273501562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1583514393642356167753238127247273501562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1583514393642356167753238127247273501562499 rfl
  have hInt7 : (0 : Int) * 1583514393642356167753238127247273501562500 < (4984451778736414613956261614126865391552401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4984451778736414613956261614126865391552400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G026082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G026082P03LogPositive.lo = N3.frac (1260784416043) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G026082P03LogPositive.hi = N3.frac (1260784416049) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G026082P03LogValue.lo = N3.frac (1260784416043) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G026082P03LogValue.hi = N3.frac (1260784416049) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1260784416043 : Int) * 1099511627776 = (1260784416043 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G026082P03LogPositive.lo = q11EdgeS002G026082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1260784416049 : Int) * 1099511627776 = (1260784416049 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G026082P03LogPositive.hi = q11EdgeS002G026082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G026082P03AtanMagnitude : Rat := ((2220255619962859524951 : Rat) / 234343254137500000000)
def q11EdgeS002G026082P03AtanReduced : Rat := ((234343254137500000000 : Rat) / 2220255619962859524951)
def q11EdgeS002G026082P03AtanRatio : Rat := ((234343254137500000000 : Rat) / 2220255619962859524951)
def q11EdgeS002G026082P03AtanDown : Rat := ((116051111637 : Rat) / 1099511627776)
def q11EdgeS002G026082P03AtanUp : Rat := ((58025555819 : Rat) / 549755813888)
def q11EdgeS002G026082P03AtanIndex : Nat := 0
theorem q11EdgeS002G026082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G026082P03AtanArgument = q11EdgeS002G026082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G026082P03AtanArgument = N3.frac (2220255619962859524951) (234343254137500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (234343254137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 234343254137499999999 rfl
  have hInt5 : (0 : Int) * 234343254137500000000 ≤ (2220255619962859524951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2220255619962859524951 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G026082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G026082P03AtanMagnitude = N3.frac (2220255619962859524951) (234343254137500000000) := rfl
  have hInt8 : (234343254137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (234343254137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2220255619962859524951 : Int) * 234343254137500000000 = (2220255619962859524951 : Int) * 234343254137500000000 := rfl
  have hBridge11 : q11EdgeS002G026082P03AtanArgument = q11EdgeS002G026082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G026082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G026082P03AtanMagnitude = q11EdgeS002G026082P03AtanReduced := by
  have hBridge1 : q11EdgeS002G026082P03AtanMagnitude = N3.frac (2220255619962859524951) (234343254137500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (234343254137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 234343254137499999999 rfl
  have hInt5 : (1 : Int) * 234343254137500000000 < (2220255619962859524951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1985912365825359524950 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G026082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (234343254137500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2220255619962859524951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2220255619962859524951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 234343254137500000000 * (2220255619962859524951 : Int) = (234343254137500000000 : Int) * 1 * (2220255619962859524951 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G026082P03AtanMagnitude) = N3.frac (234343254137500000000) (2220255619962859524951) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G026082P03AtanReduced = N3.frac (234343254137500000000) (2220255619962859524951) := rfl
  have hInt14 : (2220255619962859524951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2220255619962859524951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (234343254137500000000 : Int) * 2220255619962859524951 = (234343254137500000000 : Int) * 2220255619962859524951 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G026082P03AtanMagnitude) = q11EdgeS002G026082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G026082P03AtanIndex_exact : atIdx q11EdgeS002G026082P03AtanReduced = q11EdgeS002G026082P03AtanIndex := by
  have hBridge1 : q11EdgeS002G026082P03AtanReduced = N3.frac (234343254137500000000) (2220255619962859524951) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2220255619962859524951 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2220255619962859524950 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (234343254137500000000 : Int) * 8 < (1 : Int) * 2220255619962859524951 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 345509586862859524950 rfl
  have hBridge13 : q11EdgeS002G026082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G026082P03AtanIndex]
theorem q11EdgeS002G026082P03AtanRatio_exact : (q11EdgeS002G026082P03AtanReduced - (q11EdgeS002G026082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G026082P03AtanReduced * ((q11EdgeS002G026082P03AtanIndex : Rat) / 4)) = q11EdgeS002G026082P03AtanRatio := by
  have hBridge1 : q11EdgeS002G026082P03AtanReduced = N3.frac (234343254137500000000) (2220255619962859524951) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G026082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G026082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G026082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G026082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2220255619962859524951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2220255619962859524951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((234343254137500000000 : Int) * 1 - (0 : Int) * 2220255619962859524951) * (2220255619962859524951 : Int) = (234343254137500000000 : Int) * 2220255619962859524951 * 1 := rfl
  have hBridge16 : (q11EdgeS002G026082P03AtanReduced - ((q11EdgeS002G026082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (234343254137500000000) (2220255619962859524951) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2220255619962859524951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (234343254137500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2220255619962859524951 * 1 := rfl
  have hBridge22 : (q11EdgeS002G026082P03AtanReduced * ((q11EdgeS002G026082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G026082P03AtanReduced * ((q11EdgeS002G026082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2220255619962859524951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2220255619962859524951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (234343254137500000000 : Int) * 1 * (2220255619962859524951 : Int) = (234343254137500000000 : Int) * 2220255619962859524951 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G026082P03AtanReduced - ((q11EdgeS002G026082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G026082P03AtanReduced * ((q11EdgeS002G026082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (234343254137500000000) (2220255619962859524951) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G026082P03AtanRatio = N3.frac (234343254137500000000) (2220255619962859524951) := rfl
  have hInt35 : (2220255619962859524951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2220255619962859524951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (234343254137500000000 : Int) * 2220255619962859524951 = (234343254137500000000 : Int) * 2220255619962859524951 := rfl
  have hBridge38 : ((q11EdgeS002G026082P03AtanReduced - ((q11EdgeS002G026082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G026082P03AtanReduced * ((q11EdgeS002G026082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G026082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G026082P03AtanDown_exact : rdn q11EdgeS002G026082P03AtanRatio = q11EdgeS002G026082P03AtanDown := by
  have hBridge1 : q11EdgeS002G026082P03AtanRatio = N3.frac (234343254137500000000) (2220255619962859524951) := rfl
  have hInt2 : 0 < (2220255619962859524951 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (116051111637 : Int) * 2220255619962859524951 ≤ (234343254137500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61015399362712045213 rfl
  have hInt4 : (234343254137500000000 : Int) * 1099511627776 < ((116051111637 : Int)+1) * 2220255619962859524951 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2159240220600147479737 rfl
  have hBridge5 : (rdn q11EdgeS002G026082P03AtanRatio) = N3.frac (116051111637) 1099511627776 := root129_rdn_cert (116051111637 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G026082P03AtanDown = N3.frac (116051111637) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (116051111637 : Int) * 1099511627776 = (116051111637 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G026082P03AtanRatio) = q11EdgeS002G026082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G026082P03AtanUp_exact : rup q11EdgeS002G026082P03AtanRatio = q11EdgeS002G026082P03AtanUp := by
  have hBridge1 : q11EdgeS002G026082P03AtanRatio = N3.frac (234343254137500000000) (2220255619962859524951) := rfl
  have hInt2 : 0 < (2220255619962859524951 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((116051111638 : Int)-1) * 2220255619962859524951 < (234343254137500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61015399362712045212 rfl
  have hInt4 : (234343254137500000000 : Int) * 1099511627776 ≤ (116051111638 : Int) * 2220255619962859524951 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2159240220600147479738 rfl
  have hBridge5 : (rup q11EdgeS002G026082P03AtanRatio) = N3.frac (116051111638) 1099511627776 := root129_rup_cert (116051111638 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G026082P03AtanUp = N3.frac (58025555819) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (116051111638 : Int) * 549755813888 = (58025555819 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G026082P03AtanRatio) = q11EdgeS002G026082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G026082P03AtanH0 : Rat := ((990498897560322518722340648945539335928566208654855476882172068936536850992292316268995087488761715640929322119085023982357 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G026082P03AtanH1 : Rat := ((816901578350859523512099363819129884096311871953797501032667826070323824659353879066342376218082761 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G026082P03AtanH2 : Rat := ((134973937242606052135544529626110186812778131126050574715726878979277595557 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G026082P03AtanH3 : Rat := ((15938489181093216144721326731140707418348035145431 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G026082P03AtanH4 : Rat := ((13176973271151269990390015 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G026082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G026082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G026082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G026082P03AtanP1 : Rat := ((13467860512183436819769 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G026082P03AtanP2 : Rat := ((181383266775629905146861201190302964589213361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G026082P03AtanP3 : Rat := ((2442844536178339933070351200927640037746405378940558752423243733609 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G026082P03AtanP4 : Rat := ((32899889466199327407217538399289382569757098684192543337401320014856516400576392780916321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G026082P03AtanP5 : Rat := ((443091122197025731403055656840659950033218998028647736000076505146237938273591101574872511142485451877947549849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G026082P03AtanP6 : Rat := ((5967489427936368758134831401301784541092039283003490827337919013685418641075912899006289382162151883767082598333338249975286156164881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G026082P03AtanH6_exact : hsum (-q11EdgeS002G026082P03AtanDown ^ 2) 6 0 = q11EdgeS002G026082P03AtanH6 := by
  have hBridge1 : q11EdgeS002G026082P03AtanDown = N3.frac (116051111637) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (116051111637 : Int) * (116051111637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13467860512183436819769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082P03AtanDown * q11EdgeS002G026082P03AtanDown) = N3.frac (13467860512183436819769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P03AtanDown ^ 2) = (q11EdgeS002G026082P03AtanDown * q11EdgeS002G026082P03AtanDown) := pow_two q11EdgeS002G026082P03AtanDown
  have hBridge8 : (q11EdgeS002G026082P03AtanDown ^ 2) = N3.frac (13467860512183436819769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P03AtanDown ^ 2)) = N3.frac (-13467860512183436819769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13467860512183436819769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G026082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G026082P03AtanH5_exact : hsum (-q11EdgeS002G026082P03AtanDown ^ 2) 5 1 = q11EdgeS002G026082P03AtanH5 := by
  have hBridge1 : q11EdgeS002G026082P03AtanDown = N3.frac (116051111637) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (116051111637 : Int) * (116051111637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13467860512183436819769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082P03AtanDown * q11EdgeS002G026082P03AtanDown) = N3.frac (13467860512183436819769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P03AtanDown ^ 2) = (q11EdgeS002G026082P03AtanDown * q11EdgeS002G026082P03AtanDown) := pow_two q11EdgeS002G026082P03AtanDown
  have hBridge8 : (q11EdgeS002G026082P03AtanDown ^ 2) = N3.frac (13467860512183436819769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P03AtanDown ^ 2)) = N3.frac (-13467860512183436819769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13467860512183436819769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-13467860512183436819769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G026082P03AtanDown ^ 2)) * q11EdgeS002G026082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G026082P03AtanDown ^ 2)) * q11EdgeS002G026082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G026082P03AtanDown ^ 2)) * q11EdgeS002G026082P03AtanH6)) = q11EdgeS002G026082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082P03AtanDown ^ 2) 5 0 q11EdgeS002G026082P03AtanH6 q11EdgeS002G026082P03AtanH5 q11EdgeS002G026082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d4fcefc0447a4341 : q11EdgeS002G026082P03AtanH4 = N3.frac (13176973271151269990390015) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G026082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P03AtanH4_exact : hsum (-q11EdgeS002G026082P03AtanDown ^ 2) 4 2 = q11EdgeS002G026082P03AtanH4 := by
  have hBridge1 : q11EdgeS002G026082P03AtanDown = N3.frac (116051111637) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (116051111637 : Int) * (116051111637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13467860512183436819769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082P03AtanDown * q11EdgeS002G026082P03AtanDown) = N3.frac (13467860512183436819769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P03AtanDown ^ 2) = (q11EdgeS002G026082P03AtanDown * q11EdgeS002G026082P03AtanDown) := pow_two q11EdgeS002G026082P03AtanDown
  have hBridge8 : (q11EdgeS002G026082P03AtanDown ^ 2) = N3.frac (13467860512183436819769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P03AtanDown ^ 2)) = N3.frac (-13467860512183436819769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13467860512183436819769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P03AtanH4 = N3.frac (13176973271151269990390015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d4fcefc0447a4341
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13467860512183436819769 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-13467860512183436819769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G026082P03AtanDown ^ 2)) * q11EdgeS002G026082P03AtanH5) = N3.frac (-13467860512183436819769) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-13467860512183436819769 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13176973271151269990390015 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G026082P03AtanDown ^ 2)) * q11EdgeS002G026082P03AtanH5)) = N3.frac (13176973271151269990390015) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13176973271151269990390015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13176973271151269990390015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G026082P03AtanDown ^ 2)) * q11EdgeS002G026082P03AtanH5)) = q11EdgeS002G026082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082P03AtanDown ^ 2) 4 1 q11EdgeS002G026082P03AtanH5 q11EdgeS002G026082P03AtanH4 q11EdgeS002G026082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_74fac1060c17f46a : q11EdgeS002G026082P03AtanH3 = N3.frac (15938489181093216144721326731140707418348035145431) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G026082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P03AtanH3_exact : hsum (-q11EdgeS002G026082P03AtanDown ^ 2) 3 3 = q11EdgeS002G026082P03AtanH3 := by
  have hBridge1 : q11EdgeS002G026082P03AtanDown = N3.frac (116051111637) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (116051111637 : Int) * (116051111637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13467860512183436819769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082P03AtanDown * q11EdgeS002G026082P03AtanDown) = N3.frac (13467860512183436819769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P03AtanDown ^ 2) = (q11EdgeS002G026082P03AtanDown * q11EdgeS002G026082P03AtanDown) := pow_two q11EdgeS002G026082P03AtanDown
  have hBridge8 : (q11EdgeS002G026082P03AtanDown ^ 2) = N3.frac (13467860512183436819769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P03AtanDown ^ 2)) = N3.frac (-13467860512183436819769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13467860512183436819769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P03AtanH3 = N3.frac (15938489181093216144721326731140707418348035145431) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_74fac1060c17f46a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082P03AtanH4 = N3.frac (13176973271151269990390015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d4fcefc0447a4341
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13467860512183436819769 : Int) * (13176973271151269990390015 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-19718404220959422217029489819772256838174689615 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082P03AtanDown ^ 2)) * q11EdgeS002G026082P03AtanH4) = N3.frac (-19718404220959422217029489819772256838174689615) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-19718404220959422217029489819772256838174689615 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15938489181093216144721326731140707418348035145431 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G026082P03AtanDown ^ 2)) * q11EdgeS002G026082P03AtanH4)) = N3.frac (15938489181093216144721326731140707418348035145431) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15938489181093216144721326731140707418348035145431 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15938489181093216144721326731140707418348035145431 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G026082P03AtanDown ^ 2)) * q11EdgeS002G026082P03AtanH4)) = q11EdgeS002G026082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082P03AtanDown ^ 2) 3 2 q11EdgeS002G026082P03AtanH4 q11EdgeS002G026082P03AtanH3 q11EdgeS002G026082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d91649bfaafab1ca : q11EdgeS002G026082P03AtanH2 = N3.frac (134973937242606052135544529626110186812778131126050574715726878979277595557) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G026082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P03AtanH2_exact : hsum (-q11EdgeS002G026082P03AtanDown ^ 2) 2 4 = q11EdgeS002G026082P03AtanH2 := by
  have hBridge1 : q11EdgeS002G026082P03AtanDown = N3.frac (116051111637) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (116051111637 : Int) * (116051111637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13467860512183436819769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082P03AtanDown * q11EdgeS002G026082P03AtanDown) = N3.frac (13467860512183436819769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P03AtanDown ^ 2) = (q11EdgeS002G026082P03AtanDown * q11EdgeS002G026082P03AtanDown) := pow_two q11EdgeS002G026082P03AtanDown
  have hBridge8 : (q11EdgeS002G026082P03AtanDown ^ 2) = N3.frac (13467860512183436819769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P03AtanDown ^ 2)) = N3.frac (-13467860512183436819769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13467860512183436819769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P03AtanH2 = N3.frac (134973937242606052135544529626110186812778131126050574715726878979277595557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d91649bfaafab1ca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082P03AtanH3 = N3.frac (15938489181093216144721326731140707418348035145431) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_74fac1060c17f46a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-13467860512183436819769 : Int) * (15938489181093216144721326731140707418348035145431 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-214657349065908248473875586218907781187625786674417011927359704050825439 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082P03AtanDown ^ 2)) * q11EdgeS002G026082P03AtanH3) = N3.frac (-214657349065908248473875586218907781187625786674417011927359704050825439) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-214657349065908248473875586218907781187625786674417011927359704050825439 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (134973937242606052135544529626110186812778131126050574715726878979277595557 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G026082P03AtanDown ^ 2)) * q11EdgeS002G026082P03AtanH3)) = N3.frac (134973937242606052135544529626110186812778131126050574715726878979277595557) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (134973937242606052135544529626110186812778131126050574715726878979277595557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (134973937242606052135544529626110186812778131126050574715726878979277595557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G026082P03AtanDown ^ 2)) * q11EdgeS002G026082P03AtanH3)) = q11EdgeS002G026082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082P03AtanDown ^ 2) 2 3 q11EdgeS002G026082P03AtanH3 q11EdgeS002G026082P03AtanH2 q11EdgeS002G026082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b3354642ab47f0b1 : q11EdgeS002G026082P03AtanH1 = N3.frac (816901578350859523512099363819129884096311871953797501032667826070323824659353879066342376218082761) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G026082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P03AtanH1_exact : hsum (-q11EdgeS002G026082P03AtanDown ^ 2) 1 5 = q11EdgeS002G026082P03AtanH1 := by
  have hBridge1 : q11EdgeS002G026082P03AtanDown = N3.frac (116051111637) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (116051111637 : Int) * (116051111637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13467860512183436819769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082P03AtanDown * q11EdgeS002G026082P03AtanDown) = N3.frac (13467860512183436819769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P03AtanDown ^ 2) = (q11EdgeS002G026082P03AtanDown * q11EdgeS002G026082P03AtanDown) := pow_two q11EdgeS002G026082P03AtanDown
  have hBridge8 : (q11EdgeS002G026082P03AtanDown ^ 2) = N3.frac (13467860512183436819769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P03AtanDown ^ 2)) = N3.frac (-13467860512183436819769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13467860512183436819769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P03AtanH1 = N3.frac (816901578350859523512099363819129884096311871953797501032667826070323824659353879066342376218082761) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b3354642ab47f0b1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082P03AtanH2 = N3.frac (134973937242606052135544529626110186812778131126050574715726878979277595557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d91649bfaafab1ca
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-13467860512183436819769 : Int) * (134973937242606052135544529626110186812778131126050574715726878979277595557 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1817810159563619403327997685382560008576456384504605132314397647076923255397577564166009084166333 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082P03AtanDown ^ 2)) * q11EdgeS002G026082P03AtanH2) = N3.frac (-1817810159563619403327997685382560008576456384504605132314397647076923255397577564166009084166333) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1817810159563619403327997685382560008576456384504605132314397647076923255397577564166009084166333 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (816901578350859523512099363819129884096311871953797501032667826070323824659353879066342376218082761 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G026082P03AtanDown ^ 2)) * q11EdgeS002G026082P03AtanH2)) = N3.frac (816901578350859523512099363819129884096311871953797501032667826070323824659353879066342376218082761) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (816901578350859523512099363819129884096311871953797501032667826070323824659353879066342376218082761 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (816901578350859523512099363819129884096311871953797501032667826070323824659353879066342376218082761 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G026082P03AtanDown ^ 2)) * q11EdgeS002G026082P03AtanH2)) = q11EdgeS002G026082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082P03AtanDown ^ 2) 1 4 q11EdgeS002G026082P03AtanH2 q11EdgeS002G026082P03AtanH1 q11EdgeS002G026082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5ccf9641347eb76e : q11EdgeS002G026082P03AtanH0 = N3.frac (990498897560322518722340648945539335928566208654855476882172068936536850992292316268995087488761715640929322119085023982357) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G026082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P03AtanH0_exact : hsum (-q11EdgeS002G026082P03AtanDown ^ 2) 0 6 = q11EdgeS002G026082P03AtanH0 := by
  have hBridge1 : q11EdgeS002G026082P03AtanDown = N3.frac (116051111637) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (116051111637 : Int) * (116051111637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13467860512183436819769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082P03AtanDown * q11EdgeS002G026082P03AtanDown) = N3.frac (13467860512183436819769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P03AtanDown ^ 2) = (q11EdgeS002G026082P03AtanDown * q11EdgeS002G026082P03AtanDown) := pow_two q11EdgeS002G026082P03AtanDown
  have hBridge8 : (q11EdgeS002G026082P03AtanDown ^ 2) = N3.frac (13467860512183436819769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P03AtanDown ^ 2)) = N3.frac (-13467860512183436819769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13467860512183436819769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P03AtanH0 = N3.frac (990498897560322518722340648945539335928566208654855476882172068936536850992292316268995087488761715640929322119085023982357) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5ccf9641347eb76e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082P03AtanH1 = N3.frac (816901578350859523512099363819129884096311871953797501032667826070323824659353879066342376218082761) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b3354642ab47f0b1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-13467860512183436819769 : Int) * (816901578350859523512099363819129884096311871953797501032667826070323824659353879066342376218082761 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-3667305503137288295188232275620235688370521584395575557631783331612483484191543663418373524091349461893399090422760967403 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082P03AtanDown ^ 2)) * q11EdgeS002G026082P03AtanH1) = N3.frac (-3667305503137288295188232275620235688370521584395575557631783331612483484191543663418373524091349461893399090422760967403) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-3667305503137288295188232275620235688370521584395575557631783331612483484191543663418373524091349461893399090422760967403 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (990498897560322518722340648945539335928566208654855476882172068936536850992292316268995087488761715640929322119085023982357 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G026082P03AtanDown ^ 2)) * q11EdgeS002G026082P03AtanH1)) = N3.frac (990498897560322518722340648945539335928566208654855476882172068936536850992292316268995087488761715640929322119085023982357) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (990498897560322518722340648945539335928566208654855476882172068936536850992292316268995087488761715640929322119085023982357 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (990498897560322518722340648945539335928566208654855476882172068936536850992292316268995087488761715640929322119085023982357 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G026082P03AtanDown ^ 2)) * q11EdgeS002G026082P03AtanH1)) = q11EdgeS002G026082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082P03AtanDown ^ 2) 0 5 q11EdgeS002G026082P03AtanH1 q11EdgeS002G026082P03AtanH0 q11EdgeS002G026082P03AtanH1_exact hBridge33
theorem q11EdgeS002G026082P03AtanP0_exact : (q11EdgeS002G026082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G026082P03AtanP0 := by
  have hBridge1 : q11EdgeS002G026082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G026082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c9fc15fe08a6eb8f : q11EdgeS002G026082P03AtanP1 = N3.frac (13467860512183436819769) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G026082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P03AtanP1_exact : (q11EdgeS002G026082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G026082P03AtanP1 := by
  have hBridge1 : q11EdgeS002G026082P03AtanP1 = N3.frac (13467860512183436819769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c9fc15fe08a6eb8f
  have hBridge2 : q11EdgeS002G026082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G026082P03AtanDown = N3.frac (116051111637) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (116051111637 : Int) * (116051111637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13467860512183436819769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082P03AtanDown * q11EdgeS002G026082P03AtanDown) = N3.frac (13467860512183436819769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P03AtanDown ^ 2) = (q11EdgeS002G026082P03AtanDown * q11EdgeS002G026082P03AtanDown) := pow_two q11EdgeS002G026082P03AtanDown
  have hBridge10 : (q11EdgeS002G026082P03AtanDown ^ 2) = N3.frac (13467860512183436819769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13467860512183436819769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13467860512183436819769 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P03AtanP0 * (q11EdgeS002G026082P03AtanDown ^ 2)) = N3.frac (13467860512183436819769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13467860512183436819769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (13467860512183436819769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082P03AtanP0 * (q11EdgeS002G026082P03AtanDown ^ 2)) = q11EdgeS002G026082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P03AtanDown ^ 2) 0 q11EdgeS002G026082P03AtanP0 q11EdgeS002G026082P03AtanP1 q11EdgeS002G026082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a7e8502c862a2bf6 : q11EdgeS002G026082P03AtanP2 = N3.frac (181383266775629905146861201190302964589213361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G026082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P03AtanP2_exact : (q11EdgeS002G026082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G026082P03AtanP2 := by
  have hBridge1 : q11EdgeS002G026082P03AtanP2 = N3.frac (181383266775629905146861201190302964589213361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a7e8502c862a2bf6
  have hBridge2 : q11EdgeS002G026082P03AtanP1 = N3.frac (13467860512183436819769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c9fc15fe08a6eb8f
  have hBridge3 : q11EdgeS002G026082P03AtanDown = N3.frac (116051111637) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (116051111637 : Int) * (116051111637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13467860512183436819769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082P03AtanDown * q11EdgeS002G026082P03AtanDown) = N3.frac (13467860512183436819769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P03AtanDown ^ 2) = (q11EdgeS002G026082P03AtanDown * q11EdgeS002G026082P03AtanDown) := pow_two q11EdgeS002G026082P03AtanDown
  have hBridge10 : (q11EdgeS002G026082P03AtanDown ^ 2) = N3.frac (13467860512183436819769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13467860512183436819769 : Int) * (13467860512183436819769 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (181383266775629905146861201190302964589213361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P03AtanP1 * (q11EdgeS002G026082P03AtanDown ^ 2)) = N3.frac (181383266775629905146861201190302964589213361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (181383266775629905146861201190302964589213361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (181383266775629905146861201190302964589213361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082P03AtanP1 * (q11EdgeS002G026082P03AtanDown ^ 2)) = q11EdgeS002G026082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P03AtanDown ^ 2) 1 q11EdgeS002G026082P03AtanP1 q11EdgeS002G026082P03AtanP2 q11EdgeS002G026082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_643eed97695c515c : q11EdgeS002G026082P03AtanP3 = N3.frac (2442844536178339933070351200927640037746405378940558752423243733609) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G026082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P03AtanP3_exact : (q11EdgeS002G026082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G026082P03AtanP3 := by
  have hBridge1 : q11EdgeS002G026082P03AtanP3 = N3.frac (2442844536178339933070351200927640037746405378940558752423243733609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_643eed97695c515c
  have hBridge2 : q11EdgeS002G026082P03AtanP2 = N3.frac (181383266775629905146861201190302964589213361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a7e8502c862a2bf6
  have hBridge3 : q11EdgeS002G026082P03AtanDown = N3.frac (116051111637) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (116051111637 : Int) * (116051111637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13467860512183436819769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082P03AtanDown * q11EdgeS002G026082P03AtanDown) = N3.frac (13467860512183436819769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P03AtanDown ^ 2) = (q11EdgeS002G026082P03AtanDown * q11EdgeS002G026082P03AtanDown) := pow_two q11EdgeS002G026082P03AtanDown
  have hBridge10 : (q11EdgeS002G026082P03AtanDown ^ 2) = N3.frac (13467860512183436819769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (181383266775629905146861201190302964589213361 : Int) * (13467860512183436819769 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2442844536178339933070351200927640037746405378940558752423243733609 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P03AtanP2 * (q11EdgeS002G026082P03AtanDown ^ 2)) = N3.frac (2442844536178339933070351200927640037746405378940558752423243733609) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2442844536178339933070351200927640037746405378940558752423243733609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2442844536178339933070351200927640037746405378940558752423243733609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082P03AtanP2 * (q11EdgeS002G026082P03AtanDown ^ 2)) = q11EdgeS002G026082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P03AtanDown ^ 2) 2 q11EdgeS002G026082P03AtanP2 q11EdgeS002G026082P03AtanP3 q11EdgeS002G026082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6c115fa72a6b43e2 : q11EdgeS002G026082P03AtanP4 = N3.frac (32899889466199327407217538399289382569757098684192543337401320014856516400576392780916321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G026082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P03AtanP4_exact : (q11EdgeS002G026082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G026082P03AtanP4 := by
  have hBridge1 : q11EdgeS002G026082P03AtanP4 = N3.frac (32899889466199327407217538399289382569757098684192543337401320014856516400576392780916321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6c115fa72a6b43e2
  have hBridge2 : q11EdgeS002G026082P03AtanP3 = N3.frac (2442844536178339933070351200927640037746405378940558752423243733609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_643eed97695c515c
  have hBridge3 : q11EdgeS002G026082P03AtanDown = N3.frac (116051111637) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (116051111637 : Int) * (116051111637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13467860512183436819769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082P03AtanDown * q11EdgeS002G026082P03AtanDown) = N3.frac (13467860512183436819769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P03AtanDown ^ 2) = (q11EdgeS002G026082P03AtanDown * q11EdgeS002G026082P03AtanDown) := pow_two q11EdgeS002G026082P03AtanDown
  have hBridge10 : (q11EdgeS002G026082P03AtanDown ^ 2) = N3.frac (13467860512183436819769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2442844536178339933070351200927640037746405378940558752423243733609 : Int) * (13467860512183436819769 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (32899889466199327407217538399289382569757098684192543337401320014856516400576392780916321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P03AtanP3 * (q11EdgeS002G026082P03AtanDown ^ 2)) = N3.frac (32899889466199327407217538399289382569757098684192543337401320014856516400576392780916321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32899889466199327407217538399289382569757098684192543337401320014856516400576392780916321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (32899889466199327407217538399289382569757098684192543337401320014856516400576392780916321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082P03AtanP3 * (q11EdgeS002G026082P03AtanDown ^ 2)) = q11EdgeS002G026082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P03AtanDown ^ 2) 3 q11EdgeS002G026082P03AtanP3 q11EdgeS002G026082P03AtanP4 q11EdgeS002G026082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6e76c3fc9c8e0eeb : q11EdgeS002G026082P03AtanP5 = N3.frac (443091122197025731403055656840659950033218998028647736000076505146237938273591101574872511142485451877947549849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G026082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P03AtanP5_exact : (q11EdgeS002G026082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G026082P03AtanP5 := by
  have hBridge1 : q11EdgeS002G026082P03AtanP5 = N3.frac (443091122197025731403055656840659950033218998028647736000076505146237938273591101574872511142485451877947549849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6e76c3fc9c8e0eeb
  have hBridge2 : q11EdgeS002G026082P03AtanP4 = N3.frac (32899889466199327407217538399289382569757098684192543337401320014856516400576392780916321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6c115fa72a6b43e2
  have hBridge3 : q11EdgeS002G026082P03AtanDown = N3.frac (116051111637) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (116051111637 : Int) * (116051111637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13467860512183436819769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082P03AtanDown * q11EdgeS002G026082P03AtanDown) = N3.frac (13467860512183436819769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P03AtanDown ^ 2) = (q11EdgeS002G026082P03AtanDown * q11EdgeS002G026082P03AtanDown) := pow_two q11EdgeS002G026082P03AtanDown
  have hBridge10 : (q11EdgeS002G026082P03AtanDown ^ 2) = N3.frac (13467860512183436819769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32899889466199327407217538399289382569757098684192543337401320014856516400576392780916321 : Int) * (13467860512183436819769 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (443091122197025731403055656840659950033218998028647736000076505146237938273591101574872511142485451877947549849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P03AtanP4 * (q11EdgeS002G026082P03AtanDown ^ 2)) = N3.frac (443091122197025731403055656840659950033218998028647736000076505146237938273591101574872511142485451877947549849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (443091122197025731403055656840659950033218998028647736000076505146237938273591101574872511142485451877947549849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (443091122197025731403055656840659950033218998028647736000076505146237938273591101574872511142485451877947549849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082P03AtanP4 * (q11EdgeS002G026082P03AtanDown ^ 2)) = q11EdgeS002G026082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P03AtanDown ^ 2) 4 q11EdgeS002G026082P03AtanP4 q11EdgeS002G026082P03AtanP5 q11EdgeS002G026082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_28dae1e02959e9fc : q11EdgeS002G026082P03AtanP6 = N3.frac (5967489427936368758134831401301784541092039283003490827337919013685418641075912899006289382162151883767082598333338249975286156164881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G026082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P03AtanP6_exact : (q11EdgeS002G026082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G026082P03AtanP6 := by
  have hBridge1 : q11EdgeS002G026082P03AtanP6 = N3.frac (5967489427936368758134831401301784541092039283003490827337919013685418641075912899006289382162151883767082598333338249975286156164881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_28dae1e02959e9fc
  have hBridge2 : q11EdgeS002G026082P03AtanP5 = N3.frac (443091122197025731403055656840659950033218998028647736000076505146237938273591101574872511142485451877947549849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6e76c3fc9c8e0eeb
  have hBridge3 : q11EdgeS002G026082P03AtanDown = N3.frac (116051111637) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (116051111637 : Int) * (116051111637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13467860512183436819769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082P03AtanDown * q11EdgeS002G026082P03AtanDown) = N3.frac (13467860512183436819769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P03AtanDown ^ 2) = (q11EdgeS002G026082P03AtanDown * q11EdgeS002G026082P03AtanDown) := pow_two q11EdgeS002G026082P03AtanDown
  have hBridge10 : (q11EdgeS002G026082P03AtanDown ^ 2) = N3.frac (13467860512183436819769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (443091122197025731403055656840659950033218998028647736000076505146237938273591101574872511142485451877947549849 : Int) * (13467860512183436819769 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5967489427936368758134831401301784541092039283003490827337919013685418641075912899006289382162151883767082598333338249975286156164881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P03AtanP5 * (q11EdgeS002G026082P03AtanDown ^ 2)) = N3.frac (5967489427936368758134831401301784541092039283003490827337919013685418641075912899006289382162151883767082598333338249975286156164881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5967489427936368758134831401301784541092039283003490827337919013685418641075912899006289382162151883767082598333338249975286156164881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5967489427936368758134831401301784541092039283003490827337919013685418641075912899006289382162151883767082598333338249975286156164881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082P03AtanP5 * (q11EdgeS002G026082P03AtanDown ^ 2)) = q11EdgeS002G026082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P03AtanDown ^ 2) 5 q11EdgeS002G026082P03AtanP5 q11EdgeS002G026082P03AtanP6 q11EdgeS002G026082P03AtanP5_exact hBridge19
def q11EdgeS002G026082P03AtanSeries : QI := ⟨((1806534695209944273681520700095719937135604331410507648648214986107879438600480857197599360632287213092251752433089411149146371692140250160382132954409783705947 : Rat) / (5005 * 2 ^ 520)), ((1806534695226101876187833668027692513636274126610356689012090513931940874898260805766518515394247730878584439035162731673467248185619775671231056462314327588517 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G026082P03AtanShifted : QI := ⟨((1806534695209944273681520700095719937135604331410507648648214986107879438600480857197599360632287213092251752433089411149146371692140250160382132954409783705947 : Rat) / (5005 * 2 ^ 520)), ((1806534695226101876187833668027692513636274126610356689012090513931940874898260805766518515394247730878584439035162731673467248185619775671231056462314327588517 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G026082P03AtanPositive : QI := ⟨((480240262488443636158292245879865535950143395071075498840604523095752279867764430467729672884634529149410833663217297613741132661243994894440784326980702057743783382692437423 : Rat) / (95462799072265625 * 2 ^ 520)), ((480240262488751817970430016506970425449032952507987176639733233594888337630536574262780833007395753688948572732313858485694606640998737130521686662772308930078737311239201361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G026082P03AtanValue : QI := ⟨((201435725853 : Rat) / 137438953472), ((805742903413 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_ebae959609c43777 : q11EdgeS002G026082P03AtanSeries.lo = N3.frac (1806534695209944273681520700095719937135604331410507648648214986107879438600480857197599360632287213092251752433089411149146371692140250160382132954409783705947) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8438e3e0cbafea9a : q11EdgeS002G026082P03AtanSeries.hi = N3.frac (1806534695226101876187833668027692513636274126610356689012090513931940874898260805766518515394247730878584439035162731673467248185619775671231056462314327588517) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P03AtanSeries_exact : atser q11EdgeS002G026082P03AtanRatio = q11EdgeS002G026082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G026082P03AtanRatio q11EdgeS002G026082P03AtanDown q11EdgeS002G026082P03AtanUp q11EdgeS002G026082P03AtanH0 q11EdgeS002G026082P03AtanP6 q11EdgeS002G026082P03AtanSeries
    q11EdgeS002G026082P03AtanDown_exact q11EdgeS002G026082P03AtanUp_exact q11EdgeS002G026082P03AtanH0_exact q11EdgeS002G026082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P03AtanDown = N3.frac (116051111637) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G026082P03AtanUp = N3.frac (58025555819) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G026082P03AtanH0 = N3.frac (990498897560322518722340648945539335928566208654855476882172068936536850992292316268995087488761715640929322119085023982357) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5ccf9641347eb76e
  have hBridge7 : q11EdgeS002G026082P03AtanP6 = N3.frac (5967489427936368758134831401301784541092039283003490827337919013685418641075912899006289382162151883767082598333338249975286156164881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_28dae1e02959e9fc
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (116051111637 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116051111637 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G026082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (116051111637 : Int) * (990498897560322518722340648945539335928566208654855476882172068936536850992292316268995087488761715640929322119085023982357 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (114948498137098415561971377256721811807020882137950468549753823467197297962670949821870460219962867844737137767668669526471334525388409 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G026082P03AtanDown * q11EdgeS002G026082P03AtanH0) = N3.frac (114948498137098415561971377256721811807020882137950468549753823467197297962670949821870460219962867844737137767668669526471334525388409) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (116051111637 : Int) * (5967489427936368758134831401301784541092039283003490827337919013685418641075912899006289382162151883767082598333338249975286156164881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (692533781794060797282704370850646544905593064723827550664098330980471449514581601634267195454427644699203550724982267386764146200111220709820197 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G026082P03AtanDown * q11EdgeS002G026082P03AtanP6) = N3.frac (692533781794060797282704370850646544905593064723827550664098330980471449514581601634267195454427644699203550724982267386764146200111220709820197) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (692533781794060797282704370850646544905593064723827550664098330980471449514581601634267195454427644699203550724982267386764146200111220709820197 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (692533781794060797282704370850646544905593064723827550664098330980471449514581601634267195454427644699203550724982267386764146200111220709820197 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G026082P03AtanDown * q11EdgeS002G026082P03AtanP6) / (13 : Rat)) = N3.frac (692533781794060797282704370850646544905593064723827550664098330980471449514581601634267195454427644699203550724982267386764146200111220709820197) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((114948498137098415561971377256721811807020882137950468549753823467197297962670949821870460219962867844737137767668669526471334525388409 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (692533781794060797282704370850646544905593064723827550664098330980471449514581601634267195454427644699203550724982267386764146200111220709820197 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1806534695209944273681520700095719937135604331410507648648214986107879438600480857197599360632287213092251752433089411149146371692140250160382132954409783705947 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G026082P03AtanDown * q11EdgeS002G026082P03AtanH0) - ((q11EdgeS002G026082P03AtanDown * q11EdgeS002G026082P03AtanP6) / (13 : Rat))) = N3.frac (1806534695209944273681520700095719937135604331410507648648214986107879438600480857197599360632287213092251752433089411149146371692140250160382132954409783705947) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((114948498137098415561971377256721811807020882137950468549753823467197297962670949821870460219962867844737137767668669526471334525388409 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (692533781794060797282704370850646544905593064723827550664098330980471449514581601634267195454427644699203550724982267386764146200111220709820197 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1806534695210477524693502126909627619501159329250084955308052333321890794315335820213725588465545598832751661719507797883204608038028058552956218594356345257637 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G026082P03AtanDown * q11EdgeS002G026082P03AtanH0) + ((q11EdgeS002G026082P03AtanDown * q11EdgeS002G026082P03AtanP6) / (13 : Rat))) = N3.frac (1806534695210477524693502126909627619501159329250084955308052333321890794315335820213725588465545598832751661719507797883204608038028058552956218594356345257637) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((58025555819 : Int) * 1099511627776 - (116051111637 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G026082P03AtanUp - q11EdgeS002G026082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1806534695210477524693502126909627619501159329250084955308052333321890794315335820213725588465545598832751661719507797883204608038028058552956218594356345257637 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1806534695226101876187833668027692513636274126610356689012090513931940874898260805766518515394247730878584439035162731673467248185619775671231056462314327588517 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G026082P03AtanDown * q11EdgeS002G026082P03AtanH0) + ((q11EdgeS002G026082P03AtanDown * q11EdgeS002G026082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G026082P03AtanUp - q11EdgeS002G026082P03AtanDown)) = N3.frac (1806534695226101876187833668027692513636274126610356689012090513931940874898260805766518515394247730878584439035162731673467248185619775671231056462314327588517) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G026082P03AtanSeries.lo = N3.frac (1806534695209944273681520700095719937135604331410507648648214986107879438600480857197599360632287213092251752433089411149146371692140250160382132954409783705947) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ebae959609c43777
  have hBridge52 : q11EdgeS002G026082P03AtanSeries.hi = N3.frac (1806534695226101876187833668027692513636274126610356689012090513931940874898260805766518515394247730878584439035162731673467248185619775671231056462314327588517) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8438e3e0cbafea9a
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1806534695209944273681520700095719937135604331410507648648214986107879438600480857197599360632287213092251752433089411149146371692140250160382132954409783705947 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1806534695209944273681520700095719937135604331410507648648214986107879438600480857197599360632287213092251752433089411149146371692140250160382132954409783705947 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G026082P03AtanDown * q11EdgeS002G026082P03AtanH0) - ((q11EdgeS002G026082P03AtanDown * q11EdgeS002G026082P03AtanP6) / (13 : Rat))) = q11EdgeS002G026082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1806534695226101876187833668027692513636274126610356689012090513931940874898260805766518515394247730878584439035162731673467248185619775671231056462314327588517 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1806534695226101876187833668027692513636274126610356689012090513931940874898260805766518515394247730878584439035162731673467248185619775671231056462314327588517 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G026082P03AtanDown * q11EdgeS002G026082P03AtanH0) + ((q11EdgeS002G026082P03AtanDown * q11EdgeS002G026082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G026082P03AtanUp - q11EdgeS002G026082P03AtanDown)) = q11EdgeS002G026082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ae8ae9c14400f466 : q11EdgeS002G026082P03AtanShifted.lo = N3.frac (1806534695209944273681520700095719937135604331410507648648214986107879438600480857197599360632287213092251752433089411149146371692140250160382132954409783705947) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_246e9e4626fccd10 : q11EdgeS002G026082P03AtanShifted.hi = N3.frac (1806534695226101876187833668027692513636274126610356689012090513931940874898260805766518515394247730878584439035162731673467248185619775671231056462314327588517) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P03AtanShifted_exact : atanS q11EdgeS002G026082P03AtanReduced = q11EdgeS002G026082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G026082P03AtanReduced q11EdgeS002G026082P03AtanRatio q11EdgeS002G026082P03AtanIndex q11EdgeS002G026082P03AtanSeries q11EdgeS002G026082P03AtanShifted
    q11EdgeS002G026082P03AtanIndex_exact q11EdgeS002G026082P03AtanRatio_exact q11EdgeS002G026082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P03AtanSeries.lo = N3.frac (1806534695209944273681520700095719937135604331410507648648214986107879438600480857197599360632287213092251752433089411149146371692140250160382132954409783705947) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ebae959609c43777
  have hBridge5 : q11EdgeS002G026082P03AtanSeries.hi = N3.frac (1806534695226101876187833668027692513636274126610356689012090513931940874898260805766518515394247730878584439035162731673467248185619775671231056462314327588517) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8438e3e0cbafea9a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1806534695209944273681520700095719937135604331410507648648214986107879438600480857197599360632287213092251752433089411149146371692140250160382132954409783705947 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1806534695209944273681520700095719937135604331410507648648214986107879438600480857197599360632287213092251752433089411149146371692140250160382132954409783705947 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G026082P03AtanSeries.lo) = N3.frac (1806534695209944273681520700095719937135604331410507648648214986107879438600480857197599360632287213092251752433089411149146371692140250160382132954409783705947) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1806534695226101876187833668027692513636274126610356689012090513931940874898260805766518515394247730878584439035162731673467248185619775671231056462314327588517 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1806534695226101876187833668027692513636274126610356689012090513931940874898260805766518515394247730878584439035162731673467248185619775671231056462314327588517 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G026082P03AtanSeries.hi) = N3.frac (1806534695226101876187833668027692513636274126610356689012090513931940874898260805766518515394247730878584439035162731673467248185619775671231056462314327588517) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G026082P03AtanShifted.lo = N3.frac (1806534695209944273681520700095719937135604331410507648648214986107879438600480857197599360632287213092251752433089411149146371692140250160382132954409783705947) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ae8ae9c14400f466
  have hBridge17 : q11EdgeS002G026082P03AtanShifted.hi = N3.frac (1806534695226101876187833668027692513636274126610356689012090513931940874898260805766518515394247730878584439035162731673467248185619775671231056462314327588517) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_246e9e4626fccd10
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1806534695209944273681520700095719937135604331410507648648214986107879438600480857197599360632287213092251752433089411149146371692140250160382132954409783705947 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1806534695209944273681520700095719937135604331410507648648214986107879438600480857197599360632287213092251752433089411149146371692140250160382132954409783705947 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G026082P03AtanSeries.lo) = q11EdgeS002G026082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1806534695226101876187833668027692513636274126610356689012090513931940874898260805766518515394247730878584439035162731673467248185619775671231056462314327588517 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1806534695226101876187833668027692513636274126610356689012090513931940874898260805766518515394247730878584439035162731673467248185619775671231056462314327588517 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G026082P03AtanSeries.hi) = q11EdgeS002G026082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G026082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0aa54be555d0acda : q11EdgeS002G026082P03AtanPositive.lo = N3.frac (480240262488443636158292245879865535950143395071075498840604523095752279867764430467729672884634529149410833663217297613741132661243994894440784326980702057743783382692437423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8e583c61e9841b44 : q11EdgeS002G026082P03AtanPositive.hi = N3.frac (480240262488751817970430016506970425449032952507987176639733233594888337630536574262780833007395753688948572732313858485694606640998737130521686662772308930078737311239201361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P03AtanPositive_exact : atanP q11EdgeS002G026082P03AtanMagnitude = q11EdgeS002G026082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G026082P03AtanMagnitude q11EdgeS002G026082P03AtanReduced q11EdgeS002G026082P03AtanShifted q11EdgeS002G026082P03AtanPositive
    q11EdgeS002G026082P03AtanReduced_exact q11EdgeS002G026082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P03AtanMagnitude = N3.frac (2220255619962859524951) (234343254137500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (234343254137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 234343254137499999999 rfl
  have hInt7 : (1 : Int) * 234343254137500000000 < (2220255619962859524951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1985912365825359524950 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G026082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G026082P03AtanShifted.lo = N3.frac (1806534695209944273681520700095719937135604331410507648648214986107879438600480857197599360632287213092251752433089411149146371692140250160382132954409783705947) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ae8ae9c14400f466
  have hBridge24 : q11EdgeS002G026082P03AtanShifted.hi = N3.frac (1806534695226101876187833668027692513636274126610356689012090513931940874898260805766518515394247730878584439035162731673467248185619775671231056462314327588517) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_246e9e4626fccd10
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1806534695226101876187833668027692513636274126610356689012090513931940874898260805766518515394247730878584439035162731673467248185619775671231056462314327588517 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (480240262488443636158292245879865535950143395071075498840604523095752279867764430467729672884634529149410833663217297613741132661243994894440784326980702057743783382692437423 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G026082P03AtanShifted.hi) = N3.frac (480240262488443636158292245879865535950143395071075498840604523095752279867764430467729672884634529149410833663217297613741132661243994894440784326980702057743783382692437423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1806534695209944273681520700095719937135604331410507648648214986107879438600480857197599360632287213092251752433089411149146371692140250160382132954409783705947 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (480240262488751817970430016506970425449032952507987176639733233594888337630536574262780833007395753688948572732313858485694606640998737130521686662772308930078737311239201361 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G026082P03AtanShifted.lo) = N3.frac (480240262488751817970430016506970425449032952507987176639733233594888337630536574262780833007395753688948572732313858485694606640998737130521686662772308930078737311239201361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G026082P03AtanPositive.lo = N3.frac (480240262488443636158292245879865535950143395071075498840604523095752279867764430467729672884634529149410833663217297613741132661243994894440784326980702057743783382692437423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0aa54be555d0acda
  have hBridge46 : q11EdgeS002G026082P03AtanPositive.hi = N3.frac (480240262488751817970430016506970425449032952507987176639733233594888337630536574262780833007395753688948572732313858485694606640998737130521686662772308930078737311239201361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e583c61e9841b44
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (480240262488443636158292245879865535950143395071075498840604523095752279867764430467729672884634529149410833663217297613741132661243994894440784326980702057743783382692437423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (480240262488443636158292245879865535950143395071075498840604523095752279867764430467729672884634529149410833663217297613741132661243994894440784326980702057743783382692437423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G026082P03AtanShifted.hi) = q11EdgeS002G026082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (480240262488751817970430016506970425449032952507987176639733233594888337630536574262780833007395753688948572732313858485694606640998737130521686662772308930078737311239201361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (480240262488751817970430016506970425449032952507987176639733233594888337630536574262780833007395753688948572732313858485694606640998737130521686662772308930078737311239201361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G026082P03AtanShifted.lo) = q11EdgeS002G026082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G026082P03AtanValue_exact : atanI q11EdgeS002G026082P03AtanArgument = q11EdgeS002G026082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G026082P03AtanArgument q11EdgeS002G026082P03AtanMagnitude q11EdgeS002G026082P03AtanPositive q11EdgeS002G026082P03AtanValue
    q11EdgeS002G026082P03AtanMagnitude_exact q11EdgeS002G026082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P03AtanArgument = N3.frac (2220255619962859524951) (234343254137500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (234343254137500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 234343254137499999999 rfl
  have hInt7 : (0 : Int) * 234343254137500000000 ≤ (2220255619962859524951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2220255619962859524951 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G026082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G026082P03AtanPositive.lo = N3.frac (480240262488443636158292245879865535950143395071075498840604523095752279867764430467729672884634529149410833663217297613741132661243994894440784326980702057743783382692437423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0aa54be555d0acda
  have hBridge10 : q11EdgeS002G026082P03AtanPositive.hi = N3.frac (480240262488751817970430016506970425449032952507987176639733233594888337630536574262780833007395753688948572732313858485694606640998737130521686662772308930078737311239201361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e583c61e9841b44
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1611485806824 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (480240262488443636158292245879865535950143395071075498840604523095752279867764430467729672884634529149410833663217297613741132661243994894440784326980702057743783382692437423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 198812321075388143279628715171362154881464010312511164493134284875246313017943328001525596620635472855480402446351496634796823493473405776437489065887430648901416527748661248 rfl
  have hInt13 : (480240262488443636158292245879865535950143395071075498840604523095752279867764430467729672884634529149410833663217297613741132661243994894440784326980702057743783382692437423 : Int) * 1099511627776 < ((1611485806824 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 128854078775015657908691573481080520255421858496399620934143181071176680002164594942289739621187533275323354634817266473225823886769722068200696545809106951098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G026082P03AtanPositive.lo) = N3.frac (1611485806824) 1099511627776 := root129_rdn_cert (1611485806824 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1611485806826 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (480240262488751817970430016506970425449032952507987176639733233594888337630536574262780833007395753688948572732313858485694606640998737130521686662772308930078737311239201361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 209995407139541958671125785731585721651583424766850014506805131369983998283674604832124241620988021169787227410216813944971681361841283984909521173864308927319828135344603135 rfl
  have hInt17 : (480240262488751817970430016506970425449032952507987176639733233594888337630536574262780833007395753688948572732313858485694606640998737130521686662772308930078737311239201361 : Int) * 1099511627776 ≤ (1611485806826 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 117670992710861842517194502920856953485302444042060770920472334576438994736433318111691094620834984961016529670951949163050966018401843859728664437832228672680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G026082P03AtanPositive.hi) = N3.frac (1611485806826) 1099511627776 := root129_rup_cert (1611485806826 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G026082P03AtanValue.lo = N3.frac (201435725853) (137438953472) := rfl
  have hBridge20 : q11EdgeS002G026082P03AtanValue.hi = N3.frac (805742903413) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1611485806824 : Int) * 137438953472 = (201435725853 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G026082P03AtanPositive.lo) = q11EdgeS002G026082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1611485806826 : Int) * 549755813888 = (805742903413 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G026082P03AtanPositive.hi) = q11EdgeS002G026082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G026082P03 : EV := ⟨⟨((-527603285585 : Rat) / 1099511627776), ((-263801642789 : Rat) / 549755813888)⟩, ⟨((1260784416043 : Rat) / 2199023255552), ((1260784416049 : Rat) / 2199023255552)⟩, ⟨((201435725853 : Rat) / 137438953472), ((805742903413 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G026082P03AtU_exact : edge q11EdgeS002G026082P03U q11EdgeS002G026082Y = q11EdgeS002G026082P03 := by
  refine q11Edge082_exact q11EdgeS002G026082P03U q11EdgeS002G026082Y q11EdgeS002G026082P03LogArgument q11EdgeS002G026082P03AtanArgument q11EdgeS002G026082P03LogValue q11EdgeS002G026082P03AtanValue q11EdgeS002G026082P03
    q11EdgeS002G026082P03LogArgument_exact q11EdgeS002G026082P03AtanArgument_exact q11EdgeS002G026082P03LogValue_exact q11EdgeS002G026082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P03U = N3.frac (2220255619962859524951) (1258377683226445401250) := rfl
  have hBridge5 : q11EdgeS002G026082Y = N3.frac (187474603310000000) (1006702146581156321) := rfl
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
  have hInt17 : 0 < (1258377683226445401250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1258377683226445401249 rfl
  have hInt18 : (0 : Int) * 1258377683226445401250 ≤ (2220255619962859524951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2220255619962859524951 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G026082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006702146581156321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006702146581156320 rfl
  have hInt22 : (0 : Int) * 1006702146581156321 ≤ (187474603310000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187474603310000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G026082P03LogValue.lo = N3.frac (1260784416043) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G026082P03LogValue.hi = N3.frac (1260784416049) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1260784416043 : Int) * (2199023255552 : Int) = (1260784416043 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P03LogValue.lo) = N3.frac (1260784416043) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1260784416049 : Int) * (2199023255552 : Int) = (1260784416049 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P03LogValue.hi) = N3.frac (1260784416049) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G026082P03AtanValue.lo = N3.frac (201435725853) (137438953472) := rfl
  have hBridge37 : q11EdgeS002G026082P03AtanValue.hi = N3.frac (805742903413) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1260784416043 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-938238839509 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P03LogValue.lo) - (1 : Rat)) = N3.frac (-938238839509) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1258377683226445401250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2767201789682601349477553930240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2220255619962859524951 : Int) * (-938238839509 : Int) * (2767201789682601349477553930240000 : Int) = (-2083130056287288654371213270089059 : Int) * 1258377683226445401250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G026082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P03LogValue.lo) - (1 : Rat))) = N3.frac (-2083130056287288654371213270089059) (2767201789682601349477553930240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1080938199094766152139669504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (187474603310000000 : Int) * (201435725853 : Int) * (1080938199094766152139669504 : Int) = (295031896849633487292421875 : Int) * 1006702146581156321 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS002G026082Y * q11EdgeS002G026082P03AtanValue.lo) = N3.frac (295031896849633487292421875) (1080938199094766152139669504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2767201789682601349477553930240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1080938199094766152139669504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2767201789682601349477553930240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2083130056287288654371213270089059 : Int) * 1080938199094766152139669504 + (295031896849633487292421875 : Int) * 2767201789682601349477553930240000) * (2767201789682601349477553930240000 : Int) = (-1327848400352226926902613270089059 : Int) * 2767201789682601349477553930240000 * 1080938199094766152139669504 := rfl
  have hBridge57 : ((q11EdgeS002G026082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082P03AtanValue.lo)) = N3.frac (-1327848400352226926902613270089059) (2767201789682601349477553930240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1260784416049 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-938238839503 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P03LogValue.hi) - (1 : Rat)) = N3.frac (-938238839503) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1258377683226445401250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2767201789682601349477553930240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2220255619962859524951 : Int) * (-938238839503 : Int) * (2767201789682601349477553930240000 : Int) = (-2083130056273967120651436112939353 : Int) * 1258377683226445401250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G026082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P03LogValue.hi) - (1 : Rat))) = N3.frac (-2083130056273967120651436112939353) (2767201789682601349477553930240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4323752796379064608558678016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (187474603310000000 : Int) * (805742903413 : Int) * (4323752796379064608558678016 : Int) = (1180127587399998594508046875 : Int) * 1006702146581156321 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G026082Y * q11EdgeS002G026082P03AtanValue.hi) = N3.frac (1180127587399998594508046875) (4323752796379064608558678016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2767201789682601349477553930240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4323752796379064608558678016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2767201789682601349477553930240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2083130056273967120651436112939353 : Int) * 4323752796379064608558678016 + (1180127587399998594508046875 : Int) * 2767201789682601349477553930240000) * (2767201789682601349477553930240000 : Int) = (-1327848400337968020166286112939353 : Int) * 2767201789682601349477553930240000 * 4323752796379064608558678016 := rfl
  have hBridge77 : ((q11EdgeS002G026082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082P03AtanValue.hi)) = N3.frac (-1327848400337968020166286112939353) (2767201789682601349477553930240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2767201789682601349477553930240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-527603285585 : Int) * 2767201789682601349477553930240000 ≤ (-1327848400352226926902613270089059 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2197866148881794379814294012297216 rfl
  have hInt80 : (-1327848400352226926902613270089059 : Int) * 1099511627776 < ((-527603285585 : Int)+1) * 2767201789682601349477553930240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 569335640800806969663259917942783 rfl
  have hBridge81 : (rdn ((q11EdgeS002G026082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082P03AtanValue.lo))) = N3.frac (-527603285585) 1099511627776 := root129_rdn_cert (-527603285585 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2767201789682601349477553930240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-527603285578 : Int)-1) * 2767201789682601349477553930240000 < (-1327848400337968020166286112939353 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1272489166751430472296771010691071 rfl
  have hInt84 : (-1327848400337968020166286112939353 : Int) * 1099511627776 ≤ (-527603285578 : Int) * 2767201789682601349477553930240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1494712622931170877180782919548928 rfl
  have hBridge85 : (rup ((q11EdgeS002G026082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082P03AtanValue.hi))) = N3.frac (-527603285578) 1099511627776 := root129_rup_cert (-527603285578 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G026082P03.g.lo = N3.frac (-527603285585) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-527603285585 : Int) * 1099511627776 = (-527603285585 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G026082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082P03AtanValue.lo))) = q11EdgeS002G026082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G026082P03.g.hi = N3.frac (-263801642789) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-527603285578 : Int) * 549755813888 = (-263801642789 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G026082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082P03AtanValue.hi))) = q11EdgeS002G026082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G026082P03.l.lo = N3.frac (1260784416043) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1260784416043 : Int) * 2199023255552 = (1260784416043 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P03LogValue.lo) = q11EdgeS002G026082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G026082P03.l.hi = N3.frac (1260784416049) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1260784416049 : Int) * 2199023255552 = (1260784416049 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P03LogValue.hi) = q11EdgeS002G026082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G026082P03.a.lo = N3.frac (201435725853) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (201435725853 : Int) * 137438953472 = (201435725853 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS002G026082P03AtanValue.lo = q11EdgeS002G026082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G026082P03.a.hi = N3.frac (805742903413) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (805742903413 : Int) * 549755813888 = (805742903413 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G026082P03AtanValue.hi = q11EdgeS002G026082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G026082P03_exact : edge (q11EdgeS002G026082X - pinnedEdge 3) q11EdgeS002G026082Y = q11EdgeS002G026082P03 := by
  rw [q11EdgeS002G026082P03U_exact]
  exact q11EdgeS002G026082P03AtU_exact

end Li2Lean.P0.Q11Data
end
