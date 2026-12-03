/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G036.Coordinates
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
def q11EdgeS002G036082P00U : Rat := ((10765938179365354309599 : Rat) / 5040134484344442005000)
def q11EdgeS002G036082P00LogArgument : Rat := ((116957771128670041454384104331984561943540801 : Rat) / 25402955620278014310395841134808420025000000)
def q11EdgeS002G036082P00AtanArgument : Rat := ((3588646059788451436533 : Rat) / 341946429650000000000)
theorem q11EdgeS002G036082P00U_exact : q11EdgeS002G036082X - pinnedEdge 0 = q11EdgeS002G036082P00U := by
  have hBridge1 : q11EdgeS002G036082X = N3.frac (12025971800451464810849) (5040134484344442005000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025971800451464810849 : Int) * 32 - (8 : Int) * 5040134484344442005000) * (5040134484344442005000 : Int) = (10765938179365354309599 : Int) * 5040134484344442005000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G036082X - pinnedEdge 0) = N3.frac (10765938179365354309599) (5040134484344442005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G036082P00U = N3.frac (10765938179365354309599) (5040134484344442005000) := rfl
  have hInt9 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10765938179365354309599 : Int) * 5040134484344442005000 = (10765938179365354309599 : Int) * 5040134484344442005000 := rfl
  have hBridge12 : (q11EdgeS002G036082X - pinnedEdge 0) = q11EdgeS002G036082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G036082P00LogArgument_exact : q11EdgeS002G036082P00U ^ 2 + q11EdgeS002G036082Y ^ 2 = q11EdgeS002G036082P00LogArgument := by
  have hBridge1 : q11EdgeS002G036082P00U = N3.frac (10765938179365354309599) (5040134484344442005000) := rfl
  have hInt2 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10765938179365354309599 : Int) * (10765938179365354309599 : Int) * (25402955620278014310395841134808420025000000 : Int) = (115905424881916599862281604331984561943540801 : Int) * 5040134484344442005000 * 5040134484344442005000 := rfl
  have hBridge6 : (q11EdgeS002G036082P00U * q11EdgeS002G036082P00U) = N3.frac (115905424881916599862281604331984561943540801) (25402955620278014310395841134808420025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P00U ^ 2) = (q11EdgeS002G036082P00U * q11EdgeS002G036082P00U) := pow_two q11EdgeS002G036082P00U
  have hBridge8 : (q11EdgeS002G036082P00U ^ 2) = N3.frac (115905424881916599862281604331984561943540801) (25402955620278014310395841134808420025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082Y = N3.frac (205167857790000000) (1008026896868888401) := rfl
  have hInt10 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1016118224811120572415833645392336801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (205167857790000000 : Int) * (205167857790000000 : Int) * (1016118224811120572415833645392336801 : Int) = (42093849870137663684100000000000000 : Int) * 1008026896868888401 * 1008026896868888401 := rfl
  have hBridge14 : (q11EdgeS002G036082Y * q11EdgeS002G036082Y) = N3.frac (42093849870137663684100000000000000) (1016118224811120572415833645392336801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G036082Y ^ 2) = (q11EdgeS002G036082Y * q11EdgeS002G036082Y) := pow_two q11EdgeS002G036082Y
  have hBridge16 : (q11EdgeS002G036082Y ^ 2) = N3.frac (42093849870137663684100000000000000) (1016118224811120572415833645392336801) := hBridge15.trans hBridge14
  have hInt17 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1016118224811120572415833645392336801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((115905424881916599862281604331984561943540801 : Int) * 1016118224811120572415833645392336801 + (42093849870137663684100000000000000 : Int) * 25402955620278014310395841134808420025000000) * (25402955620278014310395841134808420025000000 : Int) = (116957771128670041454384104331984561943540801 : Int) * 25402955620278014310395841134808420025000000 * 1016118224811120572415833645392336801 := rfl
  have hBridge21 : ((q11EdgeS002G036082P00U ^ 2) + (q11EdgeS002G036082Y ^ 2)) = N3.frac (116957771128670041454384104331984561943540801) (25402955620278014310395841134808420025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G036082P00LogArgument = N3.frac (116957771128670041454384104331984561943540801) (25402955620278014310395841134808420025000000) := rfl
  have hInt23 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116957771128670041454384104331984561943540801 : Int) * 25402955620278014310395841134808420025000000 = (116957771128670041454384104331984561943540801 : Int) * 25402955620278014310395841134808420025000000 := rfl
  have hBridge26 : ((q11EdgeS002G036082P00U ^ 2) + (q11EdgeS002G036082Y ^ 2)) = q11EdgeS002G036082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G036082P00AtanArgument_exact : q11EdgeS002G036082P00U / q11EdgeS002G036082Y = q11EdgeS002G036082P00AtanArgument := by
  have hBridge1 : q11EdgeS002G036082P00U = N3.frac (10765938179365354309599) (5040134484344442005000) := rfl
  have hBridge2 : q11EdgeS002G036082Y = N3.frac (205167857790000000) (1008026896868888401) := rfl
  have hInt3 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (341946429650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (205167857790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10765938179365354309599 : Int) * 1008026896868888401 * (341946429650000000000 : Int) = (3588646059788451436533 : Int) * 5040134484344442005000 * (205167857790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G036082P00U / q11EdgeS002G036082Y) = N3.frac (3588646059788451436533) (341946429650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G036082P00AtanArgument = N3.frac (3588646059788451436533) (341946429650000000000) := rfl
  have hInt10 : (341946429650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (341946429650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3588646059788451436533 : Int) * 341946429650000000000 = (3588646059788451436533 : Int) * 341946429650000000000 := rfl
  have hBridge13 : (q11EdgeS002G036082P00U / q11EdgeS002G036082Y) = q11EdgeS002G036082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G036082P00LogK : Int := 2
def q11EdgeS002G036082P00LogDown : Rat := ((1265565621939 : Rat) / 1099511627776)
def q11EdgeS002G036082P00LogUp : Rat := ((316391405485 : Rat) / 274877906944)
def q11EdgeS002G036082P00LogY : Rat := ((166053994163 : Rat) / 2365077249715)
theorem q11EdgeS002G036082P00LogK_exact : logRed q11EdgeS002G036082P00LogArgument = q11EdgeS002G036082P00LogK := by
  have hBridge1 : q11EdgeS002G036082P00LogArgument = N3.frac (116957771128670041454384104331984561943540801) (25402955620278014310395841134808420025000000) := rfl
  have hInt2 : (25402955620278014310395841134808420025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-8027580100232612617824903328965450640900799 : Int) * 116957771128670041454384104331984561943540801 + (36959788857427318032334584756278503450237690 : Int) * 25402955620278014310395841134808420025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G036082P00LogArgument.num = (116957771128670041454384104331984561943540801 : Int) ∧ q11EdgeS002G036082P00LogArgument.den = (25402955620278014310395841134808420025000000 : Nat) := N3.canonical hInt2 (-8027580100232612617824903328965450640900799) (36959788857427318032334584756278503450237690) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 116957771128670041454384104331984561943540801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (116957771128670041454384104331984561943540801 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 116957771128670041454384104331984561943540801 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25402955620278014310395841134808420025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25402955620278014310395841134808420025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25402955620278014310395841134808420025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (101611822481112057241583364539233680100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116957771128670041454384104331984561943540801 : Int) * 1 * (101611822481112057241583364539233680100000000 : Int) = (116957771128670041454384104331984561943540801 : Int) * 25402955620278014310395841134808420025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G036082P00LogArgument / pow2z (2 : Int)) = N3.frac (116957771128670041454384104331984561943540801) (101611822481112057241583364539233680100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (101611822481112057241583364539233680100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101611822481112057241583364539233680099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (116957771128670041454384104331984561943540801 : Int) * 3 ≤ (4 : Int) * 101611822481112057241583364539233680100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55573976538438104603181145160981034569377597 rfl
  have hBridge42 : (q11EdgeS002G036082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (101611822481112057241583364539233680100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101611822481112057241583364539233680099999999 rfl
  have hInt45 : (2 : Int) * 101611822481112057241583364539233680100000000 ≤ (116957771128670041454384104331984561943540801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 147649668423786009879985583917486325630622403 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G036082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G036082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G036082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 116957771128670041454384104331984561943540801 : Int) - (Nat.log2 25402955620278014310395841134808420025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G036082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G036082P00LogDown_exact : rdn (q11EdgeS002G036082P00LogArgument / pow2z q11EdgeS002G036082P00LogK) = q11EdgeS002G036082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G036082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G036082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G036082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P00LogArgument = N3.frac (116957771128670041454384104331984561943540801) (25402955620278014310395841134808420025000000) := rfl
  have hInt10 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101611822481112057241583364539233680100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116957771128670041454384104331984561943540801 : Int) * 1 * (101611822481112057241583364539233680100000000 : Int) = (116957771128670041454384104331984561943540801 : Int) * 25402955620278014310395841134808420025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P00LogArgument / pow2z q11EdgeS002G036082P00LogK) = N3.frac (116957771128670041454384104331984561943540801) (101611822481112057241583364539233680100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101611822481112057241583364539233680100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1265565621939 : Int) * 101611822481112057241583364539233680100000000 ≤ (116957771128670041454384104331984561943540801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73011218219045489388728280832580602680888576 rfl
  have hInt18 : (116957771128670041454384104331984561943540801 : Int) * 1099511627776 < ((1265565621939 : Int)+1) * 101611822481112057241583364539233680100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28600604262066567852855083706653077419111423 rfl
  have hBridge19 : (rdn (q11EdgeS002G036082P00LogArgument / pow2z q11EdgeS002G036082P00LogK)) = N3.frac (1265565621939) 1099511627776 := root129_rdn_cert (1265565621939 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G036082P00LogDown = N3.frac (1265565621939) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1265565621939 : Int) * 1099511627776 = (1265565621939 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G036082P00LogArgument / pow2z q11EdgeS002G036082P00LogK)) = q11EdgeS002G036082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G036082P00LogUp_exact : rup (q11EdgeS002G036082P00LogArgument / pow2z q11EdgeS002G036082P00LogK) = q11EdgeS002G036082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G036082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G036082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G036082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P00LogArgument = N3.frac (116957771128670041454384104331984561943540801) (25402955620278014310395841134808420025000000) := rfl
  have hInt10 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101611822481112057241583364539233680100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116957771128670041454384104331984561943540801 : Int) * 1 * (101611822481112057241583364539233680100000000 : Int) = (116957771128670041454384104331984561943540801 : Int) * 25402955620278014310395841134808420025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P00LogArgument / pow2z q11EdgeS002G036082P00LogK) = N3.frac (116957771128670041454384104331984561943540801) (101611822481112057241583364539233680100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101611822481112057241583364539233680100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1265565621940 : Int)-1) * 101611822481112057241583364539233680100000000 < (116957771128670041454384104331984561943540801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73011218219045489388728280832580602680888575 rfl
  have hInt18 : (116957771128670041454384104331984561943540801 : Int) * 1099511627776 ≤ (1265565621940 : Int) * 101611822481112057241583364539233680100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28600604262066567852855083706653077419111424 rfl
  have hBridge19 : (rup (q11EdgeS002G036082P00LogArgument / pow2z q11EdgeS002G036082P00LogK)) = N3.frac (1265565621940) 1099511627776 := root129_rup_cert (1265565621940 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G036082P00LogUp = N3.frac (316391405485) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1265565621940 : Int) * 274877906944 = (316391405485 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G036082P00LogArgument / pow2z q11EdgeS002G036082P00LogK)) = q11EdgeS002G036082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G036082P00LogY_exact : logCoordinate q11EdgeS002G036082P00LogDown = q11EdgeS002G036082P00LogY := by
  have hBridge1 : q11EdgeS002G036082P00LogDown = N3.frac (1265565621939) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1265565621939 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (166053994163 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G036082P00LogDown - (1 : Rat)) = N3.frac (166053994163) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1265565621939 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2365077249715 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G036082P00LogDown + (1 : Rat)) = N3.frac (2365077249715) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2365077249715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2365077249715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (166053994163 : Int) * 1099511627776 * (2365077249715 : Int) = (166053994163 : Int) * 1099511627776 * (2365077249715 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G036082P00LogDown - (1 : Rat)) / (q11EdgeS002G036082P00LogDown + (1 : Rat))) = N3.frac (166053994163) (2365077249715) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G036082P00LogDown = ((q11EdgeS002G036082P00LogDown - (1 : Rat)) / (q11EdgeS002G036082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G036082P00LogDown = N3.frac (166053994163) (2365077249715) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G036082P00LogY = N3.frac (166053994163) (2365077249715) := rfl
  have hInt23 : (2365077249715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2365077249715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (166053994163 : Int) * 2365077249715 = (166053994163 : Int) * 2365077249715 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G036082P00LogDown = q11EdgeS002G036082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G036082P00LogH0 : Rat := ((3801033484517521507436998288494184701326444960462881516324549421891709560223329428226090276093687821257937515236376164410590812 : Rat) / 3794779447670280895269076583011733112034646207258566116279528532859263060136395235710117012516659065581193344972862651923828125)
def q11EdgeS002G036082P00LogH1 : Rat := ((226809782978228808488962433340933522175233351114645048230343553688069909459283778479062500879072448423 : Rat) / 678415682639987129054170294597184769140269251448441465743275929350205597181893602075168789928395703125)
def q11EdgeS002G036082P00LogH2 : Rat := ((24342635348816547210171549730466650622588695041600558220785860614768249479392 : Rat) / 121284476423112941516748992355168027646828458786848978404203043968675680578125)
def q11EdgeS002G036082P00LogH3 : Rat := ((3109461269156326733164673840666636388706317077499743 : Rat) / 21682759696807763137834102316129027352699766942933125)
def q11EdgeS002G036082P00LogH4 : Rat := ((61777659729111523886028596 : Rat) / 553765449314827378290541275)
def q11EdgeS002G036082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G036082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G036082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G036082P00LogP1 : Rat := ((27573928977485638070569 : Rat) / 5593590397119468467581225)
def q11EdgeS002G036082P00LogP2 : Rat := ((760321559255422165862029684291411981023983761 : Rat) / 31288253530747132955027564669738856208801972500625)
def q11EdgeS002G036082P00LogP3 : Rat := ((20965052674960148898679937320597917730339685481816520011606028030009 : Rat) / 175013674492226466835135631104138568032941498970922046759311751758550765625)
def q11EdgeS002G036082P00LogP4 : Rat := ((578088873468596439767990459743098537701920553908127908235683508516245719610256302791705121 : Rat) / 978954809004310431535599270703008324877733407573508608576155742208088884822357290151758715625390625)
def q11EdgeS002G036082P00LogP5 : Rat := ((15940181539697759835166323244591206253381351791222424725767977430719573347206225465208113668732526340260036683849 : Rat) / 5475872218860434192307469816755747636413630890705001610792970465886382482159300484430183279244818276451938448734289541015625)
def q11EdgeS002G036082P00LogP6 : Rat := ((439533433663853694748337835894343837325204709657455318414109201909348252975826813819537419287242449676239287347483783993354589404540081 : Rat) / 30629786259271001043999372828688812148679222497955122850391974859210666542444153184300160344594055712134998772535563569621959213617982780273681640625)
theorem q11EdgeS002G036082P00LogH6_exact : hsum (q11EdgeS002G036082P00LogY ^ 2) 6 0 = q11EdgeS002G036082P00LogH6 := by
  have hBridge1 : q11EdgeS002G036082P00LogY = N3.frac (166053994163) (2365077249715) := rfl
  have hInt2 : (2365077249715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2365077249715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5593590397119468467581225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (166053994163 : Int) * (166053994163 : Int) * (5593590397119468467581225 : Int) = (27573928977485638070569 : Int) * 2365077249715 * 2365077249715 := rfl
  have hBridge6 : (q11EdgeS002G036082P00LogY * q11EdgeS002G036082P00LogY) = N3.frac (27573928977485638070569) (5593590397119468467581225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P00LogY ^ 2) = (q11EdgeS002G036082P00LogY * q11EdgeS002G036082P00LogY) := pow_two q11EdgeS002G036082P00LogY
  have hBridge8 : (q11EdgeS002G036082P00LogY ^ 2) = N3.frac (27573928977485638070569) (5593590397119468467581225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G036082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G036082P00LogH5_exact : hsum (q11EdgeS002G036082P00LogY ^ 2) 5 1 = q11EdgeS002G036082P00LogH5 := by
  have hBridge1 : q11EdgeS002G036082P00LogY = N3.frac (166053994163) (2365077249715) := rfl
  have hInt2 : (2365077249715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2365077249715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5593590397119468467581225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (166053994163 : Int) * (166053994163 : Int) * (5593590397119468467581225 : Int) = (27573928977485638070569 : Int) * 2365077249715 * 2365077249715 := rfl
  have hBridge6 : (q11EdgeS002G036082P00LogY * q11EdgeS002G036082P00LogY) = N3.frac (27573928977485638070569) (5593590397119468467581225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P00LogY ^ 2) = (q11EdgeS002G036082P00LogY * q11EdgeS002G036082P00LogY) := pow_two q11EdgeS002G036082P00LogY
  have hBridge8 : (q11EdgeS002G036082P00LogY ^ 2) = N3.frac (27573928977485638070569) (5593590397119468467581225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5593590397119468467581225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27573928977485638070569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5593590397119468467581225 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G036082P00LogY ^ 2) * q11EdgeS002G036082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G036082P00LogY ^ 2) * q11EdgeS002G036082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G036082P00LogY ^ 2) * q11EdgeS002G036082P00LogH6)) = q11EdgeS002G036082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082P00LogY ^ 2) 5 0 q11EdgeS002G036082P00LogH6 q11EdgeS002G036082P00LogH5 q11EdgeS002G036082P00LogH6_exact hBridge32
theorem q11EdgeS002G036082P00LogH4_exact : hsum (q11EdgeS002G036082P00LogY ^ 2) 4 2 = q11EdgeS002G036082P00LogH4 := by
  have hBridge1 : q11EdgeS002G036082P00LogY = N3.frac (166053994163) (2365077249715) := rfl
  have hInt2 : (2365077249715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2365077249715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5593590397119468467581225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (166053994163 : Int) * (166053994163 : Int) * (5593590397119468467581225 : Int) = (27573928977485638070569 : Int) * 2365077249715 * 2365077249715 := rfl
  have hBridge6 : (q11EdgeS002G036082P00LogY * q11EdgeS002G036082P00LogY) = N3.frac (27573928977485638070569) (5593590397119468467581225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P00LogY ^ 2) = (q11EdgeS002G036082P00LogY * q11EdgeS002G036082P00LogY) := pow_two q11EdgeS002G036082P00LogY
  have hBridge8 : (q11EdgeS002G036082P00LogY ^ 2) = N3.frac (27573928977485638070569) (5593590397119468467581225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P00LogH4 = N3.frac (61777659729111523886028596) (553765449314827378290541275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5593590397119468467581225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61529494368314153143393475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27573928977485638070569 : Int) * (1 : Int) * (61529494368314153143393475 : Int) = (27573928977485638070569 : Int) * 5593590397119468467581225 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G036082P00LogY ^ 2) * q11EdgeS002G036082P00LogH5) = N3.frac (27573928977485638070569) (61529494368314153143393475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61529494368314153143393475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (553765449314827378290541275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61529494368314153143393475 + (27573928977485638070569 : Int) * 9) * (553765449314827378290541275 : Int) = (61777659729111523886028596 : Int) * 9 * 61529494368314153143393475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G036082P00LogY ^ 2) * q11EdgeS002G036082P00LogH5)) = N3.frac (61777659729111523886028596) (553765449314827378290541275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (553765449314827378290541275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (553765449314827378290541275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61777659729111523886028596 : Int) * 553765449314827378290541275 = (61777659729111523886028596 : Int) * 553765449314827378290541275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G036082P00LogY ^ 2) * q11EdgeS002G036082P00LogH5)) = q11EdgeS002G036082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082P00LogY ^ 2) 4 1 q11EdgeS002G036082P00LogH5 q11EdgeS002G036082P00LogH4 q11EdgeS002G036082P00LogH5_exact hBridge32
theorem q11EdgeS002G036082P00LogH3_exact : hsum (q11EdgeS002G036082P00LogY ^ 2) 3 3 = q11EdgeS002G036082P00LogH3 := by
  have hBridge1 : q11EdgeS002G036082P00LogY = N3.frac (166053994163) (2365077249715) := rfl
  have hInt2 : (2365077249715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2365077249715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5593590397119468467581225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (166053994163 : Int) * (166053994163 : Int) * (5593590397119468467581225 : Int) = (27573928977485638070569 : Int) * 2365077249715 * 2365077249715 := rfl
  have hBridge6 : (q11EdgeS002G036082P00LogY * q11EdgeS002G036082P00LogY) = N3.frac (27573928977485638070569) (5593590397119468467581225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P00LogY ^ 2) = (q11EdgeS002G036082P00LogY * q11EdgeS002G036082P00LogY) := pow_two q11EdgeS002G036082P00LogY
  have hBridge8 : (q11EdgeS002G036082P00LogY ^ 2) = N3.frac (27573928977485638070569) (5593590397119468467581225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P00LogH3 = N3.frac (3109461269156326733164673840666636388706317077499743) (21682759696807763137834102316129027352699766942933125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082P00LogH4 = N3.frac (61777659729111523886028596) (553765449314827378290541275) := rfl
  have hInt19 : (5593590397119468467581225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (553765449314827378290541275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3097537099543966162547728902304146764671395277561875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27573928977485638070569 : Int) * (61777659729111523886028596 : Int) * (3097537099543966162547728902304146764671395277561875 : Int) = (1703452801765795802420705480355660576417399991124 : Int) * 5593590397119468467581225 * 553765449314827378290541275 := rfl
  have hBridge23 : ((q11EdgeS002G036082P00LogY ^ 2) * q11EdgeS002G036082P00LogH4) = N3.frac (1703452801765795802420705480355660576417399991124) (3097537099543966162547728902304146764671395277561875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3097537099543966162547728902304146764671395277561875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21682759696807763137834102316129027352699766942933125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3097537099543966162547728902304146764671395277561875 + (1703452801765795802420705480355660576417399991124 : Int) * 7) * (21682759696807763137834102316129027352699766942933125 : Int) = (3109461269156326733164673840666636388706317077499743 : Int) * 7 * 3097537099543966162547728902304146764671395277561875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G036082P00LogY ^ 2) * q11EdgeS002G036082P00LogH4)) = N3.frac (3109461269156326733164673840666636388706317077499743) (21682759696807763137834102316129027352699766942933125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21682759696807763137834102316129027352699766942933125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21682759696807763137834102316129027352699766942933125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3109461269156326733164673840666636388706317077499743 : Int) * 21682759696807763137834102316129027352699766942933125 = (3109461269156326733164673840666636388706317077499743 : Int) * 21682759696807763137834102316129027352699766942933125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G036082P00LogY ^ 2) * q11EdgeS002G036082P00LogH4)) = q11EdgeS002G036082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082P00LogY ^ 2) 3 2 q11EdgeS002G036082P00LogH4 q11EdgeS002G036082P00LogH3 q11EdgeS002G036082P00LogH4_exact hBridge32
theorem q11EdgeS002G036082P00LogH2_exact : hsum (q11EdgeS002G036082P00LogY ^ 2) 2 4 = q11EdgeS002G036082P00LogH2 := by
  have hBridge1 : q11EdgeS002G036082P00LogY = N3.frac (166053994163) (2365077249715) := rfl
  have hInt2 : (2365077249715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2365077249715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5593590397119468467581225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (166053994163 : Int) * (166053994163 : Int) * (5593590397119468467581225 : Int) = (27573928977485638070569 : Int) * 2365077249715 * 2365077249715 := rfl
  have hBridge6 : (q11EdgeS002G036082P00LogY * q11EdgeS002G036082P00LogY) = N3.frac (27573928977485638070569) (5593590397119468467581225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P00LogY ^ 2) = (q11EdgeS002G036082P00LogY * q11EdgeS002G036082P00LogY) := pow_two q11EdgeS002G036082P00LogY
  have hBridge8 : (q11EdgeS002G036082P00LogY ^ 2) = N3.frac (27573928977485638070569) (5593590397119468467581225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P00LogH2 = N3.frac (24342635348816547210171549730466650622588695041600558220785860614768249479392) (121284476423112941516748992355168027646828458786848978404203043968675680578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082P00LogH3 = N3.frac (3109461269156326733164673840666636388706317077499743) (21682759696807763137834102316129027352699766942933125) := rfl
  have hInt19 : (5593590397119468467581225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21682759696807763137834102316129027352699766942933125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (121284476423112941516748992355168027646828458786848978404203043968675680578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27573928977485638070569 : Int) * (3109461269156326733164673840666636388706317077499743 : Int) * (121284476423112941516748992355168027646828458786848978404203043968675680578125 : Int) = (85740064193958906821751259433045093223003284230762539945251821033113363767 : Int) * 5593590397119468467581225 * 21682759696807763137834102316129027352699766942933125 := rfl
  have hBridge23 : ((q11EdgeS002G036082P00LogY ^ 2) * q11EdgeS002G036082P00LogH3) = N3.frac (85740064193958906821751259433045093223003284230762539945251821033113363767) (121284476423112941516748992355168027646828458786848978404203043968675680578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (121284476423112941516748992355168027646828458786848978404203043968675680578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (121284476423112941516748992355168027646828458786848978404203043968675680578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 121284476423112941516748992355168027646828458786848978404203043968675680578125 + (85740064193958906821751259433045093223003284230762539945251821033113363767 : Int) * 5) * (121284476423112941516748992355168027646828458786848978404203043968675680578125 : Int) = (24342635348816547210171549730466650622588695041600558220785860614768249479392 : Int) * 5 * 121284476423112941516748992355168027646828458786848978404203043968675680578125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G036082P00LogY ^ 2) * q11EdgeS002G036082P00LogH3)) = N3.frac (24342635348816547210171549730466650622588695041600558220785860614768249479392) (121284476423112941516748992355168027646828458786848978404203043968675680578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (121284476423112941516748992355168027646828458786848978404203043968675680578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (121284476423112941516748992355168027646828458786848978404203043968675680578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24342635348816547210171549730466650622588695041600558220785860614768249479392 : Int) * 121284476423112941516748992355168027646828458786848978404203043968675680578125 = (24342635348816547210171549730466650622588695041600558220785860614768249479392 : Int) * 121284476423112941516748992355168027646828458786848978404203043968675680578125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G036082P00LogY ^ 2) * q11EdgeS002G036082P00LogH3)) = q11EdgeS002G036082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082P00LogY ^ 2) 2 3 q11EdgeS002G036082P00LogH3 q11EdgeS002G036082P00LogH2 q11EdgeS002G036082P00LogH3_exact hBridge32
theorem q11EdgeS002G036082P00LogH1_exact : hsum (q11EdgeS002G036082P00LogY ^ 2) 1 5 = q11EdgeS002G036082P00LogH1 := by
  have hBridge1 : q11EdgeS002G036082P00LogY = N3.frac (166053994163) (2365077249715) := rfl
  have hInt2 : (2365077249715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2365077249715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5593590397119468467581225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (166053994163 : Int) * (166053994163 : Int) * (5593590397119468467581225 : Int) = (27573928977485638070569 : Int) * 2365077249715 * 2365077249715 := rfl
  have hBridge6 : (q11EdgeS002G036082P00LogY * q11EdgeS002G036082P00LogY) = N3.frac (27573928977485638070569) (5593590397119468467581225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P00LogY ^ 2) = (q11EdgeS002G036082P00LogY * q11EdgeS002G036082P00LogY) := pow_two q11EdgeS002G036082P00LogY
  have hBridge8 : (q11EdgeS002G036082P00LogY ^ 2) = N3.frac (27573928977485638070569) (5593590397119468467581225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P00LogH1 = N3.frac (226809782978228808488962433340933522175233351114645048230343553688069909459283778479062500879072448423) (678415682639987129054170294597184769140269251448441465743275929350205597181893602075168789928395703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082P00LogH2 = N3.frac (24342635348816547210171549730466650622588695041600558220785860614768249479392) (121284476423112941516748992355168027646828458786848978404203043968675680578125) := rfl
  have hInt19 : (5593590397119468467581225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (121284476423112941516748992355168027646828458786848978404203043968675680578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (678415682639987129054170294597184769140269251448441465743275929350205597181893602075168789928395703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27573928977485638070569 : Int) * (24342635348816547210171549730466650622588695041600558220785860614768249479392 : Int) * (678415682639987129054170294597184769140269251448441465743275929350205597181893602075168789928395703125 : Int) = (671222098233098804239001808538599128476933965164559649251577238001377065319244454006237569607214048 : Int) * 5593590397119468467581225 * 121284476423112941516748992355168027646828458786848978404203043968675680578125 := rfl
  have hBridge23 : ((q11EdgeS002G036082P00LogY ^ 2) * q11EdgeS002G036082P00LogH2) = N3.frac (671222098233098804239001808538599128476933965164559649251577238001377065319244454006237569607214048) (678415682639987129054170294597184769140269251448441465743275929350205597181893602075168789928395703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (678415682639987129054170294597184769140269251448441465743275929350205597181893602075168789928395703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (678415682639987129054170294597184769140269251448441465743275929350205597181893602075168789928395703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 678415682639987129054170294597184769140269251448441465743275929350205597181893602075168789928395703125 + (671222098233098804239001808538599128476933965164559649251577238001377065319244454006237569607214048 : Int) * 3) * (678415682639987129054170294597184769140269251448441465743275929350205597181893602075168789928395703125 : Int) = (226809782978228808488962433340933522175233351114645048230343553688069909459283778479062500879072448423 : Int) * 3 * 678415682639987129054170294597184769140269251448441465743275929350205597181893602075168789928395703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G036082P00LogY ^ 2) * q11EdgeS002G036082P00LogH2)) = N3.frac (226809782978228808488962433340933522175233351114645048230343553688069909459283778479062500879072448423) (678415682639987129054170294597184769140269251448441465743275929350205597181893602075168789928395703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (678415682639987129054170294597184769140269251448441465743275929350205597181893602075168789928395703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (678415682639987129054170294597184769140269251448441465743275929350205597181893602075168789928395703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (226809782978228808488962433340933522175233351114645048230343553688069909459283778479062500879072448423 : Int) * 678415682639987129054170294597184769140269251448441465743275929350205597181893602075168789928395703125 = (226809782978228808488962433340933522175233351114645048230343553688069909459283778479062500879072448423 : Int) * 678415682639987129054170294597184769140269251448441465743275929350205597181893602075168789928395703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G036082P00LogY ^ 2) * q11EdgeS002G036082P00LogH2)) = q11EdgeS002G036082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082P00LogY ^ 2) 1 4 q11EdgeS002G036082P00LogH2 q11EdgeS002G036082P00LogH1 q11EdgeS002G036082P00LogH2_exact hBridge32
theorem q11EdgeS002G036082P00LogH0_exact : hsum (q11EdgeS002G036082P00LogY ^ 2) 0 6 = q11EdgeS002G036082P00LogH0 := by
  have hBridge1 : q11EdgeS002G036082P00LogY = N3.frac (166053994163) (2365077249715) := rfl
  have hInt2 : (2365077249715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2365077249715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5593590397119468467581225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (166053994163 : Int) * (166053994163 : Int) * (5593590397119468467581225 : Int) = (27573928977485638070569 : Int) * 2365077249715 * 2365077249715 := rfl
  have hBridge6 : (q11EdgeS002G036082P00LogY * q11EdgeS002G036082P00LogY) = N3.frac (27573928977485638070569) (5593590397119468467581225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P00LogY ^ 2) = (q11EdgeS002G036082P00LogY * q11EdgeS002G036082P00LogY) := pow_two q11EdgeS002G036082P00LogY
  have hBridge8 : (q11EdgeS002G036082P00LogY ^ 2) = N3.frac (27573928977485638070569) (5593590397119468467581225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P00LogH0 = N3.frac (3801033484517521507436998288494184701326444960462881516324549421891709560223329428226090276093687821257937515236376164410590812) (3794779447670280895269076583011733112034646207258566116279528532859263060136395235710117012516659065581193344972862651923828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082P00LogH1 = N3.frac (226809782978228808488962433340933522175233351114645048230343553688069909459283778479062500879072448423) (678415682639987129054170294597184769140269251448441465743275929350205597181893602075168789928395703125) := rfl
  have hInt19 : (5593590397119468467581225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (678415682639987129054170294597184769140269251448441465743275929350205597181893602075168789928395703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3794779447670280895269076583011733112034646207258566116279528532859263060136395235710117012516659065581193344972862651923828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27573928977485638070569 : Int) * (226809782978228808488962433340933522175233351114645048230343553688069909459283778479062500879072448423 : Int) * (3794779447670280895269076583011733112034646207258566116279528532859263060136395235710117012516659065581193344972862651923828125 : Int) = (6254036847240612167921705482451589291798753204315400045020889032446500086934192515973263577028755676744170263513512486762687 : Int) * 5593590397119468467581225 * 678415682639987129054170294597184769140269251448441465743275929350205597181893602075168789928395703125 := rfl
  have hBridge23 : ((q11EdgeS002G036082P00LogY ^ 2) * q11EdgeS002G036082P00LogH1) = N3.frac (6254036847240612167921705482451589291798753204315400045020889032446500086934192515973263577028755676744170263513512486762687) (3794779447670280895269076583011733112034646207258566116279528532859263060136395235710117012516659065581193344972862651923828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3794779447670280895269076583011733112034646207258566116279528532859263060136395235710117012516659065581193344972862651923828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3794779447670280895269076583011733112034646207258566116279528532859263060136395235710117012516659065581193344972862651923828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3794779447670280895269076583011733112034646207258566116279528532859263060136395235710117012516659065581193344972862651923828125 + (6254036847240612167921705482451589291798753204315400045020889032446500086934192515973263577028755676744170263513512486762687 : Int) * 1) * (3794779447670280895269076583011733112034646207258566116279528532859263060136395235710117012516659065581193344972862651923828125 : Int) = (3801033484517521507436998288494184701326444960462881516324549421891709560223329428226090276093687821257937515236376164410590812 : Int) * 1 * 3794779447670280895269076583011733112034646207258566116279528532859263060136395235710117012516659065581193344972862651923828125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G036082P00LogY ^ 2) * q11EdgeS002G036082P00LogH1)) = N3.frac (3801033484517521507436998288494184701326444960462881516324549421891709560223329428226090276093687821257937515236376164410590812) (3794779447670280895269076583011733112034646207258566116279528532859263060136395235710117012516659065581193344972862651923828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3794779447670280895269076583011733112034646207258566116279528532859263060136395235710117012516659065581193344972862651923828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3794779447670280895269076583011733112034646207258566116279528532859263060136395235710117012516659065581193344972862651923828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3801033484517521507436998288494184701326444960462881516324549421891709560223329428226090276093687821257937515236376164410590812 : Int) * 3794779447670280895269076583011733112034646207258566116279528532859263060136395235710117012516659065581193344972862651923828125 = (3801033484517521507436998288494184701326444960462881516324549421891709560223329428226090276093687821257937515236376164410590812 : Int) * 3794779447670280895269076583011733112034646207258566116279528532859263060136395235710117012516659065581193344972862651923828125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G036082P00LogY ^ 2) * q11EdgeS002G036082P00LogH1)) = q11EdgeS002G036082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082P00LogY ^ 2) 0 5 q11EdgeS002G036082P00LogH1 q11EdgeS002G036082P00LogH0 q11EdgeS002G036082P00LogH1_exact hBridge32
theorem q11EdgeS002G036082P00LogP0_exact : (q11EdgeS002G036082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G036082P00LogP0 := by
  have hBridge1 : q11EdgeS002G036082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G036082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G036082P00LogP1_exact : (q11EdgeS002G036082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G036082P00LogP1 := by
  have hBridge1 : q11EdgeS002G036082P00LogP1 = N3.frac (27573928977485638070569) (5593590397119468467581225) := rfl
  have hBridge2 : q11EdgeS002G036082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G036082P00LogY = N3.frac (166053994163) (2365077249715) := rfl
  have hInt4 : (2365077249715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2365077249715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5593590397119468467581225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (166053994163 : Int) * (166053994163 : Int) * (5593590397119468467581225 : Int) = (27573928977485638070569 : Int) * 2365077249715 * 2365077249715 := rfl
  have hBridge8 : (q11EdgeS002G036082P00LogY * q11EdgeS002G036082P00LogY) = N3.frac (27573928977485638070569) (5593590397119468467581225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P00LogY ^ 2) = (q11EdgeS002G036082P00LogY * q11EdgeS002G036082P00LogY) := pow_two q11EdgeS002G036082P00LogY
  have hBridge10 : (q11EdgeS002G036082P00LogY ^ 2) = N3.frac (27573928977485638070569) (5593590397119468467581225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5593590397119468467581225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5593590397119468467581225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (27573928977485638070569 : Int) * (5593590397119468467581225 : Int) = (27573928977485638070569 : Int) * 1 * 5593590397119468467581225 := rfl
  have hBridge15 : (q11EdgeS002G036082P00LogP0 * (q11EdgeS002G036082P00LogY ^ 2)) = N3.frac (27573928977485638070569) (5593590397119468467581225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5593590397119468467581225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5593590397119468467581225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27573928977485638070569 : Int) * 5593590397119468467581225 = (27573928977485638070569 : Int) * 5593590397119468467581225 := rfl
  have hBridge19 : (q11EdgeS002G036082P00LogP0 * (q11EdgeS002G036082P00LogY ^ 2)) = q11EdgeS002G036082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P00LogY ^ 2) 0 q11EdgeS002G036082P00LogP0 q11EdgeS002G036082P00LogP1 q11EdgeS002G036082P00LogP0_exact hBridge19
theorem q11EdgeS002G036082P00LogP2_exact : (q11EdgeS002G036082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G036082P00LogP2 := by
  have hBridge1 : q11EdgeS002G036082P00LogP2 = N3.frac (760321559255422165862029684291411981023983761) (31288253530747132955027564669738856208801972500625) := rfl
  have hBridge2 : q11EdgeS002G036082P00LogP1 = N3.frac (27573928977485638070569) (5593590397119468467581225) := rfl
  have hBridge3 : q11EdgeS002G036082P00LogY = N3.frac (166053994163) (2365077249715) := rfl
  have hInt4 : (2365077249715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2365077249715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5593590397119468467581225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (166053994163 : Int) * (166053994163 : Int) * (5593590397119468467581225 : Int) = (27573928977485638070569 : Int) * 2365077249715 * 2365077249715 := rfl
  have hBridge8 : (q11EdgeS002G036082P00LogY * q11EdgeS002G036082P00LogY) = N3.frac (27573928977485638070569) (5593590397119468467581225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P00LogY ^ 2) = (q11EdgeS002G036082P00LogY * q11EdgeS002G036082P00LogY) := pow_two q11EdgeS002G036082P00LogY
  have hBridge10 : (q11EdgeS002G036082P00LogY ^ 2) = N3.frac (27573928977485638070569) (5593590397119468467581225) := hBridge9.trans hBridge8
  have hInt11 : (5593590397119468467581225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5593590397119468467581225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31288253530747132955027564669738856208801972500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27573928977485638070569 : Int) * (27573928977485638070569 : Int) * (31288253530747132955027564669738856208801972500625 : Int) = (760321559255422165862029684291411981023983761 : Int) * 5593590397119468467581225 * 5593590397119468467581225 := rfl
  have hBridge15 : (q11EdgeS002G036082P00LogP1 * (q11EdgeS002G036082P00LogY ^ 2)) = N3.frac (760321559255422165862029684291411981023983761) (31288253530747132955027564669738856208801972500625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31288253530747132955027564669738856208801972500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31288253530747132955027564669738856208801972500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (760321559255422165862029684291411981023983761 : Int) * 31288253530747132955027564669738856208801972500625 = (760321559255422165862029684291411981023983761 : Int) * 31288253530747132955027564669738856208801972500625 := rfl
  have hBridge19 : (q11EdgeS002G036082P00LogP1 * (q11EdgeS002G036082P00LogY ^ 2)) = q11EdgeS002G036082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P00LogY ^ 2) 1 q11EdgeS002G036082P00LogP1 q11EdgeS002G036082P00LogP2 q11EdgeS002G036082P00LogP1_exact hBridge19
theorem q11EdgeS002G036082P00LogP3_exact : (q11EdgeS002G036082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G036082P00LogP3 := by
  have hBridge1 : q11EdgeS002G036082P00LogP3 = N3.frac (20965052674960148898679937320597917730339685481816520011606028030009) (175013674492226466835135631104138568032941498970922046759311751758550765625) := rfl
  have hBridge2 : q11EdgeS002G036082P00LogP2 = N3.frac (760321559255422165862029684291411981023983761) (31288253530747132955027564669738856208801972500625) := rfl
  have hBridge3 : q11EdgeS002G036082P00LogY = N3.frac (166053994163) (2365077249715) := rfl
  have hInt4 : (2365077249715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2365077249715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5593590397119468467581225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (166053994163 : Int) * (166053994163 : Int) * (5593590397119468467581225 : Int) = (27573928977485638070569 : Int) * 2365077249715 * 2365077249715 := rfl
  have hBridge8 : (q11EdgeS002G036082P00LogY * q11EdgeS002G036082P00LogY) = N3.frac (27573928977485638070569) (5593590397119468467581225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P00LogY ^ 2) = (q11EdgeS002G036082P00LogY * q11EdgeS002G036082P00LogY) := pow_two q11EdgeS002G036082P00LogY
  have hBridge10 : (q11EdgeS002G036082P00LogY ^ 2) = N3.frac (27573928977485638070569) (5593590397119468467581225) := hBridge9.trans hBridge8
  have hInt11 : (31288253530747132955027564669738856208801972500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5593590397119468467581225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (175013674492226466835135631104138568032941498970922046759311751758550765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (760321559255422165862029684291411981023983761 : Int) * (27573928977485638070569 : Int) * (175013674492226466835135631104138568032941498970922046759311751758550765625 : Int) = (20965052674960148898679937320597917730339685481816520011606028030009 : Int) * 31288253530747132955027564669738856208801972500625 * 5593590397119468467581225 := rfl
  have hBridge15 : (q11EdgeS002G036082P00LogP2 * (q11EdgeS002G036082P00LogY ^ 2)) = N3.frac (20965052674960148898679937320597917730339685481816520011606028030009) (175013674492226466835135631104138568032941498970922046759311751758550765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (175013674492226466835135631104138568032941498970922046759311751758550765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (175013674492226466835135631104138568032941498970922046759311751758550765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20965052674960148898679937320597917730339685481816520011606028030009 : Int) * 175013674492226466835135631104138568032941498970922046759311751758550765625 = (20965052674960148898679937320597917730339685481816520011606028030009 : Int) * 175013674492226466835135631104138568032941498970922046759311751758550765625 := rfl
  have hBridge19 : (q11EdgeS002G036082P00LogP2 * (q11EdgeS002G036082P00LogY ^ 2)) = q11EdgeS002G036082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P00LogY ^ 2) 2 q11EdgeS002G036082P00LogP2 q11EdgeS002G036082P00LogP3 q11EdgeS002G036082P00LogP2_exact hBridge19
theorem q11EdgeS002G036082P00LogP4_exact : (q11EdgeS002G036082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G036082P00LogP4 := by
  have hBridge1 : q11EdgeS002G036082P00LogP4 = N3.frac (578088873468596439767990459743098537701920553908127908235683508516245719610256302791705121) (978954809004310431535599270703008324877733407573508608576155742208088884822357290151758715625390625) := rfl
  have hBridge2 : q11EdgeS002G036082P00LogP3 = N3.frac (20965052674960148898679937320597917730339685481816520011606028030009) (175013674492226466835135631104138568032941498970922046759311751758550765625) := rfl
  have hBridge3 : q11EdgeS002G036082P00LogY = N3.frac (166053994163) (2365077249715) := rfl
  have hInt4 : (2365077249715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2365077249715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5593590397119468467581225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (166053994163 : Int) * (166053994163 : Int) * (5593590397119468467581225 : Int) = (27573928977485638070569 : Int) * 2365077249715 * 2365077249715 := rfl
  have hBridge8 : (q11EdgeS002G036082P00LogY * q11EdgeS002G036082P00LogY) = N3.frac (27573928977485638070569) (5593590397119468467581225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P00LogY ^ 2) = (q11EdgeS002G036082P00LogY * q11EdgeS002G036082P00LogY) := pow_two q11EdgeS002G036082P00LogY
  have hBridge10 : (q11EdgeS002G036082P00LogY ^ 2) = N3.frac (27573928977485638070569) (5593590397119468467581225) := hBridge9.trans hBridge8
  have hInt11 : (175013674492226466835135631104138568032941498970922046759311751758550765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5593590397119468467581225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (978954809004310431535599270703008324877733407573508608576155742208088884822357290151758715625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20965052674960148898679937320597917730339685481816520011606028030009 : Int) * (27573928977485638070569 : Int) * (978954809004310431535599270703008324877733407573508608576155742208088884822357290151758715625390625 : Int) = (578088873468596439767990459743098537701920553908127908235683508516245719610256302791705121 : Int) * 175013674492226466835135631104138568032941498970922046759311751758550765625 * 5593590397119468467581225 := rfl
  have hBridge15 : (q11EdgeS002G036082P00LogP3 * (q11EdgeS002G036082P00LogY ^ 2)) = N3.frac (578088873468596439767990459743098537701920553908127908235683508516245719610256302791705121) (978954809004310431535599270703008324877733407573508608576155742208088884822357290151758715625390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (978954809004310431535599270703008324877733407573508608576155742208088884822357290151758715625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (978954809004310431535599270703008324877733407573508608576155742208088884822357290151758715625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (578088873468596439767990459743098537701920553908127908235683508516245719610256302791705121 : Int) * 978954809004310431535599270703008324877733407573508608576155742208088884822357290151758715625390625 = (578088873468596439767990459743098537701920553908127908235683508516245719610256302791705121 : Int) * 978954809004310431535599270703008324877733407573508608576155742208088884822357290151758715625390625 := rfl
  have hBridge19 : (q11EdgeS002G036082P00LogP3 * (q11EdgeS002G036082P00LogY ^ 2)) = q11EdgeS002G036082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P00LogY ^ 2) 3 q11EdgeS002G036082P00LogP3 q11EdgeS002G036082P00LogP4 q11EdgeS002G036082P00LogP3_exact hBridge19
theorem q11EdgeS002G036082P00LogP5_exact : (q11EdgeS002G036082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G036082P00LogP5 := by
  have hBridge1 : q11EdgeS002G036082P00LogP5 = N3.frac (15940181539697759835166323244591206253381351791222424725767977430719573347206225465208113668732526340260036683849) (5475872218860434192307469816755747636413630890705001610792970465886382482159300484430183279244818276451938448734289541015625) := rfl
  have hBridge2 : q11EdgeS002G036082P00LogP4 = N3.frac (578088873468596439767990459743098537701920553908127908235683508516245719610256302791705121) (978954809004310431535599270703008324877733407573508608576155742208088884822357290151758715625390625) := rfl
  have hBridge3 : q11EdgeS002G036082P00LogY = N3.frac (166053994163) (2365077249715) := rfl
  have hInt4 : (2365077249715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2365077249715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5593590397119468467581225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (166053994163 : Int) * (166053994163 : Int) * (5593590397119468467581225 : Int) = (27573928977485638070569 : Int) * 2365077249715 * 2365077249715 := rfl
  have hBridge8 : (q11EdgeS002G036082P00LogY * q11EdgeS002G036082P00LogY) = N3.frac (27573928977485638070569) (5593590397119468467581225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P00LogY ^ 2) = (q11EdgeS002G036082P00LogY * q11EdgeS002G036082P00LogY) := pow_two q11EdgeS002G036082P00LogY
  have hBridge10 : (q11EdgeS002G036082P00LogY ^ 2) = N3.frac (27573928977485638070569) (5593590397119468467581225) := hBridge9.trans hBridge8
  have hInt11 : (978954809004310431535599270703008324877733407573508608576155742208088884822357290151758715625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5593590397119468467581225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5475872218860434192307469816755747636413630890705001610792970465886382482159300484430183279244818276451938448734289541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (578088873468596439767990459743098537701920553908127908235683508516245719610256302791705121 : Int) * (27573928977485638070569 : Int) * (5475872218860434192307469816755747636413630890705001610792970465886382482159300484430183279244818276451938448734289541015625 : Int) = (15940181539697759835166323244591206253381351791222424725767977430719573347206225465208113668732526340260036683849 : Int) * 978954809004310431535599270703008324877733407573508608576155742208088884822357290151758715625390625 * 5593590397119468467581225 := rfl
  have hBridge15 : (q11EdgeS002G036082P00LogP4 * (q11EdgeS002G036082P00LogY ^ 2)) = N3.frac (15940181539697759835166323244591206253381351791222424725767977430719573347206225465208113668732526340260036683849) (5475872218860434192307469816755747636413630890705001610792970465886382482159300484430183279244818276451938448734289541015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5475872218860434192307469816755747636413630890705001610792970465886382482159300484430183279244818276451938448734289541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5475872218860434192307469816755747636413630890705001610792970465886382482159300484430183279244818276451938448734289541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15940181539697759835166323244591206253381351791222424725767977430719573347206225465208113668732526340260036683849 : Int) * 5475872218860434192307469816755747636413630890705001610792970465886382482159300484430183279244818276451938448734289541015625 = (15940181539697759835166323244591206253381351791222424725767977430719573347206225465208113668732526340260036683849 : Int) * 5475872218860434192307469816755747636413630890705001610792970465886382482159300484430183279244818276451938448734289541015625 := rfl
  have hBridge19 : (q11EdgeS002G036082P00LogP4 * (q11EdgeS002G036082P00LogY ^ 2)) = q11EdgeS002G036082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P00LogY ^ 2) 4 q11EdgeS002G036082P00LogP4 q11EdgeS002G036082P00LogP5 q11EdgeS002G036082P00LogP4_exact hBridge19
theorem q11EdgeS002G036082P00LogP6_exact : (q11EdgeS002G036082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G036082P00LogP6 := by
  have hBridge1 : q11EdgeS002G036082P00LogP6 = N3.frac (439533433663853694748337835894343837325204709657455318414109201909348252975826813819537419287242449676239287347483783993354589404540081) (30629786259271001043999372828688812148679222497955122850391974859210666542444153184300160344594055712134998772535563569621959213617982780273681640625) := rfl
  have hBridge2 : q11EdgeS002G036082P00LogP5 = N3.frac (15940181539697759835166323244591206253381351791222424725767977430719573347206225465208113668732526340260036683849) (5475872218860434192307469816755747636413630890705001610792970465886382482159300484430183279244818276451938448734289541015625) := rfl
  have hBridge3 : q11EdgeS002G036082P00LogY = N3.frac (166053994163) (2365077249715) := rfl
  have hInt4 : (2365077249715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2365077249715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5593590397119468467581225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (166053994163 : Int) * (166053994163 : Int) * (5593590397119468467581225 : Int) = (27573928977485638070569 : Int) * 2365077249715 * 2365077249715 := rfl
  have hBridge8 : (q11EdgeS002G036082P00LogY * q11EdgeS002G036082P00LogY) = N3.frac (27573928977485638070569) (5593590397119468467581225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P00LogY ^ 2) = (q11EdgeS002G036082P00LogY * q11EdgeS002G036082P00LogY) := pow_two q11EdgeS002G036082P00LogY
  have hBridge10 : (q11EdgeS002G036082P00LogY ^ 2) = N3.frac (27573928977485638070569) (5593590397119468467581225) := hBridge9.trans hBridge8
  have hInt11 : (5475872218860434192307469816755747636413630890705001610792970465886382482159300484430183279244818276451938448734289541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5593590397119468467581225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (30629786259271001043999372828688812148679222497955122850391974859210666542444153184300160344594055712134998772535563569621959213617982780273681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15940181539697759835166323244591206253381351791222424725767977430719573347206225465208113668732526340260036683849 : Int) * (27573928977485638070569 : Int) * (30629786259271001043999372828688812148679222497955122850391974859210666542444153184300160344594055712134998772535563569621959213617982780273681640625 : Int) = (439533433663853694748337835894343837325204709657455318414109201909348252975826813819537419287242449676239287347483783993354589404540081 : Int) * 5475872218860434192307469816755747636413630890705001610792970465886382482159300484430183279244818276451938448734289541015625 * 5593590397119468467581225 := rfl
  have hBridge15 : (q11EdgeS002G036082P00LogP5 * (q11EdgeS002G036082P00LogY ^ 2)) = N3.frac (439533433663853694748337835894343837325204709657455318414109201909348252975826813819537419287242449676239287347483783993354589404540081) (30629786259271001043999372828688812148679222497955122850391974859210666542444153184300160344594055712134998772535563569621959213617982780273681640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (30629786259271001043999372828688812148679222497955122850391974859210666542444153184300160344594055712134998772535563569621959213617982780273681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (30629786259271001043999372828688812148679222497955122850391974859210666542444153184300160344594055712134998772535563569621959213617982780273681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (439533433663853694748337835894343837325204709657455318414109201909348252975826813819537419287242449676239287347483783993354589404540081 : Int) * 30629786259271001043999372828688812148679222497955122850391974859210666542444153184300160344594055712134998772535563569621959213617982780273681640625 = (439533433663853694748337835894343837325204709657455318414109201909348252975826813819537419287242449676239287347483783993354589404540081 : Int) * 30629786259271001043999372828688812148679222497955122850391974859210666542444153184300160344594055712134998772535563569621959213617982780273681640625 := rfl
  have hBridge19 : (q11EdgeS002G036082P00LogP5 * (q11EdgeS002G036082P00LogY ^ 2)) = q11EdgeS002G036082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P00LogY ^ 2) 5 q11EdgeS002G036082P00LogP5 q11EdgeS002G036082P00LogP6 q11EdgeS002G036082P00LogP5_exact hBridge19
def q11EdgeS002G036082P00LogPositive : QI := ⟨((209862053881 : Rat) / 137438953472), ((839448215525 : Rat) / 549755813888)⟩
theorem q11EdgeS002G036082P00LogPositive_exact : logPos q11EdgeS002G036082P00LogArgument q11EdgeS002G036082P00LogK = q11EdgeS002G036082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G036082P00LogArgument q11EdgeS002G036082P00LogK q11EdgeS002G036082P00LogDown q11EdgeS002G036082P00LogUp q11EdgeS002G036082P00LogY q11EdgeS002G036082P00LogH0 q11EdgeS002G036082P00LogP6 q11EdgeS002G036082P00LogPositive
    q11EdgeS002G036082P00LogDown_exact q11EdgeS002G036082P00LogUp_exact q11EdgeS002G036082P00LogY_exact q11EdgeS002G036082P00LogH0_exact q11EdgeS002G036082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P00LogDown = N3.frac (1265565621939) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G036082P00LogUp = N3.frac (316391405485) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G036082P00LogY = N3.frac (166053994163) (2365077249715) := rfl
  have hBridge7 : q11EdgeS002G036082P00LogH0 = N3.frac (3801033484517521507436998288494184701326444960462881516324549421891709560223329428226090276093687821257937515236376164410590812) (3794779447670280895269076583011733112034646207258566116279528532859263060136395235710117012516659065581193344972862651923828125) := rfl
  have hBridge8 : q11EdgeS002G036082P00LogP6 = N3.frac (439533433663853694748337835894343837325204709657455318414109201909348252975826813819537419287242449676239287347483783993354589404540081) (30629786259271001043999372828688812148679222497955122850391974859210666542444153184300160344594055712134998772535563569621959213617982780273681640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1265565621939 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1265565621938 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G036082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2365077249715 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2365077249714 rfl
  have hInt15 : (0 : Int) * 2365077249715 ≤ (166053994163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 166053994163 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G036082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2365077249715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3794779447670280895269076583011733112034646207258566116279528532859263060136395235710117012516659065581193344972862651923828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8974946539371034703924495599837099640186499019656145420164876230651654883429080296847512698963732253445090574356079222122448775549365234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (166053994163 : Int) * (3801033484517521507436998288494184701326444960462881516324549421891709560223329428226090276093687821257937515236376164410590812 : Int) * (8974946539371034703924495599837099640186499019656145420164876230651654883429080296847512698963732253445090574356079222122448775549365234375 : Int) = (631176792051440067267170274887854336453505389822244093089917318916410963731416041851081322150772295912309743472479931170308575031229430356 : Int) * 2365077249715 * 3794779447670280895269076583011733112034646207258566116279528532859263060136395235710117012516659065581193344972862651923828125 := rfl
  have hBridge21 : (q11EdgeS002G036082P00LogY * q11EdgeS002G036082P00LogH0) = N3.frac (631176792051440067267170274887854336453505389822244093089917318916410963731416041851081322150772295912309743472479931170308575031229430356) (8974946539371034703924495599837099640186499019656145420164876230651654883429080296847512698963732253445090574356079222122448775549365234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (8974946539371034703924495599837099640186499019656145420164876230651654883429080296847512698963732253445090574356079222122448775549365234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8974946539371034703924495599837099640186499019656145420164876230651654883429080296847512698963732253445090574356079222122448775549365234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (631176792051440067267170274887854336453505389822244093089917318916410963731416041851081322150772295912309743472479931170308575031229430356 : Int) * (8974946539371034703924495599837099640186499019656145420164876230651654883429080296847512698963732253445090574356079222122448775549365234375 : Int) = (1262353584102880134534340549775708672907010779644488186179834637832821927462832083702162644301544591824619486944959862340617150062458860712 : Int) * 1 * 8974946539371034703924495599837099640186499019656145420164876230651654883429080296847512698963732253445090574356079222122448775549365234375 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G036082P00LogY * q11EdgeS002G036082P00LogH0)) = N3.frac (1262353584102880134534340549775708672907010779644488186179834637832821927462832083702162644301544591824619486944959862340617150062458860712) (8974946539371034703924495599837099640186499019656145420164876230651654883429080296847512698963732253445090574356079222122448775549365234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2365077249715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (30629786259271001043999372828688812148679222497955122850391974859210666542444153184300160344594055712134998772535563569621959213617982780273681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (72441810645434957069996930393860235686188535215228254162500003309729387561995786127106782744826015951793728647743311564269051219213522888635908129606864013671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (166053994163 : Int) * (439533433663853694748337835894343837325204709657455318414109201909348252975826813819537419287242449676239287347483783993354589404540081 : Int) * (72441810645434957069996930393860235686188535215228254162500003309729387561995786127106782744826015951793728647743311564269051219213522888635908129606864013671875 : Int) = (72986282228060909131826474755551423447914564390239195173369795830699503254782193122088354357683841358904059860990352019969655819770760256073547203 : Int) * 2365077249715 * 30629786259271001043999372828688812148679222497955122850391974859210666542444153184300160344594055712134998772535563569621959213617982780273681640625 := rfl
  have hBridge31 : (q11EdgeS002G036082P00LogY * q11EdgeS002G036082P00LogP6) = N3.frac (72986282228060909131826474755551423447914564390239195173369795830699503254782193122088354357683841358904059860990352019969655819770760256073547203) (72441810645434957069996930393860235686188535215228254162500003309729387561995786127106782744826015951793728647743311564269051219213522888635908129606864013671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2365077249715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2365077249715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5593590397119468467581225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (166053994163 : Int) * (166053994163 : Int) * (5593590397119468467581225 : Int) = (27573928977485638070569 : Int) * 2365077249715 * 2365077249715 := rfl
  have hBridge36 : (q11EdgeS002G036082P00LogY * q11EdgeS002G036082P00LogY) = N3.frac (27573928977485638070569) (5593590397119468467581225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G036082P00LogY ^ 2) = (q11EdgeS002G036082P00LogY * q11EdgeS002G036082P00LogY) := pow_two q11EdgeS002G036082P00LogY
  have hBridge38 : (q11EdgeS002G036082P00LogY ^ 2) = N3.frac (27573928977485638070569) (5593590397119468467581225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5593590397119468467581225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5593590397119468467581225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5593590397119468467581225 - (27573928977485638070569 : Int) * 1) * (5593590397119468467581225 : Int) = (5566016468141982829510656 : Int) * 1 * 5593590397119468467581225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G036082P00LogY ^ 2)) = N3.frac (5566016468141982829510656) (5593590397119468467581225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (72441810645434957069996930393860235686188535215228254162500003309729387561995786127106782744826015951793728647743311564269051219213522888635908129606864013671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5593590397119468467581225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (72084704529340660647344901046488119913513879806307267356877436294892942023032286800386957698179206811107335337896418556666301516360238519899243570790400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5566016468141982829510656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (72986282228060909131826474755551423447914564390239195173369795830699503254782193122088354357683841358904059860990352019969655819770760256073547203 : Int) * 5593590397119468467581225 * (72084704529340660647344901046488119913513879806307267356877436294892942023032286800386957698179206811107335337896418556666301516360238519899243570790400000000000 : Int) = (72986282228060909131826474755551423447914564390239195173369795830699503254782193122088354357683841358904059860990352019969655819770760256073547203 : Int) * 72441810645434957069996930393860235686188535215228254162500003309729387561995786127106782744826015951793728647743311564269051219213522888635908129606864013671875 * (5566016468141982829510656 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G036082P00LogY * q11EdgeS002G036082P00LogP6) / ((1 : Rat) - (q11EdgeS002G036082P00LogY ^ 2))) = N3.frac (72986282228060909131826474755551423447914564390239195173369795830699503254782193122088354357683841358904059860990352019969655819770760256073547203) (72084704529340660647344901046488119913513879806307267356877436294892942023032286800386957698179206811107335337896418556666301516360238519899243570790400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (72084704529340660647344901046488119913513879806307267356877436294892942023032286800386957698179206811107335337896418556666301516360238519899243570790400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (36042352264670330323672450523244059956756939903153633678438718147446471011516143400193478849089603405553667668948209278333150758180119259949621785395200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (72986282228060909131826474755551423447914564390239195173369795830699503254782193122088354357683841358904059860990352019969655819770760256073547203 : Int) * (36042352264670330323672450523244059956756939903153633678438718147446471011516143400193478849089603405553667668948209278333150758180119259949621785395200000000000 : Int) = (72986282228060909131826474755551423447914564390239195173369795830699503254782193122088354357683841358904059860990352019969655819770760256073547203 : Int) * 1 * 72084704529340660647344901046488119913513879806307267356877436294892942023032286800386957698179206811107335337896418556666301516360238519899243570790400000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G036082P00LogY * q11EdgeS002G036082P00LogP6) / ((1 : Rat) - (q11EdgeS002G036082P00LogY ^ 2)))) = N3.frac (72986282228060909131826474755551423447914564390239195173369795830699503254782193122088354357683841358904059860990352019969655819770760256073547203) (36042352264670330323672450523244059956756939903153633678438718147446471011516143400193478849089603405553667668948209278333150758180119259949621785395200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G036082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G036082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G036082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G036082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((316391405485 : Int) * 1099511627776 - (1265565621939 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G036082P00LogUp - q11EdgeS002G036082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1265565621939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1265565621939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1265565621939 : Int) = (1 : Int) * 1099511627776 * (1265565621939 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G036082P00LogUp - q11EdgeS002G036082P00LogDown) / q11EdgeS002G036082P00LogDown) = N3.frac (1) (1265565621939) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (8974946539371034703924495599837099640186499019656145420164876230651654883429080296847512698963732253445090574356079222122448775549365234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (36042352264670330323672450523244059956756939903153633678438718147446471011516143400193478849089603405553667668948209278333150758180119259949621785395200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (8325783373138846304768336070869377850010853117628489379719343892060134803660229125444693614139698386682897231527036343294957825139607549048362632426291200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1262353584102880134534340549775708672907010779644488186179834637832821927462832083702162644301544591824619486944959862340617150062458860712 : Int) * 36042352264670330323672450523244059956756939903153633678438718147446471011516143400193478849089603405553667668948209278333150758180119259949621785395200000000000 - (72986282228060909131826474755551423447914564390239195173369795830699503254782193122088354357683841358904059860990352019969655819770760256073547203 : Int) * 8974946539371034703924495599837099640186499019656145420164876230651654883429080296847512698963732253445090574356079222122448775549365234375) * (8325783373138846304768336070869377850010853117628489379719343892060134803660229125444693614139698386682897231527036343294957825139607549048362632426291200000000000 : Int) = (1171046806289097534962478616590739682527362479754546492103597879298469962077691268237507293843935694610682679978432244007947934529151729564623271677431131381220619 : Int) * 8974946539371034703924495599837099640186499019656145420164876230651654883429080296847512698963732253445090574356079222122448775549365234375 * 36042352264670330323672450523244059956756939903153633678438718147446471011516143400193478849089603405553667668948209278333150758180119259949621785395200000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G036082P00LogY * q11EdgeS002G036082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G036082P00LogY * q11EdgeS002G036082P00LogP6) / ((1 : Rat) - (q11EdgeS002G036082P00LogY ^ 2))))) = N3.frac (1171046806289097534962478616590739682527362479754546492103597879298469962077691268237507293843935694610682679978432244007947934529151729564623271677431131381220619) (8325783373138846304768336070869377850010853117628489379719343892060134803660229125444693614139698386682897231527036343294957825139607549048362632426291200000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G036082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (8325783373138846304768336070869377850010853117628489379719343892060134803660229125444693614139698386682897231527036343294957825139607549048362632426291200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (81306478253309045945003281942083768066512237476840716598821717695899753941994425053170836075582992057450168276631214289989822511128979971175416332288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1171046806289097534962478616590739682527362479754546492103597879298469962077691268237507293843935694610682679978432244007947934529151729564623271677431131381220619 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 8325783373138846304768336070869377850010853117628489379719343892060134803660229125444693614139698386682897231527036343294957825139607549048362632426291200000000000) * (81306478253309045945003281942083768066512237476840716598821717695899753941994425053170836075582992057450168276631214289989822511128979971175416332288000000000000000000000 : Int) = (124150716292746312091718306049544380274616462268950826426227244782464613884289616460563804947483441085456221282152325384488377824732955789173023601488482166808331502534067 : Int) * 8325783373138846304768336070869377850010853117628489379719343892060134803660229125444693614139698386682897231527036343294957825139607549048362632426291200000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G036082P00LogY * q11EdgeS002G036082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G036082P00LogY * q11EdgeS002G036082P00LogP6) / ((1 : Rat) - (q11EdgeS002G036082P00LogY ^ 2))))) + ((q11EdgeS002G036082P00LogK : Rat) * L2.lo)) = N3.frac (124150716292746312091718306049544380274616462268950826426227244782464613884289616460563804947483441085456221282152325384488377824732955789173023601488482166808331502534067) (81306478253309045945003281942083768066512237476840716598821717695899753941994425053170836075582992057450168276631214289989822511128979971175416332288000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (8974946539371034703924495599837099640186499019656145420164876230651654883429080296847512698963732253445090574356079222122448775549365234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (36042352264670330323672450523244059956756939903153633678438718147446471011516143400193478849089603405553667668948209278333150758180119259949621785395200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1665156674627769260953667214173875570002170623525697875943868778412026960732045825088938722827939677336579446305407268658991565027921509809672526485258240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1262353584102880134534340549775708672907010779644488186179834637832821927462832083702162644301544591824619486944959862340617150062458860712 : Int) * 36042352264670330323672450523244059956756939903153633678438718147446471011516143400193478849089603405553667668948209278333150758180119259949621785395200000000000 + (72986282228060909131826474755551423447914564390239195173369795830699503254782193122088354357683841358904059860990352019969655819770760256073547203 : Int) * 8974946539371034703924495599837099640186499019656145420164876230651654883429080296847512698963732253445090574356079222122448775549365234375) * (1665156674627769260953667214173875570002170623525697875943868778412026960732045825088938722827939677336579446305407268658991565027921509809672526485258240000000000 : Int) = (234209361257826250924973596146151717271739908902435885726469233961328011784673010281602200643431619886079185982628011536720742414356991109122401153733887472005681 : Int) * 8974946539371034703924495599837099640186499019656145420164876230651654883429080296847512698963732253445090574356079222122448775549365234375 * 36042352264670330323672450523244059956756939903153633678438718147446471011516143400193478849089603405553667668948209278333150758180119259949621785395200000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G036082P00LogY * q11EdgeS002G036082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G036082P00LogY * q11EdgeS002G036082P00LogP6) / ((1 : Rat) - (q11EdgeS002G036082P00LogY ^ 2))))) = N3.frac (234209361257826250924973596146151717271739908902435885726469233961328011784673010281602200643431619886079185982628011536720742414356991109122401153733887472005681) (1665156674627769260953667214173875570002170623525697875943868778412026960732045825088938722827939677336579446305407268658991565027921509809672526485258240000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1665156674627769260953667214173875570002170623525697875943868778412026960732045825088938722827939677336579446305407268658991565027921509809672526485258240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1265565621939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1665156674627769260953667214173875570002170623525697875943868778412026960732045825088938722827939677336579446305407268658991565027921509809672526485258240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((234209361257826250924973596146151717271739908902435885726469233961328011784673010281602200643431619886079185982628011536720742414356991109122401153733887472005681 : Int) * 1265565621939 + (1 : Int) * 1665156674627769260953667214173875570002170623525697875943868778412026960732045825088938722827939677336579446305407268658991565027921509809672526485258240000000000) * (1665156674627769260953667214173875570002170623525697875943868778412026960732045825088938722827939677336579446305407268658991565027921509809672526485258240000000000 : Int) = (234209361259141992002134452737956705054723460761878040585312001517424978520495059919749838990877142281931778558411164086220210071497933178828462572066047472005681 : Int) * 1665156674627769260953667214173875570002170623525697875943868778412026960732045825088938722827939677336579446305407268658991565027921509809672526485258240000000000 * 1265565621939 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G036082P00LogY * q11EdgeS002G036082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G036082P00LogY * q11EdgeS002G036082P00LogP6) / ((1 : Rat) - (q11EdgeS002G036082P00LogY ^ 2))))) + ((q11EdgeS002G036082P00LogUp - q11EdgeS002G036082P00LogDown) / q11EdgeS002G036082P00LogDown)) = N3.frac (234209361259141992002134452737956705054723460761878040585312001517424978520495059919749838990877142281931778558411164086220210071497933178828462572066047472005681) (1665156674627769260953667214173875570002170623525697875943868778412026960732045825088938722827939677336579446305407268658991565027921509809672526485258240000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G036082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1665156674627769260953667214173875570002170623525697875943868778412026960732045825088938722827939677336579446305407268658991565027921509809672526485258240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (81306478253309045945003281942083768066512237476840716598821717695899753941994425053170836075582992057450168276631214289989822511128979971175416332288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((234209361259141992002134452737956705054723460761878040585312001517424978520495059919749838990877142281931778558411164086220210071497933178828462572066047472005681 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1665156674627769260953667214173875570002170623525697875943868778412026960732045825088938722827939677336579446305407268658991565027921509809672526485258240000000000) * (81306478253309045945003281942083768066512237476840716598821717695899753941994425053170836075582992057450168276631214289989822511128979971175416332288000000000000000000000 : Int) = (124150716292810886555242185091002598393325363598995577075865758791487191123393353952217732395899168380865065032561534107110632808047330877220962633062489208574977120354893 : Int) * 1665156674627769260953667214173875570002170623525697875943868778412026960732045825088938722827939677336579446305407268658991565027921509809672526485258240000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G036082P00LogY * q11EdgeS002G036082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G036082P00LogY * q11EdgeS002G036082P00LogP6) / ((1 : Rat) - (q11EdgeS002G036082P00LogY ^ 2))))) + ((q11EdgeS002G036082P00LogUp - q11EdgeS002G036082P00LogDown) / q11EdgeS002G036082P00LogDown)) + ((q11EdgeS002G036082P00LogK : Rat) * L2.hi)) = N3.frac (124150716292810886555242185091002598393325363598995577075865758791487191123393353952217732395899168380865065032561534107110632808047330877220962633062489208574977120354893) (81306478253309045945003281942083768066512237476840716598821717695899753941994425053170836075582992057450168276631214289989822511128979971175416332288000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (81306478253309045945003281942083768066512237476840716598821717695899753941994425053170836075582992057450168276631214289989822511128979971175416332288000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1678896431048 : Int) * 81306478253309045945003281942083768066512237476840716598821717695899753941994425053170836075582992057450168276631214289989822511128979971175416332288000000000000000000000 ≤ (124150716292746312091718306049544380274616462268950826426227244782464613884289616460563804947483441085456221282152325384488377824732955789173023601488482166808331502534067 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31479616146239552180545215777505338535697815468959647568187956638796875087998565381148761493348082782182608344011036848420517454393463146413715665152128949851876063444992 rfl
  have hInt114 : (124150716292746312091718306049544380274616462268950826426227244782464613884289616460563804947483441085456221282152325384488377824732955789173023601488482166808331502534067 : Int) * 1099511627776 < ((1678896431048 : Int)+1) * 81306478253309045945003281942083768066512237476840716598821717695899753941994425053170836075582992057450168276631214289989822511128979971175416332288000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49826862107069493764458066164578429530814422007881069030633761057102878853995859672022074582234909275267559932620177441569305056735516824761700667135871050148123936555007 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G036082P00LogY * q11EdgeS002G036082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G036082P00LogY * q11EdgeS002G036082P00LogP6) / ((1 : Rat) - (q11EdgeS002G036082P00LogY ^ 2))))) + ((q11EdgeS002G036082P00LogK : Rat) * L2.lo))) = N3.frac (1678896431048) 1099511627776 := root129_rdn_cert (1678896431048 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (81306478253309045945003281942083768066512237476840716598821717695899753941994425053170836075582992057450168276631214289989822511128979971175416332288000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1678896431050 : Int)-1) * 81306478253309045945003281942083768066512237476840716598821717695899753941994425053170836075582992057450168276631214289989822511128979971175416332288000000000000000000000 < (124150716292810886555242185091002598393325363598995577075865758791487191123393353952217732395899168380865065032561534107110632808047330877220962633062489208574977120354893 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21173511394832688154997926229502071367260779700194935011559689844535489919813123598960516351656894163206188777913074426146967543077250103179841236595070943365465236307967 rfl
  have hInt118 : (124150716292810886555242185091002598393325363598995577075865758791487191123393353952217732395899168380865065032561534107110632808047330877220962633062489208574977120354893 : Int) * 1099511627776 ≤ (1678896431050 : Int) * 81306478253309045945003281942083768066512237476840716598821717695899753941994425053170836075582992057450168276631214289989822511128979971175416332288000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60132966858476357790005355712581696699251457776645781587262027851364264022181301454210319723926097894243979498718139863842854968051729867995575095692929056634534763692032 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G036082P00LogY * q11EdgeS002G036082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G036082P00LogY * q11EdgeS002G036082P00LogP6) / ((1 : Rat) - (q11EdgeS002G036082P00LogY ^ 2))))) + ((q11EdgeS002G036082P00LogUp - q11EdgeS002G036082P00LogDown) / q11EdgeS002G036082P00LogDown)) + ((q11EdgeS002G036082P00LogK : Rat) * L2.hi))) = N3.frac (1678896431050) 1099511627776 := root129_rup_cert (1678896431050 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G036082P00LogPositive.lo = N3.frac (209862053881) (137438953472) := rfl
  have hBridge121 : q11EdgeS002G036082P00LogPositive.hi = N3.frac (839448215525) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1678896431048 : Int) * 137438953472 = (209862053881 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G036082P00LogY * q11EdgeS002G036082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G036082P00LogY * q11EdgeS002G036082P00LogP6) / ((1 : Rat) - (q11EdgeS002G036082P00LogY ^ 2))))) + ((q11EdgeS002G036082P00LogK : Rat) * L2.lo))) = q11EdgeS002G036082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1678896431050 : Int) * 549755813888 = (839448215525 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G036082P00LogY * q11EdgeS002G036082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G036082P00LogY * q11EdgeS002G036082P00LogP6) / ((1 : Rat) - (q11EdgeS002G036082P00LogY ^ 2))))) + ((q11EdgeS002G036082P00LogUp - q11EdgeS002G036082P00LogDown) / q11EdgeS002G036082P00LogDown)) + ((q11EdgeS002G036082P00LogK : Rat) * L2.hi))) = q11EdgeS002G036082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G036082P00LogValue : QI := ⟨((209862053881 : Rat) / 137438953472), ((839448215525 : Rat) / 549755813888)⟩
theorem q11EdgeS002G036082P00LogValue_exact : logI q11EdgeS002G036082P00LogArgument = q11EdgeS002G036082P00LogValue := by
  refine q11LogI082_exact q11EdgeS002G036082P00LogArgument q11EdgeS002G036082P00LogK q11EdgeS002G036082P00LogPositive q11EdgeS002G036082P00LogValue q11EdgeS002G036082P00LogK_exact q11EdgeS002G036082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P00LogArgument = N3.frac (116957771128670041454384104331984561943540801) (25402955620278014310395841134808420025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25402955620278014310395841134808420025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25402955620278014310395841134808420024999999 rfl
  have hInt7 : (0 : Int) * 25402955620278014310395841134808420025000000 < (116957771128670041454384104331984561943540801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116957771128670041454384104331984561943540800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G036082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G036082P00LogPositive.lo = N3.frac (209862053881) (137438953472) := rfl
  have hBridge10 : q11EdgeS002G036082P00LogPositive.hi = N3.frac (839448215525) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G036082P00LogValue.lo = N3.frac (209862053881) (137438953472) := rfl
  have hBridge12 : q11EdgeS002G036082P00LogValue.hi = N3.frac (839448215525) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (209862053881 : Int) * 137438953472 = (209862053881 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS002G036082P00LogPositive.lo = q11EdgeS002G036082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (839448215525 : Int) * 549755813888 = (839448215525 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G036082P00LogPositive.hi = q11EdgeS002G036082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G036082P00AtanMagnitude : Rat := ((3588646059788451436533 : Rat) / 341946429650000000000)
def q11EdgeS002G036082P00AtanReduced : Rat := ((341946429650000000000 : Rat) / 3588646059788451436533)
def q11EdgeS002G036082P00AtanRatio : Rat := ((341946429650000000000 : Rat) / 3588646059788451436533)
def q11EdgeS002G036082P00AtanDown : Rat := ((26191916757 : Rat) / 274877906944)
def q11EdgeS002G036082P00AtanUp : Rat := ((104767667029 : Rat) / 1099511627776)
def q11EdgeS002G036082P00AtanIndex : Nat := 0
theorem q11EdgeS002G036082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G036082P00AtanArgument = q11EdgeS002G036082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G036082P00AtanArgument = N3.frac (3588646059788451436533) (341946429650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (341946429650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 341946429649999999999 rfl
  have hInt5 : (0 : Int) * 341946429650000000000 ≤ (3588646059788451436533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3588646059788451436533 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G036082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G036082P00AtanMagnitude = N3.frac (3588646059788451436533) (341946429650000000000) := rfl
  have hInt8 : (341946429650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (341946429650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3588646059788451436533 : Int) * 341946429650000000000 = (3588646059788451436533 : Int) * 341946429650000000000 := rfl
  have hBridge11 : q11EdgeS002G036082P00AtanArgument = q11EdgeS002G036082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G036082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G036082P00AtanMagnitude = q11EdgeS002G036082P00AtanReduced := by
  have hBridge1 : q11EdgeS002G036082P00AtanMagnitude = N3.frac (3588646059788451436533) (341946429650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (341946429650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 341946429649999999999 rfl
  have hInt5 : (1 : Int) * 341946429650000000000 < (3588646059788451436533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3246699630138451436532 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G036082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (341946429650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3588646059788451436533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3588646059788451436533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 341946429650000000000 * (3588646059788451436533 : Int) = (341946429650000000000 : Int) * 1 * (3588646059788451436533 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G036082P00AtanMagnitude) = N3.frac (341946429650000000000) (3588646059788451436533) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G036082P00AtanReduced = N3.frac (341946429650000000000) (3588646059788451436533) := rfl
  have hInt14 : (3588646059788451436533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3588646059788451436533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (341946429650000000000 : Int) * 3588646059788451436533 = (341946429650000000000 : Int) * 3588646059788451436533 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G036082P00AtanMagnitude) = q11EdgeS002G036082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G036082P00AtanIndex_exact : atIdx q11EdgeS002G036082P00AtanReduced = q11EdgeS002G036082P00AtanIndex := by
  have hBridge1 : q11EdgeS002G036082P00AtanReduced = N3.frac (341946429650000000000) (3588646059788451436533) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3588646059788451436533 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3588646059788451436532 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (341946429650000000000 : Int) * 8 < (1 : Int) * 3588646059788451436533 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 853074622588451436532 rfl
  have hBridge13 : q11EdgeS002G036082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G036082P00AtanIndex]
theorem q11EdgeS002G036082P00AtanRatio_exact : (q11EdgeS002G036082P00AtanReduced - (q11EdgeS002G036082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G036082P00AtanReduced * ((q11EdgeS002G036082P00AtanIndex : Rat) / 4)) = q11EdgeS002G036082P00AtanRatio := by
  have hBridge1 : q11EdgeS002G036082P00AtanReduced = N3.frac (341946429650000000000) (3588646059788451436533) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G036082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G036082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G036082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G036082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3588646059788451436533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3588646059788451436533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((341946429650000000000 : Int) * 1 - (0 : Int) * 3588646059788451436533) * (3588646059788451436533 : Int) = (341946429650000000000 : Int) * 3588646059788451436533 * 1 := rfl
  have hBridge16 : (q11EdgeS002G036082P00AtanReduced - ((q11EdgeS002G036082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (341946429650000000000) (3588646059788451436533) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3588646059788451436533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (341946429650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3588646059788451436533 * 1 := rfl
  have hBridge22 : (q11EdgeS002G036082P00AtanReduced * ((q11EdgeS002G036082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G036082P00AtanReduced * ((q11EdgeS002G036082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3588646059788451436533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3588646059788451436533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (341946429650000000000 : Int) * 1 * (3588646059788451436533 : Int) = (341946429650000000000 : Int) * 3588646059788451436533 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G036082P00AtanReduced - ((q11EdgeS002G036082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G036082P00AtanReduced * ((q11EdgeS002G036082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (341946429650000000000) (3588646059788451436533) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G036082P00AtanRatio = N3.frac (341946429650000000000) (3588646059788451436533) := rfl
  have hInt35 : (3588646059788451436533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3588646059788451436533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (341946429650000000000 : Int) * 3588646059788451436533 = (341946429650000000000 : Int) * 3588646059788451436533 := rfl
  have hBridge38 : ((q11EdgeS002G036082P00AtanReduced - ((q11EdgeS002G036082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G036082P00AtanReduced * ((q11EdgeS002G036082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G036082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G036082P00AtanDown_exact : rdn q11EdgeS002G036082P00AtanRatio = q11EdgeS002G036082P00AtanDown := by
  have hBridge1 : q11EdgeS002G036082P00AtanRatio = N3.frac (341946429650000000000) (3588646059788451436533) := rfl
  have hInt2 : 0 < (3588646059788451436533 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (104767667028 : Int) * 3588646059788451436533 ≤ (341946429650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3402309735962381266076 rfl
  have hInt4 : (341946429650000000000 : Int) * 1099511627776 < ((104767667028 : Int)+1) * 3588646059788451436533 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186336323826070170456 rfl
  have hBridge5 : (rdn q11EdgeS002G036082P00AtanRatio) = N3.frac (104767667028) 1099511627776 := root129_rdn_cert (104767667028 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G036082P00AtanDown = N3.frac (26191916757) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (104767667028 : Int) * 274877906944 = (26191916757 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G036082P00AtanRatio) = q11EdgeS002G036082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G036082P00AtanUp_exact : rup q11EdgeS002G036082P00AtanRatio = q11EdgeS002G036082P00AtanUp := by
  have hBridge1 : q11EdgeS002G036082P00AtanRatio = N3.frac (341946429650000000000) (3588646059788451436533) := rfl
  have hInt2 : 0 < (3588646059788451436533 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((104767667029 : Int)-1) * 3588646059788451436533 < (341946429650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3402309735962381266075 rfl
  have hInt4 : (341946429650000000000 : Int) * 1099511627776 ≤ (104767667029 : Int) * 3588646059788451436533 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 186336323826070170457 rfl
  have hBridge5 : (rup q11EdgeS002G036082P00AtanRatio) = N3.frac (104767667029) 1099511627776 := root129_rup_cert (104767667029 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G036082P00AtanUp = N3.frac (104767667029) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (104767667029 : Int) * 1099511627776 = (104767667029 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G036082P00AtanRatio) = q11EdgeS002G036082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G036082P00AtanH0 : Rat := ((945256894128219731597673661734485039625172214337785857910119533902299646511838899588728015424250956886135784702046997 : Rat) / (385 * 2 ^ 380))
def q11EdgeS002G036082P00AtanH1 : Rat := ((12480224418894303480032966544300711151066989084301164225425192358341641898923136833017585122761 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS002G036082P00AtanH2 : Rat := ((33000758722745462300427393378723506783516742813986897055678356550263717 : Rat) / (385 * 2 ^ 228))
def q11EdgeS002G036082P00AtanH3 : Rat := ((62358724643583977668898700555655885728743456471 : Rat) / (77 * 2 ^ 152))
def q11EdgeS002G036082P00AtanH4 : Rat := ((824962352454407001037055 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G036082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G036082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G036082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G036082P00AtanP1 : Rat := ((686016503405617397049 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G036082P00AtanP2 : Rat := ((470618642944869465723560472082806113908401 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G036082P00AtanP3 : Rat := ((322852155870536081621186000463145700769234363852971609633708649 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G036082P00AtanP4 : Rat := ((221481907087270534544953460809704867581334635878297069485883637151155081535818376801 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G036082P00AtanP5 : Rat := ((151940243467617162569656808986620140172701975284253868506236963898985096996834310032446358161041907460249 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G036082P00AtanP6 : Rat := ((104233514550252925671144657215083389361039077870667162376890301682927556609578992655575386989220238723331027351079133817405201 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G036082P00AtanH6_exact : hsum (-q11EdgeS002G036082P00AtanDown ^ 2) 6 0 = q11EdgeS002G036082P00AtanH6 := by
  have hBridge1 : q11EdgeS002G036082P00AtanDown = N3.frac (26191916757) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26191916757 : Int) * (26191916757 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (686016503405617397049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G036082P00AtanDown * q11EdgeS002G036082P00AtanDown) = N3.frac (686016503405617397049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P00AtanDown ^ 2) = (q11EdgeS002G036082P00AtanDown * q11EdgeS002G036082P00AtanDown) := pow_two q11EdgeS002G036082P00AtanDown
  have hBridge8 : (q11EdgeS002G036082P00AtanDown ^ 2) = N3.frac (686016503405617397049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P00AtanDown ^ 2)) = N3.frac (-686016503405617397049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (686016503405617397049) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G036082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G036082P00AtanH5_exact : hsum (-q11EdgeS002G036082P00AtanDown ^ 2) 5 1 = q11EdgeS002G036082P00AtanH5 := by
  have hBridge1 : q11EdgeS002G036082P00AtanDown = N3.frac (26191916757) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26191916757 : Int) * (26191916757 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (686016503405617397049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G036082P00AtanDown * q11EdgeS002G036082P00AtanDown) = N3.frac (686016503405617397049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P00AtanDown ^ 2) = (q11EdgeS002G036082P00AtanDown * q11EdgeS002G036082P00AtanDown) := pow_two q11EdgeS002G036082P00AtanDown
  have hBridge8 : (q11EdgeS002G036082P00AtanDown ^ 2) = N3.frac (686016503405617397049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P00AtanDown ^ 2)) = N3.frac (-686016503405617397049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (686016503405617397049) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-686016503405617397049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G036082P00AtanDown ^ 2)) * q11EdgeS002G036082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G036082P00AtanDown ^ 2)) * q11EdgeS002G036082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G036082P00AtanDown ^ 2)) * q11EdgeS002G036082P00AtanH6)) = q11EdgeS002G036082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082P00AtanDown ^ 2) 5 0 q11EdgeS002G036082P00AtanH6 q11EdgeS002G036082P00AtanH5 q11EdgeS002G036082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6776729d8cbf7ee9 : q11EdgeS002G036082P00AtanH4 = N3.frac (824962352454407001037055) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G036082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P00AtanH4_exact : hsum (-q11EdgeS002G036082P00AtanDown ^ 2) 4 2 = q11EdgeS002G036082P00AtanH4 := by
  have hBridge1 : q11EdgeS002G036082P00AtanDown = N3.frac (26191916757) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26191916757 : Int) * (26191916757 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (686016503405617397049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G036082P00AtanDown * q11EdgeS002G036082P00AtanDown) = N3.frac (686016503405617397049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P00AtanDown ^ 2) = (q11EdgeS002G036082P00AtanDown * q11EdgeS002G036082P00AtanDown) := pow_two q11EdgeS002G036082P00AtanDown
  have hBridge8 : (q11EdgeS002G036082P00AtanDown ^ 2) = N3.frac (686016503405617397049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P00AtanDown ^ 2)) = N3.frac (-686016503405617397049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (686016503405617397049) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P00AtanH4 = N3.frac (824962352454407001037055) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6776729d8cbf7ee9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-686016503405617397049 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-686016503405617397049 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G036082P00AtanDown ^ 2)) * q11EdgeS002G036082P00AtanH5) = N3.frac (-686016503405617397049) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-686016503405617397049 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (824962352454407001037055 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G036082P00AtanDown ^ 2)) * q11EdgeS002G036082P00AtanH5)) = N3.frac (824962352454407001037055) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (824962352454407001037055 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (824962352454407001037055 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G036082P00AtanDown ^ 2)) * q11EdgeS002G036082P00AtanH5)) = q11EdgeS002G036082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082P00AtanDown ^ 2) 4 1 q11EdgeS002G036082P00AtanH5 q11EdgeS002G036082P00AtanH4 q11EdgeS002G036082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_765564eca55c771e : q11EdgeS002G036082P00AtanH3 = N3.frac (62358724643583977668898700555655885728743456471) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G036082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P00AtanH3_exact : hsum (-q11EdgeS002G036082P00AtanDown ^ 2) 3 3 = q11EdgeS002G036082P00AtanH3 := by
  have hBridge1 : q11EdgeS002G036082P00AtanDown = N3.frac (26191916757) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26191916757 : Int) * (26191916757 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (686016503405617397049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G036082P00AtanDown * q11EdgeS002G036082P00AtanDown) = N3.frac (686016503405617397049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P00AtanDown ^ 2) = (q11EdgeS002G036082P00AtanDown * q11EdgeS002G036082P00AtanDown) := pow_two q11EdgeS002G036082P00AtanDown
  have hBridge8 : (q11EdgeS002G036082P00AtanDown ^ 2) = N3.frac (686016503405617397049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P00AtanDown ^ 2)) = N3.frac (-686016503405617397049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (686016503405617397049) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P00AtanH3 = N3.frac (62358724643583977668898700555655885728743456471) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_765564eca55c771e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082P00AtanH4 = N3.frac (824962352454407001037055) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6776729d8cbf7ee9
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-686016503405617397049 : Int) * (824962352454407001037055 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-62881976496893871095126014303128610299627855 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082P00AtanDown ^ 2)) * q11EdgeS002G036082P00AtanH4) = N3.frac (-62881976496893871095126014303128610299627855) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-62881976496893871095126014303128610299627855 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62358724643583977668898700555655885728743456471 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G036082P00AtanDown ^ 2)) * q11EdgeS002G036082P00AtanH4)) = N3.frac (62358724643583977668898700555655885728743456471) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62358724643583977668898700555655885728743456471 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62358724643583977668898700555655885728743456471 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G036082P00AtanDown ^ 2)) * q11EdgeS002G036082P00AtanH4)) = q11EdgeS002G036082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082P00AtanDown ^ 2) 3 2 q11EdgeS002G036082P00AtanH4 q11EdgeS002G036082P00AtanH3 q11EdgeS002G036082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f72eb1d73addc12e : q11EdgeS002G036082P00AtanH2 = N3.frac (33000758722745462300427393378723506783516742813986897055678356550263717) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G036082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P00AtanH2_exact : hsum (-q11EdgeS002G036082P00AtanDown ^ 2) 2 4 = q11EdgeS002G036082P00AtanH2 := by
  have hBridge1 : q11EdgeS002G036082P00AtanDown = N3.frac (26191916757) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26191916757 : Int) * (26191916757 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (686016503405617397049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G036082P00AtanDown * q11EdgeS002G036082P00AtanDown) = N3.frac (686016503405617397049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P00AtanDown ^ 2) = (q11EdgeS002G036082P00AtanDown * q11EdgeS002G036082P00AtanDown) := pow_two q11EdgeS002G036082P00AtanDown
  have hBridge8 : (q11EdgeS002G036082P00AtanDown ^ 2) = N3.frac (686016503405617397049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P00AtanDown ^ 2)) = N3.frac (-686016503405617397049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (686016503405617397049) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P00AtanH2 = N3.frac (33000758722745462300427393378723506783516742813986897055678356550263717) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f72eb1d73addc12e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082P00AtanH3 = N3.frac (62358724643583977668898700555655885728743456471) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_765564eca55c771e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-686016503405617397049 : Int) * (62358724643583977668898700555655885728743456471 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-42779114236825185320473841696935641280843822916617648208258255354079 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082P00AtanDown ^ 2)) * q11EdgeS002G036082P00AtanH3) = N3.frac (-42779114236825185320473841696935641280843822916617648208258255354079) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-42779114236825185320473841696935641280843822916617648208258255354079 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33000758722745462300427393378723506783516742813986897055678356550263717 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G036082P00AtanDown ^ 2)) * q11EdgeS002G036082P00AtanH3)) = N3.frac (33000758722745462300427393378723506783516742813986897055678356550263717) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33000758722745462300427393378723506783516742813986897055678356550263717 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33000758722745462300427393378723506783516742813986897055678356550263717 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G036082P00AtanDown ^ 2)) * q11EdgeS002G036082P00AtanH3)) = q11EdgeS002G036082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082P00AtanDown ^ 2) 2 3 q11EdgeS002G036082P00AtanH3 q11EdgeS002G036082P00AtanH2 q11EdgeS002G036082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_268779225b18ce1c : q11EdgeS002G036082P00AtanH1 = N3.frac (12480224418894303480032966544300711151066989084301164225425192358341641898923136833017585122761) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G036082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P00AtanH1_exact : hsum (-q11EdgeS002G036082P00AtanDown ^ 2) 1 5 = q11EdgeS002G036082P00AtanH1 := by
  have hBridge1 : q11EdgeS002G036082P00AtanDown = N3.frac (26191916757) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26191916757 : Int) * (26191916757 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (686016503405617397049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G036082P00AtanDown * q11EdgeS002G036082P00AtanDown) = N3.frac (686016503405617397049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P00AtanDown ^ 2) = (q11EdgeS002G036082P00AtanDown * q11EdgeS002G036082P00AtanDown) := pow_two q11EdgeS002G036082P00AtanDown
  have hBridge8 : (q11EdgeS002G036082P00AtanDown ^ 2) = N3.frac (686016503405617397049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P00AtanDown ^ 2)) = N3.frac (-686016503405617397049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (686016503405617397049) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P00AtanH1 = N3.frac (12480224418894303480032966544300711151066989084301164225425192358341641898923136833017585122761) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_268779225b18ce1c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082P00AtanH2 = N3.frac (33000758722745462300427393378723506783516742813986897055678356550263717) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f72eb1d73addc12e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-686016503405617397049 : Int) * (33000758722745462300427393378723506783516742813986897055678356550263717 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-22639065108710270460219632100352773670018740227001026164477603227115635873005759024047571133 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082P00AtanDown ^ 2)) * q11EdgeS002G036082P00AtanH2) = N3.frac (-22639065108710270460219632100352773670018740227001026164477603227115635873005759024047571133) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-22639065108710270460219632100352773670018740227001026164477603227115635873005759024047571133 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12480224418894303480032966544300711151066989084301164225425192358341641898923136833017585122761 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G036082P00AtanDown ^ 2)) * q11EdgeS002G036082P00AtanH2)) = N3.frac (12480224418894303480032966544300711151066989084301164225425192358341641898923136833017585122761) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12480224418894303480032966544300711151066989084301164225425192358341641898923136833017585122761 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12480224418894303480032966544300711151066989084301164225425192358341641898923136833017585122761 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G036082P00AtanDown ^ 2)) * q11EdgeS002G036082P00AtanH2)) = q11EdgeS002G036082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082P00AtanDown ^ 2) 1 4 q11EdgeS002G036082P00AtanH2 q11EdgeS002G036082P00AtanH1 q11EdgeS002G036082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f7f45c529e162fd3 : q11EdgeS002G036082P00AtanH0 = N3.frac (945256894128219731597673661734485039625172214337785857910119533902299646511838899588728015424250956886135784702046997) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G036082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P00AtanH0_exact : hsum (-q11EdgeS002G036082P00AtanDown ^ 2) 0 6 = q11EdgeS002G036082P00AtanH0 := by
  have hBridge1 : q11EdgeS002G036082P00AtanDown = N3.frac (26191916757) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26191916757 : Int) * (26191916757 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (686016503405617397049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G036082P00AtanDown * q11EdgeS002G036082P00AtanDown) = N3.frac (686016503405617397049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P00AtanDown ^ 2) = (q11EdgeS002G036082P00AtanDown * q11EdgeS002G036082P00AtanDown) := pow_two q11EdgeS002G036082P00AtanDown
  have hBridge8 : (q11EdgeS002G036082P00AtanDown ^ 2) = N3.frac (686016503405617397049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P00AtanDown ^ 2)) = N3.frac (-686016503405617397049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (686016503405617397049) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P00AtanH0 = N3.frac (945256894128219731597673661734485039625172214337785857910119533902299646511838899588728015424250956886135784702046997) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f7f45c529e162fd3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082P00AtanH1 = N3.frac (12480224418894303480032966544300711151066989084301164225425192358341641898923136833017585122761) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_268779225b18ce1c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-686016503405617397049 : Int) * (12480224418894303480032966544300711151066989084301164225425192358341641898923136833017585122761 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-2853879972522424447790740675220667559559011857788952537386276137363033614812730748427766333917325720773701314710763 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082P00AtanDown ^ 2)) * q11EdgeS002G036082P00AtanH1) = N3.frac (-2853879972522424447790740675220667559559011857788952537386276137363033614812730748427766333917325720773701314710763) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-2853879972522424447790740675220667559559011857788952537386276137363033614812730748427766333917325720773701314710763 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (945256894128219731597673661734485039625172214337785857910119533902299646511838899588728015424250956886135784702046997 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G036082P00AtanDown ^ 2)) * q11EdgeS002G036082P00AtanH1)) = N3.frac (945256894128219731597673661734485039625172214337785857910119533902299646511838899588728015424250956886135784702046997) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (945256894128219731597673661734485039625172214337785857910119533902299646511838899588728015424250956886135784702046997 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (945256894128219731597673661734485039625172214337785857910119533902299646511838899588728015424250956886135784702046997 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G036082P00AtanDown ^ 2)) * q11EdgeS002G036082P00AtanH1)) = q11EdgeS002G036082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082P00AtanDown ^ 2) 0 5 q11EdgeS002G036082P00AtanH1 q11EdgeS002G036082P00AtanH0 q11EdgeS002G036082P00AtanH1_exact hBridge33
theorem q11EdgeS002G036082P00AtanP0_exact : (q11EdgeS002G036082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G036082P00AtanP0 := by
  have hBridge1 : q11EdgeS002G036082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G036082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_448388e2d1f0d437 : q11EdgeS002G036082P00AtanP1 = N3.frac (686016503405617397049) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G036082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P00AtanP1_exact : (q11EdgeS002G036082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G036082P00AtanP1 := by
  have hBridge1 : q11EdgeS002G036082P00AtanP1 = N3.frac (686016503405617397049) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_448388e2d1f0d437
  have hBridge2 : q11EdgeS002G036082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G036082P00AtanDown = N3.frac (26191916757) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26191916757 : Int) * (26191916757 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (686016503405617397049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G036082P00AtanDown * q11EdgeS002G036082P00AtanDown) = N3.frac (686016503405617397049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P00AtanDown ^ 2) = (q11EdgeS002G036082P00AtanDown * q11EdgeS002G036082P00AtanDown) := pow_two q11EdgeS002G036082P00AtanDown
  have hBridge10 : (q11EdgeS002G036082P00AtanDown ^ 2) = N3.frac (686016503405617397049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (686016503405617397049 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (686016503405617397049 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P00AtanP0 * (q11EdgeS002G036082P00AtanDown ^ 2)) = N3.frac (686016503405617397049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (686016503405617397049 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (686016503405617397049 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082P00AtanP0 * (q11EdgeS002G036082P00AtanDown ^ 2)) = q11EdgeS002G036082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P00AtanDown ^ 2) 0 q11EdgeS002G036082P00AtanP0 q11EdgeS002G036082P00AtanP1 q11EdgeS002G036082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_142bb9512f984f71 : q11EdgeS002G036082P00AtanP2 = N3.frac (470618642944869465723560472082806113908401) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G036082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P00AtanP2_exact : (q11EdgeS002G036082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G036082P00AtanP2 := by
  have hBridge1 : q11EdgeS002G036082P00AtanP2 = N3.frac (470618642944869465723560472082806113908401) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_142bb9512f984f71
  have hBridge2 : q11EdgeS002G036082P00AtanP1 = N3.frac (686016503405617397049) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_448388e2d1f0d437
  have hBridge3 : q11EdgeS002G036082P00AtanDown = N3.frac (26191916757) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26191916757 : Int) * (26191916757 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (686016503405617397049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G036082P00AtanDown * q11EdgeS002G036082P00AtanDown) = N3.frac (686016503405617397049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P00AtanDown ^ 2) = (q11EdgeS002G036082P00AtanDown * q11EdgeS002G036082P00AtanDown) := pow_two q11EdgeS002G036082P00AtanDown
  have hBridge10 : (q11EdgeS002G036082P00AtanDown ^ 2) = N3.frac (686016503405617397049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (686016503405617397049 : Int) * (686016503405617397049 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (470618642944869465723560472082806113908401 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P00AtanP1 * (q11EdgeS002G036082P00AtanDown ^ 2)) = N3.frac (470618642944869465723560472082806113908401) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (470618642944869465723560472082806113908401 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (470618642944869465723560472082806113908401 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082P00AtanP1 * (q11EdgeS002G036082P00AtanDown ^ 2)) = q11EdgeS002G036082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P00AtanDown ^ 2) 1 q11EdgeS002G036082P00AtanP1 q11EdgeS002G036082P00AtanP2 q11EdgeS002G036082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_73c7bc46637cf138 : q11EdgeS002G036082P00AtanP3 = N3.frac (322852155870536081621186000463145700769234363852971609633708649) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G036082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P00AtanP3_exact : (q11EdgeS002G036082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G036082P00AtanP3 := by
  have hBridge1 : q11EdgeS002G036082P00AtanP3 = N3.frac (322852155870536081621186000463145700769234363852971609633708649) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_73c7bc46637cf138
  have hBridge2 : q11EdgeS002G036082P00AtanP2 = N3.frac (470618642944869465723560472082806113908401) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_142bb9512f984f71
  have hBridge3 : q11EdgeS002G036082P00AtanDown = N3.frac (26191916757) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26191916757 : Int) * (26191916757 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (686016503405617397049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G036082P00AtanDown * q11EdgeS002G036082P00AtanDown) = N3.frac (686016503405617397049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P00AtanDown ^ 2) = (q11EdgeS002G036082P00AtanDown * q11EdgeS002G036082P00AtanDown) := pow_two q11EdgeS002G036082P00AtanDown
  have hBridge10 : (q11EdgeS002G036082P00AtanDown ^ 2) = N3.frac (686016503405617397049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (470618642944869465723560472082806113908401 : Int) * (686016503405617397049 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (322852155870536081621186000463145700769234363852971609633708649 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P00AtanP2 * (q11EdgeS002G036082P00AtanDown ^ 2)) = N3.frac (322852155870536081621186000463145700769234363852971609633708649) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (322852155870536081621186000463145700769234363852971609633708649 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (322852155870536081621186000463145700769234363852971609633708649 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082P00AtanP2 * (q11EdgeS002G036082P00AtanDown ^ 2)) = q11EdgeS002G036082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P00AtanDown ^ 2) 2 q11EdgeS002G036082P00AtanP2 q11EdgeS002G036082P00AtanP3 q11EdgeS002G036082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2e236ccb305e951d : q11EdgeS002G036082P00AtanP4 = N3.frac (221481907087270534544953460809704867581334635878297069485883637151155081535818376801) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G036082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P00AtanP4_exact : (q11EdgeS002G036082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G036082P00AtanP4 := by
  have hBridge1 : q11EdgeS002G036082P00AtanP4 = N3.frac (221481907087270534544953460809704867581334635878297069485883637151155081535818376801) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_2e236ccb305e951d
  have hBridge2 : q11EdgeS002G036082P00AtanP3 = N3.frac (322852155870536081621186000463145700769234363852971609633708649) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_73c7bc46637cf138
  have hBridge3 : q11EdgeS002G036082P00AtanDown = N3.frac (26191916757) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26191916757 : Int) * (26191916757 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (686016503405617397049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G036082P00AtanDown * q11EdgeS002G036082P00AtanDown) = N3.frac (686016503405617397049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P00AtanDown ^ 2) = (q11EdgeS002G036082P00AtanDown * q11EdgeS002G036082P00AtanDown) := pow_two q11EdgeS002G036082P00AtanDown
  have hBridge10 : (q11EdgeS002G036082P00AtanDown ^ 2) = N3.frac (686016503405617397049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (322852155870536081621186000463145700769234363852971609633708649 : Int) * (686016503405617397049 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (221481907087270534544953460809704867581334635878297069485883637151155081535818376801 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P00AtanP3 * (q11EdgeS002G036082P00AtanDown ^ 2)) = N3.frac (221481907087270534544953460809704867581334635878297069485883637151155081535818376801) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (221481907087270534544953460809704867581334635878297069485883637151155081535818376801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (221481907087270534544953460809704867581334635878297069485883637151155081535818376801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082P00AtanP3 * (q11EdgeS002G036082P00AtanDown ^ 2)) = q11EdgeS002G036082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P00AtanDown ^ 2) 3 q11EdgeS002G036082P00AtanP3 q11EdgeS002G036082P00AtanP4 q11EdgeS002G036082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ffc0a7a109e2472e : q11EdgeS002G036082P00AtanP5 = N3.frac (151940243467617162569656808986620140172701975284253868506236963898985096996834310032446358161041907460249) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G036082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P00AtanP5_exact : (q11EdgeS002G036082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G036082P00AtanP5 := by
  have hBridge1 : q11EdgeS002G036082P00AtanP5 = N3.frac (151940243467617162569656808986620140172701975284253868506236963898985096996834310032446358161041907460249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ffc0a7a109e2472e
  have hBridge2 : q11EdgeS002G036082P00AtanP4 = N3.frac (221481907087270534544953460809704867581334635878297069485883637151155081535818376801) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_2e236ccb305e951d
  have hBridge3 : q11EdgeS002G036082P00AtanDown = N3.frac (26191916757) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26191916757 : Int) * (26191916757 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (686016503405617397049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G036082P00AtanDown * q11EdgeS002G036082P00AtanDown) = N3.frac (686016503405617397049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P00AtanDown ^ 2) = (q11EdgeS002G036082P00AtanDown * q11EdgeS002G036082P00AtanDown) := pow_two q11EdgeS002G036082P00AtanDown
  have hBridge10 : (q11EdgeS002G036082P00AtanDown ^ 2) = N3.frac (686016503405617397049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (221481907087270534544953460809704867581334635878297069485883637151155081535818376801 : Int) * (686016503405617397049 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (151940243467617162569656808986620140172701975284253868506236963898985096996834310032446358161041907460249 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P00AtanP4 * (q11EdgeS002G036082P00AtanDown ^ 2)) = N3.frac (151940243467617162569656808986620140172701975284253868506236963898985096996834310032446358161041907460249) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (151940243467617162569656808986620140172701975284253868506236963898985096996834310032446358161041907460249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (151940243467617162569656808986620140172701975284253868506236963898985096996834310032446358161041907460249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082P00AtanP4 * (q11EdgeS002G036082P00AtanDown ^ 2)) = q11EdgeS002G036082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P00AtanDown ^ 2) 4 q11EdgeS002G036082P00AtanP4 q11EdgeS002G036082P00AtanP5 q11EdgeS002G036082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a40a5a28909633da : q11EdgeS002G036082P00AtanP6 = N3.frac (104233514550252925671144657215083389361039077870667162376890301682927556609578992655575386989220238723331027351079133817405201) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G036082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P00AtanP6_exact : (q11EdgeS002G036082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G036082P00AtanP6 := by
  have hBridge1 : q11EdgeS002G036082P00AtanP6 = N3.frac (104233514550252925671144657215083389361039077870667162376890301682927556609578992655575386989220238723331027351079133817405201) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_a40a5a28909633da
  have hBridge2 : q11EdgeS002G036082P00AtanP5 = N3.frac (151940243467617162569656808986620140172701975284253868506236963898985096996834310032446358161041907460249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ffc0a7a109e2472e
  have hBridge3 : q11EdgeS002G036082P00AtanDown = N3.frac (26191916757) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26191916757 : Int) * (26191916757 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (686016503405617397049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G036082P00AtanDown * q11EdgeS002G036082P00AtanDown) = N3.frac (686016503405617397049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P00AtanDown ^ 2) = (q11EdgeS002G036082P00AtanDown * q11EdgeS002G036082P00AtanDown) := pow_two q11EdgeS002G036082P00AtanDown
  have hBridge10 : (q11EdgeS002G036082P00AtanDown ^ 2) = N3.frac (686016503405617397049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (151940243467617162569656808986620140172701975284253868506236963898985096996834310032446358161041907460249 : Int) * (686016503405617397049 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (104233514550252925671144657215083389361039077870667162376890301682927556609578992655575386989220238723331027351079133817405201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P00AtanP5 * (q11EdgeS002G036082P00AtanDown ^ 2)) = N3.frac (104233514550252925671144657215083389361039077870667162376890301682927556609578992655575386989220238723331027351079133817405201) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (104233514550252925671144657215083389361039077870667162376890301682927556609578992655575386989220238723331027351079133817405201 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (104233514550252925671144657215083389361039077870667162376890301682927556609578992655575386989220238723331027351079133817405201 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082P00AtanP5 * (q11EdgeS002G036082P00AtanDown ^ 2)) = q11EdgeS002G036082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P00AtanDown ^ 2) 5 q11EdgeS002G036082P00AtanP5 q11EdgeS002G036082P00AtanP6 q11EdgeS002G036082P00AtanP5_exact hBridge19
def q11EdgeS002G036082P00AtanSeries : QI := ⟨((24318688961367860079156225066428006908735911916538063380934830229133050097442055208136832362217714435339010671039071271230660890376398403389295644590427 : Rat) / (5005 * 2 ^ 494)), ((24318688961602783217485613990759071544376983256938019252899083617651769301086091473694816198573387026282772398718210210902623833755108365292968248131237 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS002G036082P00AtanShifted : QI := ⟨((24318688961367860079156225066428006908735911916538063380934830229133050097442055208136832362217714435339010671039071271230660890376398403389295644590427 : Rat) / (5005 * 2 ^ 494)), ((24318688961602783217485613990759071544376983256938019252899083617651769301086091473694816198573387026282772398718210210902623833755108365292968248131237 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS002G036082P00AtanPositive : QI := ⟨((7205743423525550834551717593271757475526239666121634062436155183545707080908001391001471060733682665153605784254499338157388264151228087996850014026382132683689369007 : Rat) / (95462799072265625 * 2 ^ 494)), ((7205743423530031637843216460282764870012341722013597259604843267452901732687545055302603237187091271967857500579758738665704592571428921180031511025548329852861997649 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS002G036082P00AtanValue : QI := ⟨((405664129295 : Rat) / 274877906944), ((811328258591 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_699658c92662cef6 : q11EdgeS002G036082P00AtanSeries.lo = N3.frac (24318688961367860079156225066428006908735911916538063380934830229133050097442055208136832362217714435339010671039071271230660890376398403389295644590427) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G036082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_944dc0fbc7fad761 : q11EdgeS002G036082P00AtanSeries.hi = N3.frac (24318688961602783217485613990759071544376983256938019252899083617651769301086091473694816198573387026282772398718210210902623833755108365292968248131237) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G036082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P00AtanSeries_exact : atser q11EdgeS002G036082P00AtanRatio = q11EdgeS002G036082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G036082P00AtanRatio q11EdgeS002G036082P00AtanDown q11EdgeS002G036082P00AtanUp q11EdgeS002G036082P00AtanH0 q11EdgeS002G036082P00AtanP6 q11EdgeS002G036082P00AtanSeries
    q11EdgeS002G036082P00AtanDown_exact q11EdgeS002G036082P00AtanUp_exact q11EdgeS002G036082P00AtanH0_exact q11EdgeS002G036082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P00AtanDown = N3.frac (26191916757) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G036082P00AtanUp = N3.frac (104767667029) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G036082P00AtanH0 = N3.frac (945256894128219731597673661734485039625172214337785857910119533902299646511838899588728015424250956886135784702046997) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f7f45c529e162fd3
  have hBridge7 : q11EdgeS002G036082P00AtanP6 = N3.frac (104233514550252925671144657215083389361039077870667162376890301682927556609578992655575386989220238723331027351079133817405201) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_a40a5a28909633da
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (26191916757 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26191916757 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G036082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (26191916757 : Int) * (945256894128219731597673661734485039625172214337785857910119533902299646511838899588728015424250956886135784702046997 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (24758089884986693294611151163001008394124357119724649070073680819888671712308609873022445715505793101839264400314888992925828729 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G036082P00AtanDown * q11EdgeS002G036082P00AtanH0) = N3.frac (24758089884986693294611151163001008394124357119724649070073680819888671712308609873022445715505793101839264400314888992925828729) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (26191916757 : Int) * (104233514550252925671144657215083389361039077870667162376890301682927556609578992655575386989220238723331027351079133817405201 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (2730075536389772922474329218682763578957754946612555129028913042199855570779498124450744907959717348981154222134754887065140662330853157 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G036082P00AtanDown * q11EdgeS002G036082P00AtanP6) = N3.frac (2730075536389772922474329218682763578957754946612555129028913042199855570779498124450744907959717348981154222134754887065140662330853157) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2730075536389772922474329218682763578957754946612555129028913042199855570779498124450744907959717348981154222134754887065140662330853157 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (2730075536389772922474329218682763578957754946612555129028913042199855570779498124450744907959717348981154222134754887065140662330853157 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G036082P00AtanDown * q11EdgeS002G036082P00AtanP6) / (13 : Rat)) = N3.frac (2730075536389772922474329218682763578957754946612555129028913042199855570779498124450744907959717348981154222134754887065140662330853157) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((24758089884986693294611151163001008394124357119724649070073680819888671712308609873022445715505793101839264400314888992925828729 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (2730075536389772922474329218682763578957754946612555129028913042199855570779498124450744907959717348981154222134754887065140662330853157 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (24318688961367860079156225066428006908735911916538063380934830229133050097442055208136832362217714435339010671039071271230660890376398403389295644590427 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G036082P00AtanDown * q11EdgeS002G036082P00AtanH0) - ((q11EdgeS002G036082P00AtanDown * q11EdgeS002G036082P00AtanP6) / (13 : Rat))) = N3.frac (24318688961367860079156225066428006908735911916538063380934830229133050097442055208136832362217714435339010671039071271230660890376398403389295644590427) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((24758089884986693294611151163001008394124357119724649070073680819888671712308609873022445715505793101839264400314888992925828729 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (2730075536389772922474329218682763578957754946612555129028913042199855570779498124450744907959717348981154222134754887065140662330853157 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (24318688961369962237319245191578312142234297644493860852243721896582402360484549096926332575773541508918139653397786759981704651639438561699290401521317 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G036082P00AtanDown * q11EdgeS002G036082P00AtanH0) + ((q11EdgeS002G036082P00AtanDown * q11EdgeS002G036082P00AtanP6) / (13 : Rat))) = N3.frac (24318688961369962237319245191578312142234297644493860852243721896582402360484549096926332575773541508918139653397786759981704651639438561699290401521317) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((104767667029 : Int) * 274877906944 - (26191916757 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G036082P00AtanUp - q11EdgeS002G036082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((24318688961369962237319245191578312142234297644493860852243721896582402360484549096926332575773541508918139653397786759981704651639438561699290401521317 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (24318688961602783217485613990759071544376983256938019252899083617651769301086091473694816198573387026282772398718210210902623833755108365292968248131237 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G036082P00AtanDown * q11EdgeS002G036082P00AtanH0) + ((q11EdgeS002G036082P00AtanDown * q11EdgeS002G036082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G036082P00AtanUp - q11EdgeS002G036082P00AtanDown)) = N3.frac (24318688961602783217485613990759071544376983256938019252899083617651769301086091473694816198573387026282772398718210210902623833755108365292968248131237) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G036082P00AtanSeries.lo = N3.frac (24318688961367860079156225066428006908735911916538063380934830229133050097442055208136832362217714435339010671039071271230660890376398403389295644590427) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_699658c92662cef6
  have hBridge52 : q11EdgeS002G036082P00AtanSeries.hi = N3.frac (24318688961602783217485613990759071544376983256938019252899083617651769301086091473694816198573387026282772398718210210902623833755108365292968248131237) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_944dc0fbc7fad761
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (24318688961367860079156225066428006908735911916538063380934830229133050097442055208136832362217714435339010671039071271230660890376398403389295644590427 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (24318688961367860079156225066428006908735911916538063380934830229133050097442055208136832362217714435339010671039071271230660890376398403389295644590427 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G036082P00AtanDown * q11EdgeS002G036082P00AtanH0) - ((q11EdgeS002G036082P00AtanDown * q11EdgeS002G036082P00AtanP6) / (13 : Rat))) = q11EdgeS002G036082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (24318688961602783217485613990759071544376983256938019252899083617651769301086091473694816198573387026282772398718210210902623833755108365292968248131237 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (24318688961602783217485613990759071544376983256938019252899083617651769301086091473694816198573387026282772398718210210902623833755108365292968248131237 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G036082P00AtanDown * q11EdgeS002G036082P00AtanH0) + ((q11EdgeS002G036082P00AtanDown * q11EdgeS002G036082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G036082P00AtanUp - q11EdgeS002G036082P00AtanDown)) = q11EdgeS002G036082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_fee7468bc8065b0e : q11EdgeS002G036082P00AtanShifted.lo = N3.frac (24318688961367860079156225066428006908735911916538063380934830229133050097442055208136832362217714435339010671039071271230660890376398403389295644590427) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G036082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9c82744d4f74d585 : q11EdgeS002G036082P00AtanShifted.hi = N3.frac (24318688961602783217485613990759071544376983256938019252899083617651769301086091473694816198573387026282772398718210210902623833755108365292968248131237) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G036082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P00AtanShifted_exact : atanS q11EdgeS002G036082P00AtanReduced = q11EdgeS002G036082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G036082P00AtanReduced q11EdgeS002G036082P00AtanRatio q11EdgeS002G036082P00AtanIndex q11EdgeS002G036082P00AtanSeries q11EdgeS002G036082P00AtanShifted
    q11EdgeS002G036082P00AtanIndex_exact q11EdgeS002G036082P00AtanRatio_exact q11EdgeS002G036082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P00AtanSeries.lo = N3.frac (24318688961367860079156225066428006908735911916538063380934830229133050097442055208136832362217714435339010671039071271230660890376398403389295644590427) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_699658c92662cef6
  have hBridge5 : q11EdgeS002G036082P00AtanSeries.hi = N3.frac (24318688961602783217485613990759071544376983256938019252899083617651769301086091473694816198573387026282772398718210210902623833755108365292968248131237) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_944dc0fbc7fad761
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (24318688961367860079156225066428006908735911916538063380934830229133050097442055208136832362217714435339010671039071271230660890376398403389295644590427 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (24318688961367860079156225066428006908735911916538063380934830229133050097442055208136832362217714435339010671039071271230660890376398403389295644590427 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G036082P00AtanSeries.lo) = N3.frac (24318688961367860079156225066428006908735911916538063380934830229133050097442055208136832362217714435339010671039071271230660890376398403389295644590427) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (24318688961602783217485613990759071544376983256938019252899083617651769301086091473694816198573387026282772398718210210902623833755108365292968248131237 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (24318688961602783217485613990759071544376983256938019252899083617651769301086091473694816198573387026282772398718210210902623833755108365292968248131237 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G036082P00AtanSeries.hi) = N3.frac (24318688961602783217485613990759071544376983256938019252899083617651769301086091473694816198573387026282772398718210210902623833755108365292968248131237) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G036082P00AtanShifted.lo = N3.frac (24318688961367860079156225066428006908735911916538063380934830229133050097442055208136832362217714435339010671039071271230660890376398403389295644590427) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fee7468bc8065b0e
  have hBridge17 : q11EdgeS002G036082P00AtanShifted.hi = N3.frac (24318688961602783217485613990759071544376983256938019252899083617651769301086091473694816198573387026282772398718210210902623833755108365292968248131237) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9c82744d4f74d585
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (24318688961367860079156225066428006908735911916538063380934830229133050097442055208136832362217714435339010671039071271230660890376398403389295644590427 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (24318688961367860079156225066428006908735911916538063380934830229133050097442055208136832362217714435339010671039071271230660890376398403389295644590427 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G036082P00AtanSeries.lo) = q11EdgeS002G036082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (24318688961602783217485613990759071544376983256938019252899083617651769301086091473694816198573387026282772398718210210902623833755108365292968248131237 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (24318688961602783217485613990759071544376983256938019252899083617651769301086091473694816198573387026282772398718210210902623833755108365292968248131237 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G036082P00AtanSeries.hi) = q11EdgeS002G036082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G036082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_18baa0d70a492932 : q11EdgeS002G036082P00AtanPositive.lo = N3.frac (7205743423525550834551717593271757475526239666121634062436155183545707080908001391001471060733682665153605784254499338157388264151228087996850014026382132683689369007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G036082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2f871c2b1ec7a6d1 : q11EdgeS002G036082P00AtanPositive.hi = N3.frac (7205743423530031637843216460282764870012341722013597259604843267452901732687545055302603237187091271967857500579758738665704592571428921180031511025548329852861997649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G036082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P00AtanPositive_exact : atanP q11EdgeS002G036082P00AtanMagnitude = q11EdgeS002G036082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G036082P00AtanMagnitude q11EdgeS002G036082P00AtanReduced q11EdgeS002G036082P00AtanShifted q11EdgeS002G036082P00AtanPositive
    q11EdgeS002G036082P00AtanReduced_exact q11EdgeS002G036082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P00AtanMagnitude = N3.frac (3588646059788451436533) (341946429650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (341946429650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 341946429649999999999 rfl
  have hInt7 : (1 : Int) * 341946429650000000000 < (3588646059788451436533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3246699630138451436532 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G036082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G036082P00AtanShifted.lo = N3.frac (24318688961367860079156225066428006908735911916538063380934830229133050097442055208136832362217714435339010671039071271230660890376398403389295644590427) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fee7468bc8065b0e
  have hBridge24 : q11EdgeS002G036082P00AtanShifted.hi = N3.frac (24318688961602783217485613990759071544376983256938019252899083617651769301086091473694816198573387026282772398718210210902623833755108365292968248131237) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9c82744d4f74d585
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (24318688961602783217485613990759071544376983256938019252899083617651769301086091473694816198573387026282772398718210210902623833755108365292968248131237 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7205743423525550834551717593271757475526239666121634062436155183545707080908001391001471060733682665153605784254499338157388264151228087996850014026382132683689369007 : Int) * 100000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G036082P00AtanShifted.hi) = N3.frac (7205743423525550834551717593271757475526239666121634062436155183545707080908001391001471060733682665153605784254499338157388264151228087996850014026382132683689369007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (24318688961367860079156225066428006908735911916538063380934830229133050097442055208136832362217714435339010671039071271230660890376398403389295644590427 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7205743423530031637843216460282764870012341722013597259604843267452901732687545055302603237187091271967857500579758738665704592571428921180031511025548329852861997649 : Int) * 200000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G036082P00AtanShifted.lo) = N3.frac (7205743423530031637843216460282764870012341722013597259604843267452901732687545055302603237187091271967857500579758738665704592571428921180031511025548329852861997649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G036082P00AtanPositive.lo = N3.frac (7205743423525550834551717593271757475526239666121634062436155183545707080908001391001471060733682665153605784254499338157388264151228087996850014026382132683689369007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_18baa0d70a492932
  have hBridge46 : q11EdgeS002G036082P00AtanPositive.hi = N3.frac (7205743423530031637843216460282764870012341722013597259604843267452901732687545055302603237187091271967857500579758738665704592571428921180031511025548329852861997649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2f871c2b1ec7a6d1
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7205743423525550834551717593271757475526239666121634062436155183545707080908001391001471060733682665153605784254499338157388264151228087996850014026382132683689369007 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7205743423525550834551717593271757475526239666121634062436155183545707080908001391001471060733682665153605784254499338157388264151228087996850014026382132683689369007 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G036082P00AtanShifted.hi) = q11EdgeS002G036082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7205743423530031637843216460282764870012341722013597259604843267452901732687545055302603237187091271967857500579758738665704592571428921180031511025548329852861997649 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7205743423530031637843216460282764870012341722013597259604843267452901732687545055302603237187091271967857500579758738665704592571428921180031511025548329852861997649 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G036082P00AtanShifted.lo) = q11EdgeS002G036082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G036082P00AtanValue_exact : atanI q11EdgeS002G036082P00AtanArgument = q11EdgeS002G036082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G036082P00AtanArgument q11EdgeS002G036082P00AtanMagnitude q11EdgeS002G036082P00AtanPositive q11EdgeS002G036082P00AtanValue
    q11EdgeS002G036082P00AtanMagnitude_exact q11EdgeS002G036082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P00AtanArgument = N3.frac (3588646059788451436533) (341946429650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (341946429650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 341946429649999999999 rfl
  have hInt7 : (0 : Int) * 341946429650000000000 ≤ (3588646059788451436533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3588646059788451436533 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G036082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G036082P00AtanPositive.lo = N3.frac (7205743423525550834551717593271757475526239666121634062436155183545707080908001391001471060733682665153605784254499338157388264151228087996850014026382132683689369007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_18baa0d70a492932
  have hBridge10 : q11EdgeS002G036082P00AtanPositive.hi = N3.frac (7205743423530031637843216460282764870012341722013597259604843267452901732687545055302603237187091271967857500579758738665704592571428921180031511025548329852861997649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2f871c2b1ec7a6d1
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1622656517180 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7205743423525550834551717593271757475526239666121634062436155183545707080908001391001471060733682665153605784254499338157388264151228087996850014026382132683689369007 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2989426180886680950266722412905660436754425533287269414217558108299744064763508819260480335592438049263556898464368874120066797282373705888611603245709442032894738432 rfl
  have hInt13 : (7205743423525550834551717593271757475526239666121634062436155183545707080908001391001471060733682665153605784254499338157388264151228087996850014026382132683689369007 : Int) * 1099511627776 < ((1622656517180 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1893183661091925649128557004317713738330491249224662026423092073864313920484280845958935928730304861878609910992706172002344802178513127848257875154290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS002G036082P00AtanPositive.lo) = N3.frac (1622656517180) 1099511627776 := root129_rdn_cert (1622656517180 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1622656517182 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7205743423530031637843216460282764870012341722013597259604843267452901732687545055302603237187091271967857500579758738665704592571428921180031511025548329852861997649 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3033511659688052241003931016668924744702095266004807568790969621943235513721259926058019973255965430309146607352101914412483811892810224149426889078469607343075098623 rfl
  have hInt17 : (7205743423530031637843216460282764870012341722013597259604843267452901732687545055302603237187091271967857500579758738665704592571428921180031511025548329852861997649 : Int) * 1099511627776 ≤ (1622656517182 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1849098182290554358391348400554449430382821516507123871849680560220822471526529739161396291066777480833020202104973131709927787568076609587442589321530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS002G036082P00AtanPositive.hi) = N3.frac (1622656517182) 1099511627776 := root129_rup_cert (1622656517182 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G036082P00AtanValue.lo = N3.frac (405664129295) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G036082P00AtanValue.hi = N3.frac (811328258591) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1622656517180 : Int) * 274877906944 = (405664129295 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G036082P00AtanPositive.lo) = q11EdgeS002G036082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1622656517182 : Int) * 549755813888 = (811328258591 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G036082P00AtanPositive.hi) = q11EdgeS002G036082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G036082P00 : EV := ⟨⟨((-225240380937 : Rat) / 1099511627776), ((-112620190467 : Rat) / 549755813888)⟩, ⟨((209862053881 : Rat) / 274877906944), ((839448215525 : Rat) / 1099511627776)⟩, ⟨((405664129295 : Rat) / 274877906944), ((811328258591 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G036082P00AtU_exact : edge q11EdgeS002G036082P00U q11EdgeS002G036082Y = q11EdgeS002G036082P00 := by
  refine q11Edge082_exact q11EdgeS002G036082P00U q11EdgeS002G036082Y q11EdgeS002G036082P00LogArgument q11EdgeS002G036082P00AtanArgument q11EdgeS002G036082P00LogValue q11EdgeS002G036082P00AtanValue q11EdgeS002G036082P00
    q11EdgeS002G036082P00LogArgument_exact q11EdgeS002G036082P00AtanArgument_exact q11EdgeS002G036082P00LogValue_exact q11EdgeS002G036082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P00U = N3.frac (10765938179365354309599) (5040134484344442005000) := rfl
  have hBridge5 : q11EdgeS002G036082Y = N3.frac (205167857790000000) (1008026896868888401) := rfl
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
  have hInt17 : 0 < (5040134484344442005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5040134484344442004999 rfl
  have hInt18 : (0 : Int) * 5040134484344442005000 ≤ (10765938179365354309599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10765938179365354309599 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G036082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008026896868888401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008026896868888400 rfl
  have hInt22 : (0 : Int) * 1008026896868888401 ≤ (205167857790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 205167857790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G036082P00LogValue.lo = N3.frac (209862053881) (137438953472) := rfl
  have hBridge25 : q11EdgeS002G036082P00LogValue.hi = N3.frac (839448215525) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (209862053881 : Int) * (274877906944 : Int) = (209862053881 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P00LogValue.lo) = N3.frac (209862053881) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (839448215525 : Int) * (1099511627776 : Int) = (839448215525 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P00LogValue.hi) = N3.frac (839448215525) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G036082P00AtanValue.lo = N3.frac (405664129295) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G036082P00AtanValue.hi = N3.frac (811328258591) (549755813888) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((209862053881 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-65015853063 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P00LogValue.lo) - (1 : Rat)) = N3.frac (-65015853063) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1385421617772876954293994782720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10765938179365354309599 : Int) * (-65015853063 : Int) * (1385421617772876954293994782720000 : Int) = (-699956654754959614385822394451737 : Int) * 5040134484344442005000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS002G036082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P00LogValue.lo) - (1 : Rat))) = N3.frac (-699956654754959614385822394451737) (1385421617772876954293994782720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2164721277770120241084366848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (205167857790000000 : Int) * (405664129295 : Int) * (2164721277770120241084366848 : Int) = (650228440544536976234765625 : Int) * 1008026896868888401 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G036082Y * q11EdgeS002G036082P00AtanValue.lo) = N3.frac (650228440544536976234765625) (2164721277770120241084366848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1385421617772876954293994782720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2164721277770120241084366848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1385421617772876954293994782720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-699956654754959614385822394451737 : Int) * 2164721277770120241084366848 + (650228440544536976234765625 : Int) * 1385421617772876954293994782720000) * (1385421617772876954293994782720000 : Int) = (-283810452806455949595572394451737 : Int) * 1385421617772876954293994782720000 * 2164721277770120241084366848 := rfl
  have hBridge57 : ((q11EdgeS002G036082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082P00AtanValue.lo)) = N3.frac (-283810452806455949595572394451737) (1385421617772876954293994782720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((839448215525 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-260063412251 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P00LogValue.hi) - (1 : Rat)) = N3.frac (-260063412251) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5541686471091507817175979130880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10765938179365354309599 : Int) * (-260063412251 : Int) * (5541686471091507817175979130880000 : Int) = (-2799826619009072519363924223497349 : Int) * 5040134484344442005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G036082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P00LogValue.hi) - (1 : Rat))) = N3.frac (-2799826619009072519363924223497349) (5541686471091507817175979130880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4329442555540240482168733696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (205167857790000000 : Int) * (811328258591 : Int) * (4329442555540240482168733696 : Int) = (1300456881090676826358515625 : Int) * 1008026896868888401 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G036082Y * q11EdgeS002G036082P00AtanValue.hi) = N3.frac (1300456881090676826358515625) (4329442555540240482168733696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5541686471091507817175979130880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4329442555540240482168733696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5541686471091507817175979130880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2799826619009072519363924223497349 : Int) * 4329442555540240482168733696 + (1300456881090676826358515625 : Int) * 5541686471091507817175979130880000) * (5541686471091507817175979130880000 : Int) = (-1135241811213006181625024223497349 : Int) * 5541686471091507817175979130880000 * 4329442555540240482168733696 := rfl
  have hBridge77 : ((q11EdgeS002G036082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082P00AtanValue.hi)) = N3.frac (-1135241811213006181625024223497349) (5541686471091507817175979130880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1385421617772876954293994782720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-225240380937 : Int) * 1385421617772876954293994782720000 ≤ (-283810452806455949595572394451737 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 447606110140110445264045067993088 rfl
  have hInt80 : (-283810452806455949595572394451737 : Int) * 1099511627776 < ((-225240380937 : Int)+1) * 1385421617772876954293994782720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 937815507632766509029949714726911 rfl
  have hBridge81 : (rdn ((q11EdgeS002G036082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082P00AtanValue.lo))) = N3.frac (-225240380937) 1099511627776 := root129_rdn_cert (-225240380937 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5541686471091507817175979130880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-225240380934 : Int)-1) * 5541686471091507817175979130880000 < (-1135241811213006181625024223497349 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4800170163367190538020795162034175 rfl
  have hInt84 : (-1135241811213006181625024223497349 : Int) * 1099511627776 ≤ (-225240380934 : Int) * 5541686471091507817175979130880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 741516307724317279155183968845824 rfl
  have hBridge85 : (rup ((q11EdgeS002G036082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082P00AtanValue.hi))) = N3.frac (-225240380934) 1099511627776 := root129_rup_cert (-225240380934 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G036082P00.g.lo = N3.frac (-225240380937) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-225240380937 : Int) * 1099511627776 = (-225240380937 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G036082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082P00AtanValue.lo))) = q11EdgeS002G036082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G036082P00.g.hi = N3.frac (-112620190467) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-225240380934 : Int) * 549755813888 = (-112620190467 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G036082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082P00AtanValue.hi))) = q11EdgeS002G036082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G036082P00.l.lo = N3.frac (209862053881) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (209862053881 : Int) * 274877906944 = (209862053881 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P00LogValue.lo) = q11EdgeS002G036082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G036082P00.l.hi = N3.frac (839448215525) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (839448215525 : Int) * 1099511627776 = (839448215525 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P00LogValue.hi) = q11EdgeS002G036082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G036082P00.a.lo = N3.frac (405664129295) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (405664129295 : Int) * 274877906944 = (405664129295 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G036082P00AtanValue.lo = q11EdgeS002G036082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G036082P00.a.hi = N3.frac (811328258591) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (811328258591 : Int) * 549755813888 = (811328258591 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G036082P00AtanValue.hi = q11EdgeS002G036082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G036082P00_exact : edge (q11EdgeS002G036082X - pinnedEdge 0) q11EdgeS002G036082Y = q11EdgeS002G036082P00 := by
  rw [q11EdgeS002G036082P00U_exact]
  exact q11EdgeS002G036082P00AtU_exact

end Li2Lean.P0.Q11Data
end
