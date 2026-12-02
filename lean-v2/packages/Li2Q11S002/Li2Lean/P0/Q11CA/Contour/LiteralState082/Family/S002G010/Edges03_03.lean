/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G010.Coordinates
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
def q11EdgeS002G010082P03U : Rat := ((3555305937308899599 : Rat) / 2009667263533411250)
def q11EdgeS002G010082P03LogArgument : Rat := ((12741592501255036997868657488262360801 : Rat) / 4038762510117869422966345061626562500)
def q11EdgeS002G010082P03AtanArgument : Rat := ((1185101979102966533 : Rat) / 106140469500000000)
theorem q11EdgeS002G010082P03U_exact : q11EdgeS002G010082X - pinnedEdge 3 = q11EdgeS002G010082P03U := by
  have hBridge1 : q11EdgeS002G010082X = N3.frac (19245391908069126521) (8038669054133645000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2009667263533411250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19245391908069126521 : Int) * 32 - (20 : Int) * 8038669054133645000) * (2009667263533411250 : Int) = (3555305937308899599 : Int) * 8038669054133645000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G010082X - pinnedEdge 3) = N3.frac (3555305937308899599) (2009667263533411250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G010082P03U = N3.frac (3555305937308899599) (2009667263533411250) := rfl
  have hInt9 : (2009667263533411250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2009667263533411250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3555305937308899599 : Int) * 2009667263533411250 = (3555305937308899599 : Int) * 2009667263533411250 := rfl
  have hBridge12 : (q11EdgeS002G010082X - pinnedEdge 3) = q11EdgeS002G010082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G010082P03LogArgument_exact : q11EdgeS002G010082P03U ^ 2 + q11EdgeS002G010082Y ^ 2 = q11EdgeS002G010082P03LogArgument := by
  have hBridge1 : q11EdgeS002G010082P03U = N3.frac (3555305937308899599) (2009667263533411250) := rfl
  have hInt2 : (2009667263533411250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2009667263533411250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4038762510117869422966345061626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3555305937308899599 : Int) * (3555305937308899599 : Int) * (4038762510117869422966345061626562500 : Int) = (12640200307863913125618657488262360801 : Int) * 2009667263533411250 * 2009667263533411250 := rfl
  have hBridge6 : (q11EdgeS002G010082P03U * q11EdgeS002G010082P03U) = N3.frac (12640200307863913125618657488262360801) (4038762510117869422966345061626562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P03U ^ 2) = (q11EdgeS002G010082P03U * q11EdgeS002G010082P03U) := pow_two q11EdgeS002G010082P03U
  have hBridge8 : (q11EdgeS002G010082P03U ^ 2) = N3.frac (12640200307863913125618657488262360801) (4038762510117869422966345061626562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082Y = N3.frac (254737126800000) (1607733810826729) := rfl
  have hInt10 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2584808006475436430698460839441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (254737126800000 : Int) * (254737126800000 : Int) * (2584808006475436430698460839441 : Int) = (64891003770319278240000000000 : Int) * 1607733810826729 * 1607733810826729 := rfl
  have hBridge14 : (q11EdgeS002G010082Y * q11EdgeS002G010082Y) = N3.frac (64891003770319278240000000000) (2584808006475436430698460839441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G010082Y ^ 2) = (q11EdgeS002G010082Y * q11EdgeS002G010082Y) := pow_two q11EdgeS002G010082Y
  have hBridge16 : (q11EdgeS002G010082Y ^ 2) = N3.frac (64891003770319278240000000000) (2584808006475436430698460839441) := hBridge15.trans hBridge14
  have hInt17 : (4038762510117869422966345061626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2584808006475436430698460839441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4038762510117869422966345061626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((12640200307863913125618657488262360801 : Int) * 2584808006475436430698460839441 + (64891003770319278240000000000 : Int) * 4038762510117869422966345061626562500) * (4038762510117869422966345061626562500 : Int) = (12741592501255036997868657488262360801 : Int) * 4038762510117869422966345061626562500 * 2584808006475436430698460839441 := rfl
  have hBridge21 : ((q11EdgeS002G010082P03U ^ 2) + (q11EdgeS002G010082Y ^ 2)) = N3.frac (12741592501255036997868657488262360801) (4038762510117869422966345061626562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G010082P03LogArgument = N3.frac (12741592501255036997868657488262360801) (4038762510117869422966345061626562500) := rfl
  have hInt23 : (4038762510117869422966345061626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4038762510117869422966345061626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12741592501255036997868657488262360801 : Int) * 4038762510117869422966345061626562500 = (12741592501255036997868657488262360801 : Int) * 4038762510117869422966345061626562500 := rfl
  have hBridge26 : ((q11EdgeS002G010082P03U ^ 2) + (q11EdgeS002G010082Y ^ 2)) = q11EdgeS002G010082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G010082P03AtanArgument_exact : q11EdgeS002G010082P03U / q11EdgeS002G010082Y = q11EdgeS002G010082P03AtanArgument := by
  have hBridge1 : q11EdgeS002G010082P03U = N3.frac (3555305937308899599) (2009667263533411250) := rfl
  have hBridge2 : q11EdgeS002G010082Y = N3.frac (254737126800000) (1607733810826729) := rfl
  have hInt3 : (2009667263533411250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (106140469500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (254737126800000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3555305937308899599 : Int) * 1607733810826729 * (106140469500000000 : Int) = (1185101979102966533 : Int) * 2009667263533411250 * (254737126800000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G010082P03U / q11EdgeS002G010082Y) = N3.frac (1185101979102966533) (106140469500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G010082P03AtanArgument = N3.frac (1185101979102966533) (106140469500000000) := rfl
  have hInt10 : (106140469500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (106140469500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1185101979102966533 : Int) * 106140469500000000 = (1185101979102966533 : Int) * 106140469500000000 := rfl
  have hBridge13 : (q11EdgeS002G010082P03U / q11EdgeS002G010082Y) = q11EdgeS002G010082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G010082P03LogK : Int := 2
def q11EdgeS002G010082P03LogDown : Rat := ((433595967713 : Rat) / 549755813888)
def q11EdgeS002G010082P03LogUp : Rat := ((867191935427 : Rat) / 1099511627776)
def q11EdgeS002G010082P03LogY : Rat := ((-116159846175 : Rat) / 983351781601)
theorem q11EdgeS002G010082P03LogK_exact : logRed q11EdgeS002G010082P03LogArgument = q11EdgeS002G010082P03LogK := by
  have hBridge1 : q11EdgeS002G010082P03LogArgument = N3.frac (12741592501255036997868657488262360801) (4038762510117869422966345061626562500) := rfl
  have hInt2 : (4038762510117869422966345061626562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1635667494556735039534993679860220799 : Int) * 12741592501255036997868657488262360801 + (5160246147422635650429740453166433192 : Int) * 4038762510117869422966345061626562500 = 1 := rfl
  have hBridge4 : q11EdgeS002G010082P03LogArgument.num = (12741592501255036997868657488262360801 : Int) ∧ q11EdgeS002G010082P03LogArgument.den = (4038762510117869422966345061626562500 : Nat) := N3.canonical hInt2 (-1635667494556735039534993679860220799) (5160246147422635650429740453166433192) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 123 ≤ 12741592501255036997868657488262360801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (12741592501255036997868657488262360801 : Nat) < 2 ^ (123 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 12741592501255036997868657488262360801 = 123 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 121 ≤ 4038762510117869422966345061626562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (4038762510117869422966345061626562500 : Nat) < 2 ^ (121 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 4038762510117869422966345061626562500 = 121 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (4038762510117869422966345061626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (16155050040471477691865380246506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12741592501255036997868657488262360801 : Int) * 1 * (16155050040471477691865380246506250000 : Int) = (12741592501255036997868657488262360801 : Int) * 4038762510117869422966345061626562500 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G010082P03LogArgument / pow2z (2 : Int)) = N3.frac (12741592501255036997868657488262360801) (16155050040471477691865380246506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (16155050040471477691865380246506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16155050040471477691865380246506249999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (12741592501255036997868657488262360801 : Int) * 3 ≤ (4 : Int) * 16155050040471477691865380246506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26395422658120799773855548521237917597 rfl
  have hBridge42 : (q11EdgeS002G010082P03LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (16155050040471477691865380246506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16155050040471477691865380246506249999 rfl
  have hInt45 : (2 : Int) * 16155050040471477691865380246506250000 ≤ (12741592501255036997868657488262360801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5914677422822155609875211971774582403 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G010082P03LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (123 : Int) - 121 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G010082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G010082P03LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 12741592501255036997868657488262360801 : Int) - (Nat.log2 4038762510117869422966345061626562500 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G010082P03LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G010082P03LogDown_exact : rdn (q11EdgeS002G010082P03LogArgument / pow2z q11EdgeS002G010082P03LogK) = q11EdgeS002G010082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G010082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G010082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G010082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P03LogArgument = N3.frac (12741592501255036997868657488262360801) (4038762510117869422966345061626562500) := rfl
  have hInt10 : (4038762510117869422966345061626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (16155050040471477691865380246506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12741592501255036997868657488262360801 : Int) * 1 * (16155050040471477691865380246506250000 : Int) = (12741592501255036997868657488262360801 : Int) * 4038762510117869422966345061626562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P03LogArgument / pow2z q11EdgeS002G010082P03LogK) = N3.frac (12741592501255036997868657488262360801) (16155050040471477691865380246506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (16155050040471477691865380246506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (867191935426 : Int) * 16155050040471477691865380246506250000 ≤ (12741592501255036997868657488262360801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13060683286749485357976025954712708576 rfl
  have hInt18 : (12741592501255036997868657488262360801 : Int) * 1099511627776 < ((867191935426 : Int)+1) * 16155050040471477691865380246506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3094366753721992333889354291793541423 rfl
  have hBridge19 : (rdn (q11EdgeS002G010082P03LogArgument / pow2z q11EdgeS002G010082P03LogK)) = N3.frac (867191935426) 1099511627776 := root129_rdn_cert (867191935426 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G010082P03LogDown = N3.frac (433595967713) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (867191935426 : Int) * 549755813888 = (433595967713 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G010082P03LogArgument / pow2z q11EdgeS002G010082P03LogK)) = q11EdgeS002G010082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G010082P03LogUp_exact : rup (q11EdgeS002G010082P03LogArgument / pow2z q11EdgeS002G010082P03LogK) = q11EdgeS002G010082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G010082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G010082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G010082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P03LogArgument = N3.frac (12741592501255036997868657488262360801) (4038762510117869422966345061626562500) := rfl
  have hInt10 : (4038762510117869422966345061626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (16155050040471477691865380246506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12741592501255036997868657488262360801 : Int) * 1 * (16155050040471477691865380246506250000 : Int) = (12741592501255036997868657488262360801 : Int) * 4038762510117869422966345061626562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P03LogArgument / pow2z q11EdgeS002G010082P03LogK) = N3.frac (12741592501255036997868657488262360801) (16155050040471477691865380246506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (16155050040471477691865380246506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((867191935427 : Int)-1) * 16155050040471477691865380246506250000 < (12741592501255036997868657488262360801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13060683286749485357976025954712708575 rfl
  have hInt18 : (12741592501255036997868657488262360801 : Int) * 1099511627776 ≤ (867191935427 : Int) * 16155050040471477691865380246506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3094366753721992333889354291793541424 rfl
  have hBridge19 : (rup (q11EdgeS002G010082P03LogArgument / pow2z q11EdgeS002G010082P03LogK)) = N3.frac (867191935427) 1099511627776 := root129_rup_cert (867191935427 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G010082P03LogUp = N3.frac (867191935427) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (867191935427 : Int) * 1099511627776 = (867191935427 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G010082P03LogArgument / pow2z q11EdgeS002G010082P03LogK)) = q11EdgeS002G010082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G010082P03LogY_exact : logCoordinate q11EdgeS002G010082P03LogDown = q11EdgeS002G010082P03LogY := by
  have hBridge1 : q11EdgeS002G010082P03LogDown = N3.frac (433595967713) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((433595967713 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-116159846175 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G010082P03LogDown - (1 : Rat)) = N3.frac (-116159846175) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((433595967713 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (983351781601 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G010082P03LogDown + (1 : Rat)) = N3.frac (983351781601) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (983351781601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (983351781601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-116159846175 : Int) * 549755813888 * (983351781601 : Int) = (-116159846175 : Int) * 549755813888 * (983351781601 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G010082P03LogDown - (1 : Rat)) / (q11EdgeS002G010082P03LogDown + (1 : Rat))) = N3.frac (-116159846175) (983351781601) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G010082P03LogDown = ((q11EdgeS002G010082P03LogDown - (1 : Rat)) / (q11EdgeS002G010082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G010082P03LogDown = N3.frac (-116159846175) (983351781601) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G010082P03LogY = N3.frac (-116159846175) (983351781601) := rfl
  have hInt23 : (983351781601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (983351781601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-116159846175 : Int) * 983351781601 = (-116159846175 : Int) * 983351781601 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G010082P03LogDown = q11EdgeS002G010082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G010082P03LogH0 : Rat := ((9343597510098121791841174257670121015872642789315222421851238557933017909962830176291899320155640730326290861727260821636 : Rat) / 9299974864153915532860512460865529180617520422029497077382445359115484859877269252684396030842465898644101485218203176011)
def q11EdgeS002G010082P03LogH1 : Rat := ((9698871435679979782829963388412140864332007937177163859191425009191000748303889005092195943144811 : Rat) / 28852617049535146139914522000370773168608334386046889162096665744975911410306446051570076547782433)
def q11EdgeS002G010082P03LogH2 : Rat := ((10046166770997725009860888807337006761925224187117094865234827795883288736 : Rat) / 49729734803181236745512349893297380952979540048745133602897122602999928055)
def q11EdgeS002G010082P03LogH3 : Rat := ((1485496099506696473084204399441945622180195608273 : Rat) / 10285568977048808318379342020919449474845407350411)
def q11EdgeS002G010082P03LogH4 : Rat := ((10758225978927065782530836 : Rat) / 95731091911408219410196899)
def q11EdgeS002G010082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G010082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G010082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G010082P03LogP1 : Rat := ((13493109863399662130625 : Rat) / 966980726377860802123201)
def q11EdgeS002G010082P03LogP2 : Rat := ((182064013785773248842367293527405714562890625 : Rat) / 935051725186255301670849274629040861349582486401)
def q11EdgeS002G010082P03LogP3 : Rat := ((2456609740182949084696260969508722935271079965688739832746337890625 : Rat) / 904176996421477031736588179878134199145082546340820610961765865509089601)
def q11EdgeS002G010082P03LogP4 : Rat := ((33147305115786231602017586355385692942485404031529680806302495826249510280908355712890625 : Rat) / 874321728773792307270137030314265853594191951092329974608989871059876103342619577320305349932801)
def q11EdgeS002G010082P03LogP5 : Rat := ((447260229602933281215837872795410972222852671356408841222967115903656624880418484150447564132313632965087890625 : Rat) / 845452260377628684805501132805957198237956402002681552489313214465044078170660841153126911894769627149463771383473016001)
def q11EdgeS002G010082P03LogP6 : Rat := ((6034931415561736606811309646145143225174574087756145714715793839956051731165632572986017640675246784499051147615613996982574462890625 : Rat) / 817536040857763689054812815824123012327755044731594787254805323622151381926661805756245832216961095690985167755373628773401446195711951846339201)
theorem q11EdgeS002G010082P03LogH6_exact : hsum (q11EdgeS002G010082P03LogY ^ 2) 6 0 = q11EdgeS002G010082P03LogH6 := by
  have hBridge1 : q11EdgeS002G010082P03LogY = N3.frac (-116159846175) (983351781601) := rfl
  have hInt2 : (983351781601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983351781601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (966980726377860802123201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-116159846175 : Int) * (-116159846175 : Int) * (966980726377860802123201 : Int) = (13493109863399662130625 : Int) * 983351781601 * 983351781601 := rfl
  have hBridge6 : (q11EdgeS002G010082P03LogY * q11EdgeS002G010082P03LogY) = N3.frac (13493109863399662130625) (966980726377860802123201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P03LogY ^ 2) = (q11EdgeS002G010082P03LogY * q11EdgeS002G010082P03LogY) := pow_two q11EdgeS002G010082P03LogY
  have hBridge8 : (q11EdgeS002G010082P03LogY ^ 2) = N3.frac (13493109863399662130625) (966980726377860802123201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G010082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G010082P03LogH5_exact : hsum (q11EdgeS002G010082P03LogY ^ 2) 5 1 = q11EdgeS002G010082P03LogH5 := by
  have hBridge1 : q11EdgeS002G010082P03LogY = N3.frac (-116159846175) (983351781601) := rfl
  have hInt2 : (983351781601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983351781601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (966980726377860802123201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-116159846175 : Int) * (-116159846175 : Int) * (966980726377860802123201 : Int) = (13493109863399662130625 : Int) * 983351781601 * 983351781601 := rfl
  have hBridge6 : (q11EdgeS002G010082P03LogY * q11EdgeS002G010082P03LogY) = N3.frac (13493109863399662130625) (966980726377860802123201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P03LogY ^ 2) = (q11EdgeS002G010082P03LogY * q11EdgeS002G010082P03LogY) := pow_two q11EdgeS002G010082P03LogY
  have hBridge8 : (q11EdgeS002G010082P03LogY ^ 2) = N3.frac (13493109863399662130625) (966980726377860802123201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (966980726377860802123201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13493109863399662130625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 966980726377860802123201 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G010082P03LogY ^ 2) * q11EdgeS002G010082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G010082P03LogY ^ 2) * q11EdgeS002G010082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G010082P03LogY ^ 2) * q11EdgeS002G010082P03LogH6)) = q11EdgeS002G010082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082P03LogY ^ 2) 5 0 q11EdgeS002G010082P03LogH6 q11EdgeS002G010082P03LogH5 q11EdgeS002G010082P03LogH6_exact hBridge32
theorem q11EdgeS002G010082P03LogH4_exact : hsum (q11EdgeS002G010082P03LogY ^ 2) 4 2 = q11EdgeS002G010082P03LogH4 := by
  have hBridge1 : q11EdgeS002G010082P03LogY = N3.frac (-116159846175) (983351781601) := rfl
  have hInt2 : (983351781601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983351781601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (966980726377860802123201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-116159846175 : Int) * (-116159846175 : Int) * (966980726377860802123201 : Int) = (13493109863399662130625 : Int) * 983351781601 * 983351781601 := rfl
  have hBridge6 : (q11EdgeS002G010082P03LogY * q11EdgeS002G010082P03LogY) = N3.frac (13493109863399662130625) (966980726377860802123201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P03LogY ^ 2) = (q11EdgeS002G010082P03LogY * q11EdgeS002G010082P03LogY) := pow_two q11EdgeS002G010082P03LogY
  have hBridge8 : (q11EdgeS002G010082P03LogY ^ 2) = N3.frac (13493109863399662130625) (966980726377860802123201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P03LogH4 = N3.frac (10758225978927065782530836) (95731091911408219410196899) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (966980726377860802123201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10636787990156468823355211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13493109863399662130625 : Int) * (1 : Int) * (10636787990156468823355211 : Int) = (13493109863399662130625 : Int) * 966980726377860802123201 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G010082P03LogY ^ 2) * q11EdgeS002G010082P03LogH5) = N3.frac (13493109863399662130625) (10636787990156468823355211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10636787990156468823355211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (95731091911408219410196899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10636787990156468823355211 + (13493109863399662130625 : Int) * 9) * (95731091911408219410196899 : Int) = (10758225978927065782530836 : Int) * 9 * 10636787990156468823355211 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G010082P03LogY ^ 2) * q11EdgeS002G010082P03LogH5)) = N3.frac (10758225978927065782530836) (95731091911408219410196899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (95731091911408219410196899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (95731091911408219410196899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10758225978927065782530836 : Int) * 95731091911408219410196899 = (10758225978927065782530836 : Int) * 95731091911408219410196899 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G010082P03LogY ^ 2) * q11EdgeS002G010082P03LogH5)) = q11EdgeS002G010082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082P03LogY ^ 2) 4 1 q11EdgeS002G010082P03LogH5 q11EdgeS002G010082P03LogH4 q11EdgeS002G010082P03LogH5_exact hBridge32
theorem q11EdgeS002G010082P03LogH3_exact : hsum (q11EdgeS002G010082P03LogY ^ 2) 3 3 = q11EdgeS002G010082P03LogH3 := by
  have hBridge1 : q11EdgeS002G010082P03LogY = N3.frac (-116159846175) (983351781601) := rfl
  have hInt2 : (983351781601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983351781601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (966980726377860802123201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-116159846175 : Int) * (-116159846175 : Int) * (966980726377860802123201 : Int) = (13493109863399662130625 : Int) * 983351781601 * 983351781601 := rfl
  have hBridge6 : (q11EdgeS002G010082P03LogY * q11EdgeS002G010082P03LogY) = N3.frac (13493109863399662130625) (966980726377860802123201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P03LogY ^ 2) = (q11EdgeS002G010082P03LogY * q11EdgeS002G010082P03LogY) := pow_two q11EdgeS002G010082P03LogY
  have hBridge8 : (q11EdgeS002G010082P03LogY ^ 2) = N3.frac (13493109863399662130625) (966980726377860802123201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P03LogH3 = N3.frac (1485496099506696473084204399441945622180195608273) (10285568977048808318379342020919449474845407350411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082P03LogH4 = N3.frac (10758225978927065782530836) (95731091911408219410196899) := rfl
  have hInt19 : (966980726377860802123201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (95731091911408219410196899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10285568977048808318379342020919449474845407350411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13493109863399662130625 : Int) * (10758225978927065782530836 : Int) * (10285568977048808318379342020919449474845407350411 : Int) = (16129102785438141887155539310595697202280272500 : Int) * 966980726377860802123201 * 95731091911408219410196899 := rfl
  have hBridge23 : ((q11EdgeS002G010082P03LogY ^ 2) * q11EdgeS002G010082P03LogH4) = N3.frac (16129102785438141887155539310595697202280272500) (10285568977048808318379342020919449474845407350411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10285568977048808318379342020919449474845407350411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10285568977048808318379342020919449474845407350411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10285568977048808318379342020919449474845407350411 + (16129102785438141887155539310595697202280272500 : Int) * 7) * (10285568977048808318379342020919449474845407350411 : Int) = (1485496099506696473084204399441945622180195608273 : Int) * 7 * 10285568977048808318379342020919449474845407350411 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G010082P03LogY ^ 2) * q11EdgeS002G010082P03LogH4)) = N3.frac (1485496099506696473084204399441945622180195608273) (10285568977048808318379342020919449474845407350411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10285568977048808318379342020919449474845407350411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10285568977048808318379342020919449474845407350411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1485496099506696473084204399441945622180195608273 : Int) * 10285568977048808318379342020919449474845407350411 = (1485496099506696473084204399441945622180195608273 : Int) * 10285568977048808318379342020919449474845407350411 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G010082P03LogY ^ 2) * q11EdgeS002G010082P03LogH4)) = q11EdgeS002G010082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082P03LogY ^ 2) 3 2 q11EdgeS002G010082P03LogH4 q11EdgeS002G010082P03LogH3 q11EdgeS002G010082P03LogH4_exact hBridge32
theorem q11EdgeS002G010082P03LogH2_exact : hsum (q11EdgeS002G010082P03LogY ^ 2) 2 4 = q11EdgeS002G010082P03LogH2 := by
  have hBridge1 : q11EdgeS002G010082P03LogY = N3.frac (-116159846175) (983351781601) := rfl
  have hInt2 : (983351781601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983351781601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (966980726377860802123201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-116159846175 : Int) * (-116159846175 : Int) * (966980726377860802123201 : Int) = (13493109863399662130625 : Int) * 983351781601 * 983351781601 := rfl
  have hBridge6 : (q11EdgeS002G010082P03LogY * q11EdgeS002G010082P03LogY) = N3.frac (13493109863399662130625) (966980726377860802123201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P03LogY ^ 2) = (q11EdgeS002G010082P03LogY * q11EdgeS002G010082P03LogY) := pow_two q11EdgeS002G010082P03LogY
  have hBridge8 : (q11EdgeS002G010082P03LogY ^ 2) = N3.frac (13493109863399662130625) (966980726377860802123201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P03LogH2 = N3.frac (10046166770997725009860888807337006761925224187117094865234827795883288736) (49729734803181236745512349893297380952979540048745133602897122602999928055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082P03LogH3 = N3.frac (1485496099506696473084204399441945622180195608273) (10285568977048808318379342020919449474845407350411) := rfl
  have hInt19 : (966980726377860802123201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10285568977048808318379342020919449474845407350411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9945946960636247349102469978659476190595908009749026720579424520599985611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13493109863399662130625 : Int) * (1485496099506696473084204399441945622180195608273 : Int) * (9945946960636247349102469978659476190595908009749026720579424520599985611 : Int) = (20043962072295532151683765735506114265863235473613628931080655056660625 : Int) * 966980726377860802123201 * 10285568977048808318379342020919449474845407350411 := rfl
  have hBridge23 : ((q11EdgeS002G010082P03LogY ^ 2) * q11EdgeS002G010082P03LogH3) = N3.frac (20043962072295532151683765735506114265863235473613628931080655056660625) (9945946960636247349102469978659476190595908009749026720579424520599985611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9945946960636247349102469978659476190595908009749026720579424520599985611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (49729734803181236745512349893297380952979540048745133602897122602999928055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9945946960636247349102469978659476190595908009749026720579424520599985611 + (20043962072295532151683765735506114265863235473613628931080655056660625 : Int) * 5) * (49729734803181236745512349893297380952979540048745133602897122602999928055 : Int) = (10046166770997725009860888807337006761925224187117094865234827795883288736 : Int) * 5 * 9945946960636247349102469978659476190595908009749026720579424520599985611 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G010082P03LogY ^ 2) * q11EdgeS002G010082P03LogH3)) = N3.frac (10046166770997725009860888807337006761925224187117094865234827795883288736) (49729734803181236745512349893297380952979540048745133602897122602999928055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (49729734803181236745512349893297380952979540048745133602897122602999928055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49729734803181236745512349893297380952979540048745133602897122602999928055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10046166770997725009860888807337006761925224187117094865234827795883288736 : Int) * 49729734803181236745512349893297380952979540048745133602897122602999928055 = (10046166770997725009860888807337006761925224187117094865234827795883288736 : Int) * 49729734803181236745512349893297380952979540048745133602897122602999928055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G010082P03LogY ^ 2) * q11EdgeS002G010082P03LogH3)) = q11EdgeS002G010082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082P03LogY ^ 2) 2 3 q11EdgeS002G010082P03LogH3 q11EdgeS002G010082P03LogH2 q11EdgeS002G010082P03LogH3_exact hBridge32
theorem q11EdgeS002G010082P03LogH1_exact : hsum (q11EdgeS002G010082P03LogY ^ 2) 1 5 = q11EdgeS002G010082P03LogH1 := by
  have hBridge1 : q11EdgeS002G010082P03LogY = N3.frac (-116159846175) (983351781601) := rfl
  have hInt2 : (983351781601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983351781601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (966980726377860802123201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-116159846175 : Int) * (-116159846175 : Int) * (966980726377860802123201 : Int) = (13493109863399662130625 : Int) * 983351781601 * 983351781601 := rfl
  have hBridge6 : (q11EdgeS002G010082P03LogY * q11EdgeS002G010082P03LogY) = N3.frac (13493109863399662130625) (966980726377860802123201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P03LogY ^ 2) = (q11EdgeS002G010082P03LogY * q11EdgeS002G010082P03LogY) := pow_two q11EdgeS002G010082P03LogY
  have hBridge8 : (q11EdgeS002G010082P03LogY ^ 2) = N3.frac (13493109863399662130625) (966980726377860802123201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P03LogH1 = N3.frac (9698871435679979782829963388412140864332007937177163859191425009191000748303889005092195943144811) (28852617049535146139914522000370773168608334386046889162096665744975911410306446051570076547782433) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082P03LogH2 = N3.frac (10046166770997725009860888807337006761925224187117094865234827795883288736) (49729734803181236745512349893297380952979540048745133602897122602999928055) := rfl
  have hInt19 : (966980726377860802123201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49729734803181236745512349893297380952979540048745133602897122602999928055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9617539016511715379971507333456924389536111462015629720698888581658637136768815350523358849260811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13493109863399662130625 : Int) * (10046166770997725009860888807337006761925224187117094865234827795883288736 : Int) * (9617539016511715379971507333456924389536111462015629720698888581658637136768815350523358849260811 : Int) = (27110806389421467619485351651738824931965491720511379497512142510787870511691218189612364628000 : Int) * 966980726377860802123201 * 49729734803181236745512349893297380952979540048745133602897122602999928055 := rfl
  have hBridge23 : ((q11EdgeS002G010082P03LogY ^ 2) * q11EdgeS002G010082P03LogH2) = N3.frac (27110806389421467619485351651738824931965491720511379497512142510787870511691218189612364628000) (9617539016511715379971507333456924389536111462015629720698888581658637136768815350523358849260811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9617539016511715379971507333456924389536111462015629720698888581658637136768815350523358849260811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (28852617049535146139914522000370773168608334386046889162096665744975911410306446051570076547782433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9617539016511715379971507333456924389536111462015629720698888581658637136768815350523358849260811 + (27110806389421467619485351651738824931965491720511379497512142510787870511691218189612364628000 : Int) * 3) * (28852617049535146139914522000370773168608334386046889162096665744975911410306446051570076547782433 : Int) = (9698871435679979782829963388412140864332007937177163859191425009191000748303889005092195943144811 : Int) * 3 * 9617539016511715379971507333456924389536111462015629720698888581658637136768815350523358849260811 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G010082P03LogY ^ 2) * q11EdgeS002G010082P03LogH2)) = N3.frac (9698871435679979782829963388412140864332007937177163859191425009191000748303889005092195943144811) (28852617049535146139914522000370773168608334386046889162096665744975911410306446051570076547782433) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28852617049535146139914522000370773168608334386046889162096665744975911410306446051570076547782433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28852617049535146139914522000370773168608334386046889162096665744975911410306446051570076547782433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9698871435679979782829963388412140864332007937177163859191425009191000748303889005092195943144811 : Int) * 28852617049535146139914522000370773168608334386046889162096665744975911410306446051570076547782433 = (9698871435679979782829963388412140864332007937177163859191425009191000748303889005092195943144811 : Int) * 28852617049535146139914522000370773168608334386046889162096665744975911410306446051570076547782433 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G010082P03LogY ^ 2) * q11EdgeS002G010082P03LogH2)) = q11EdgeS002G010082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082P03LogY ^ 2) 1 4 q11EdgeS002G010082P03LogH2 q11EdgeS002G010082P03LogH1 q11EdgeS002G010082P03LogH2_exact hBridge32
theorem q11EdgeS002G010082P03LogH0_exact : hsum (q11EdgeS002G010082P03LogY ^ 2) 0 6 = q11EdgeS002G010082P03LogH0 := by
  have hBridge1 : q11EdgeS002G010082P03LogY = N3.frac (-116159846175) (983351781601) := rfl
  have hInt2 : (983351781601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983351781601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (966980726377860802123201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-116159846175 : Int) * (-116159846175 : Int) * (966980726377860802123201 : Int) = (13493109863399662130625 : Int) * 983351781601 * 983351781601 := rfl
  have hBridge6 : (q11EdgeS002G010082P03LogY * q11EdgeS002G010082P03LogY) = N3.frac (13493109863399662130625) (966980726377860802123201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P03LogY ^ 2) = (q11EdgeS002G010082P03LogY * q11EdgeS002G010082P03LogY) := pow_two q11EdgeS002G010082P03LogY
  have hBridge8 : (q11EdgeS002G010082P03LogY ^ 2) = N3.frac (13493109863399662130625) (966980726377860802123201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P03LogH0 = N3.frac (9343597510098121791841174257670121015872642789315222421851238557933017909962830176291899320155640730326290861727260821636) (9299974864153915532860512460865529180617520422029497077382445359115484859877269252684396030842465898644101485218203176011) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082P03LogH1 = N3.frac (9698871435679979782829963388412140864332007937177163859191425009191000748303889005092195943144811) (28852617049535146139914522000370773168608334386046889162096665744975911410306446051570076547782433) := rfl
  have hInt19 : (966980726377860802123201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28852617049535146139914522000370773168608334386046889162096665744975911410306446051570076547782433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9299974864153915532860512460865529180617520422029497077382445359115484859877269252684396030842465898644101485218203176011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13493109863399662130625 : Int) * (9698871435679979782829963388412140864332007937177163859191425009191000748303889005092195943144811 : Int) * (9299974864153915532860512460865529180617520422029497077382445359115484859877269252684396030842465898644101485218203176011 : Int) = (43622645944206258980661796804591835255122367285725344468793198817533050085560923607503289313174831682189376509057645625 : Int) * 966980726377860802123201 * 28852617049535146139914522000370773168608334386046889162096665744975911410306446051570076547782433 := rfl
  have hBridge23 : ((q11EdgeS002G010082P03LogY ^ 2) * q11EdgeS002G010082P03LogH1) = N3.frac (43622645944206258980661796804591835255122367285725344468793198817533050085560923607503289313174831682189376509057645625) (9299974864153915532860512460865529180617520422029497077382445359115484859877269252684396030842465898644101485218203176011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9299974864153915532860512460865529180617520422029497077382445359115484859877269252684396030842465898644101485218203176011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9299974864153915532860512460865529180617520422029497077382445359115484859877269252684396030842465898644101485218203176011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9299974864153915532860512460865529180617520422029497077382445359115484859877269252684396030842465898644101485218203176011 + (43622645944206258980661796804591835255122367285725344468793198817533050085560923607503289313174831682189376509057645625 : Int) * 1) * (9299974864153915532860512460865529180617520422029497077382445359115484859877269252684396030842465898644101485218203176011 : Int) = (9343597510098121791841174257670121015872642789315222421851238557933017909962830176291899320155640730326290861727260821636 : Int) * 1 * 9299974864153915532860512460865529180617520422029497077382445359115484859877269252684396030842465898644101485218203176011 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G010082P03LogY ^ 2) * q11EdgeS002G010082P03LogH1)) = N3.frac (9343597510098121791841174257670121015872642789315222421851238557933017909962830176291899320155640730326290861727260821636) (9299974864153915532860512460865529180617520422029497077382445359115484859877269252684396030842465898644101485218203176011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9299974864153915532860512460865529180617520422029497077382445359115484859877269252684396030842465898644101485218203176011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9299974864153915532860512460865529180617520422029497077382445359115484859877269252684396030842465898644101485218203176011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9343597510098121791841174257670121015872642789315222421851238557933017909962830176291899320155640730326290861727260821636 : Int) * 9299974864153915532860512460865529180617520422029497077382445359115484859877269252684396030842465898644101485218203176011 = (9343597510098121791841174257670121015872642789315222421851238557933017909962830176291899320155640730326290861727260821636 : Int) * 9299974864153915532860512460865529180617520422029497077382445359115484859877269252684396030842465898644101485218203176011 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G010082P03LogY ^ 2) * q11EdgeS002G010082P03LogH1)) = q11EdgeS002G010082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082P03LogY ^ 2) 0 5 q11EdgeS002G010082P03LogH1 q11EdgeS002G010082P03LogH0 q11EdgeS002G010082P03LogH1_exact hBridge32
theorem q11EdgeS002G010082P03LogP0_exact : (q11EdgeS002G010082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G010082P03LogP0 := by
  have hBridge1 : q11EdgeS002G010082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G010082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G010082P03LogP1_exact : (q11EdgeS002G010082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G010082P03LogP1 := by
  have hBridge1 : q11EdgeS002G010082P03LogP1 = N3.frac (13493109863399662130625) (966980726377860802123201) := rfl
  have hBridge2 : q11EdgeS002G010082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G010082P03LogY = N3.frac (-116159846175) (983351781601) := rfl
  have hInt4 : (983351781601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983351781601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (966980726377860802123201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-116159846175 : Int) * (-116159846175 : Int) * (966980726377860802123201 : Int) = (13493109863399662130625 : Int) * 983351781601 * 983351781601 := rfl
  have hBridge8 : (q11EdgeS002G010082P03LogY * q11EdgeS002G010082P03LogY) = N3.frac (13493109863399662130625) (966980726377860802123201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P03LogY ^ 2) = (q11EdgeS002G010082P03LogY * q11EdgeS002G010082P03LogY) := pow_two q11EdgeS002G010082P03LogY
  have hBridge10 : (q11EdgeS002G010082P03LogY ^ 2) = N3.frac (13493109863399662130625) (966980726377860802123201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (966980726377860802123201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (966980726377860802123201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (13493109863399662130625 : Int) * (966980726377860802123201 : Int) = (13493109863399662130625 : Int) * 1 * 966980726377860802123201 := rfl
  have hBridge15 : (q11EdgeS002G010082P03LogP0 * (q11EdgeS002G010082P03LogY ^ 2)) = N3.frac (13493109863399662130625) (966980726377860802123201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (966980726377860802123201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (966980726377860802123201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13493109863399662130625 : Int) * 966980726377860802123201 = (13493109863399662130625 : Int) * 966980726377860802123201 := rfl
  have hBridge19 : (q11EdgeS002G010082P03LogP0 * (q11EdgeS002G010082P03LogY ^ 2)) = q11EdgeS002G010082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P03LogY ^ 2) 0 q11EdgeS002G010082P03LogP0 q11EdgeS002G010082P03LogP1 q11EdgeS002G010082P03LogP0_exact hBridge19
theorem q11EdgeS002G010082P03LogP2_exact : (q11EdgeS002G010082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G010082P03LogP2 := by
  have hBridge1 : q11EdgeS002G010082P03LogP2 = N3.frac (182064013785773248842367293527405714562890625) (935051725186255301670849274629040861349582486401) := rfl
  have hBridge2 : q11EdgeS002G010082P03LogP1 = N3.frac (13493109863399662130625) (966980726377860802123201) := rfl
  have hBridge3 : q11EdgeS002G010082P03LogY = N3.frac (-116159846175) (983351781601) := rfl
  have hInt4 : (983351781601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983351781601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (966980726377860802123201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-116159846175 : Int) * (-116159846175 : Int) * (966980726377860802123201 : Int) = (13493109863399662130625 : Int) * 983351781601 * 983351781601 := rfl
  have hBridge8 : (q11EdgeS002G010082P03LogY * q11EdgeS002G010082P03LogY) = N3.frac (13493109863399662130625) (966980726377860802123201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P03LogY ^ 2) = (q11EdgeS002G010082P03LogY * q11EdgeS002G010082P03LogY) := pow_two q11EdgeS002G010082P03LogY
  have hBridge10 : (q11EdgeS002G010082P03LogY ^ 2) = N3.frac (13493109863399662130625) (966980726377860802123201) := hBridge9.trans hBridge8
  have hInt11 : (966980726377860802123201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (966980726377860802123201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (935051725186255301670849274629040861349582486401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13493109863399662130625 : Int) * (13493109863399662130625 : Int) * (935051725186255301670849274629040861349582486401 : Int) = (182064013785773248842367293527405714562890625 : Int) * 966980726377860802123201 * 966980726377860802123201 := rfl
  have hBridge15 : (q11EdgeS002G010082P03LogP1 * (q11EdgeS002G010082P03LogY ^ 2)) = N3.frac (182064013785773248842367293527405714562890625) (935051725186255301670849274629040861349582486401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (935051725186255301670849274629040861349582486401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (935051725186255301670849274629040861349582486401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (182064013785773248842367293527405714562890625 : Int) * 935051725186255301670849274629040861349582486401 = (182064013785773248842367293527405714562890625 : Int) * 935051725186255301670849274629040861349582486401 := rfl
  have hBridge19 : (q11EdgeS002G010082P03LogP1 * (q11EdgeS002G010082P03LogY ^ 2)) = q11EdgeS002G010082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P03LogY ^ 2) 1 q11EdgeS002G010082P03LogP1 q11EdgeS002G010082P03LogP2 q11EdgeS002G010082P03LogP1_exact hBridge19
theorem q11EdgeS002G010082P03LogP3_exact : (q11EdgeS002G010082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G010082P03LogP3 := by
  have hBridge1 : q11EdgeS002G010082P03LogP3 = N3.frac (2456609740182949084696260969508722935271079965688739832746337890625) (904176996421477031736588179878134199145082546340820610961765865509089601) := rfl
  have hBridge2 : q11EdgeS002G010082P03LogP2 = N3.frac (182064013785773248842367293527405714562890625) (935051725186255301670849274629040861349582486401) := rfl
  have hBridge3 : q11EdgeS002G010082P03LogY = N3.frac (-116159846175) (983351781601) := rfl
  have hInt4 : (983351781601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983351781601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (966980726377860802123201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-116159846175 : Int) * (-116159846175 : Int) * (966980726377860802123201 : Int) = (13493109863399662130625 : Int) * 983351781601 * 983351781601 := rfl
  have hBridge8 : (q11EdgeS002G010082P03LogY * q11EdgeS002G010082P03LogY) = N3.frac (13493109863399662130625) (966980726377860802123201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P03LogY ^ 2) = (q11EdgeS002G010082P03LogY * q11EdgeS002G010082P03LogY) := pow_two q11EdgeS002G010082P03LogY
  have hBridge10 : (q11EdgeS002G010082P03LogY ^ 2) = N3.frac (13493109863399662130625) (966980726377860802123201) := hBridge9.trans hBridge8
  have hInt11 : (935051725186255301670849274629040861349582486401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (966980726377860802123201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (904176996421477031736588179878134199145082546340820610961765865509089601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (182064013785773248842367293527405714562890625 : Int) * (13493109863399662130625 : Int) * (904176996421477031736588179878134199145082546340820610961765865509089601 : Int) = (2456609740182949084696260969508722935271079965688739832746337890625 : Int) * 935051725186255301670849274629040861349582486401 * 966980726377860802123201 := rfl
  have hBridge15 : (q11EdgeS002G010082P03LogP2 * (q11EdgeS002G010082P03LogY ^ 2)) = N3.frac (2456609740182949084696260969508722935271079965688739832746337890625) (904176996421477031736588179878134199145082546340820610961765865509089601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (904176996421477031736588179878134199145082546340820610961765865509089601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (904176996421477031736588179878134199145082546340820610961765865509089601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2456609740182949084696260969508722935271079965688739832746337890625 : Int) * 904176996421477031736588179878134199145082546340820610961765865509089601 = (2456609740182949084696260969508722935271079965688739832746337890625 : Int) * 904176996421477031736588179878134199145082546340820610961765865509089601 := rfl
  have hBridge19 : (q11EdgeS002G010082P03LogP2 * (q11EdgeS002G010082P03LogY ^ 2)) = q11EdgeS002G010082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P03LogY ^ 2) 2 q11EdgeS002G010082P03LogP2 q11EdgeS002G010082P03LogP3 q11EdgeS002G010082P03LogP2_exact hBridge19
theorem q11EdgeS002G010082P03LogP4_exact : (q11EdgeS002G010082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G010082P03LogP4 := by
  have hBridge1 : q11EdgeS002G010082P03LogP4 = N3.frac (33147305115786231602017586355385692942485404031529680806302495826249510280908355712890625) (874321728773792307270137030314265853594191951092329974608989871059876103342619577320305349932801) := rfl
  have hBridge2 : q11EdgeS002G010082P03LogP3 = N3.frac (2456609740182949084696260969508722935271079965688739832746337890625) (904176996421477031736588179878134199145082546340820610961765865509089601) := rfl
  have hBridge3 : q11EdgeS002G010082P03LogY = N3.frac (-116159846175) (983351781601) := rfl
  have hInt4 : (983351781601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983351781601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (966980726377860802123201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-116159846175 : Int) * (-116159846175 : Int) * (966980726377860802123201 : Int) = (13493109863399662130625 : Int) * 983351781601 * 983351781601 := rfl
  have hBridge8 : (q11EdgeS002G010082P03LogY * q11EdgeS002G010082P03LogY) = N3.frac (13493109863399662130625) (966980726377860802123201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P03LogY ^ 2) = (q11EdgeS002G010082P03LogY * q11EdgeS002G010082P03LogY) := pow_two q11EdgeS002G010082P03LogY
  have hBridge10 : (q11EdgeS002G010082P03LogY ^ 2) = N3.frac (13493109863399662130625) (966980726377860802123201) := hBridge9.trans hBridge8
  have hInt11 : (904176996421477031736588179878134199145082546340820610961765865509089601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (966980726377860802123201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (874321728773792307270137030314265853594191951092329974608989871059876103342619577320305349932801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2456609740182949084696260969508722935271079965688739832746337890625 : Int) * (13493109863399662130625 : Int) * (874321728773792307270137030314265853594191951092329974608989871059876103342619577320305349932801 : Int) = (33147305115786231602017586355385692942485404031529680806302495826249510280908355712890625 : Int) * 904176996421477031736588179878134199145082546340820610961765865509089601 * 966980726377860802123201 := rfl
  have hBridge15 : (q11EdgeS002G010082P03LogP3 * (q11EdgeS002G010082P03LogY ^ 2)) = N3.frac (33147305115786231602017586355385692942485404031529680806302495826249510280908355712890625) (874321728773792307270137030314265853594191951092329974608989871059876103342619577320305349932801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (874321728773792307270137030314265853594191951092329974608989871059876103342619577320305349932801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (874321728773792307270137030314265853594191951092329974608989871059876103342619577320305349932801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33147305115786231602017586355385692942485404031529680806302495826249510280908355712890625 : Int) * 874321728773792307270137030314265853594191951092329974608989871059876103342619577320305349932801 = (33147305115786231602017586355385692942485404031529680806302495826249510280908355712890625 : Int) * 874321728773792307270137030314265853594191951092329974608989871059876103342619577320305349932801 := rfl
  have hBridge19 : (q11EdgeS002G010082P03LogP3 * (q11EdgeS002G010082P03LogY ^ 2)) = q11EdgeS002G010082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P03LogY ^ 2) 3 q11EdgeS002G010082P03LogP3 q11EdgeS002G010082P03LogP4 q11EdgeS002G010082P03LogP3_exact hBridge19
theorem q11EdgeS002G010082P03LogP5_exact : (q11EdgeS002G010082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G010082P03LogP5 := by
  have hBridge1 : q11EdgeS002G010082P03LogP5 = N3.frac (447260229602933281215837872795410972222852671356408841222967115903656624880418484150447564132313632965087890625) (845452260377628684805501132805957198237956402002681552489313214465044078170660841153126911894769627149463771383473016001) := rfl
  have hBridge2 : q11EdgeS002G010082P03LogP4 = N3.frac (33147305115786231602017586355385692942485404031529680806302495826249510280908355712890625) (874321728773792307270137030314265853594191951092329974608989871059876103342619577320305349932801) := rfl
  have hBridge3 : q11EdgeS002G010082P03LogY = N3.frac (-116159846175) (983351781601) := rfl
  have hInt4 : (983351781601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983351781601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (966980726377860802123201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-116159846175 : Int) * (-116159846175 : Int) * (966980726377860802123201 : Int) = (13493109863399662130625 : Int) * 983351781601 * 983351781601 := rfl
  have hBridge8 : (q11EdgeS002G010082P03LogY * q11EdgeS002G010082P03LogY) = N3.frac (13493109863399662130625) (966980726377860802123201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P03LogY ^ 2) = (q11EdgeS002G010082P03LogY * q11EdgeS002G010082P03LogY) := pow_two q11EdgeS002G010082P03LogY
  have hBridge10 : (q11EdgeS002G010082P03LogY ^ 2) = N3.frac (13493109863399662130625) (966980726377860802123201) := hBridge9.trans hBridge8
  have hInt11 : (874321728773792307270137030314265853594191951092329974608989871059876103342619577320305349932801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (966980726377860802123201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (845452260377628684805501132805957198237956402002681552489313214465044078170660841153126911894769627149463771383473016001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33147305115786231602017586355385692942485404031529680806302495826249510280908355712890625 : Int) * (13493109863399662130625 : Int) * (845452260377628684805501132805957198237956402002681552489313214465044078170660841153126911894769627149463771383473016001 : Int) = (447260229602933281215837872795410972222852671356408841222967115903656624880418484150447564132313632965087890625 : Int) * 874321728773792307270137030314265853594191951092329974608989871059876103342619577320305349932801 * 966980726377860802123201 := rfl
  have hBridge15 : (q11EdgeS002G010082P03LogP4 * (q11EdgeS002G010082P03LogY ^ 2)) = N3.frac (447260229602933281215837872795410972222852671356408841222967115903656624880418484150447564132313632965087890625) (845452260377628684805501132805957198237956402002681552489313214465044078170660841153126911894769627149463771383473016001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (845452260377628684805501132805957198237956402002681552489313214465044078170660841153126911894769627149463771383473016001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (845452260377628684805501132805957198237956402002681552489313214465044078170660841153126911894769627149463771383473016001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (447260229602933281215837872795410972222852671356408841222967115903656624880418484150447564132313632965087890625 : Int) * 845452260377628684805501132805957198237956402002681552489313214465044078170660841153126911894769627149463771383473016001 = (447260229602933281215837872795410972222852671356408841222967115903656624880418484150447564132313632965087890625 : Int) * 845452260377628684805501132805957198237956402002681552489313214465044078170660841153126911894769627149463771383473016001 := rfl
  have hBridge19 : (q11EdgeS002G010082P03LogP4 * (q11EdgeS002G010082P03LogY ^ 2)) = q11EdgeS002G010082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P03LogY ^ 2) 4 q11EdgeS002G010082P03LogP4 q11EdgeS002G010082P03LogP5 q11EdgeS002G010082P03LogP4_exact hBridge19
theorem q11EdgeS002G010082P03LogP6_exact : (q11EdgeS002G010082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G010082P03LogP6 := by
  have hBridge1 : q11EdgeS002G010082P03LogP6 = N3.frac (6034931415561736606811309646145143225174574087756145714715793839956051731165632572986017640675246784499051147615613996982574462890625) (817536040857763689054812815824123012327755044731594787254805323622151381926661805756245832216961095690985167755373628773401446195711951846339201) := rfl
  have hBridge2 : q11EdgeS002G010082P03LogP5 = N3.frac (447260229602933281215837872795410972222852671356408841222967115903656624880418484150447564132313632965087890625) (845452260377628684805501132805957198237956402002681552489313214465044078170660841153126911894769627149463771383473016001) := rfl
  have hBridge3 : q11EdgeS002G010082P03LogY = N3.frac (-116159846175) (983351781601) := rfl
  have hInt4 : (983351781601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983351781601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (966980726377860802123201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-116159846175 : Int) * (-116159846175 : Int) * (966980726377860802123201 : Int) = (13493109863399662130625 : Int) * 983351781601 * 983351781601 := rfl
  have hBridge8 : (q11EdgeS002G010082P03LogY * q11EdgeS002G010082P03LogY) = N3.frac (13493109863399662130625) (966980726377860802123201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P03LogY ^ 2) = (q11EdgeS002G010082P03LogY * q11EdgeS002G010082P03LogY) := pow_two q11EdgeS002G010082P03LogY
  have hBridge10 : (q11EdgeS002G010082P03LogY ^ 2) = N3.frac (13493109863399662130625) (966980726377860802123201) := hBridge9.trans hBridge8
  have hInt11 : (845452260377628684805501132805957198237956402002681552489313214465044078170660841153126911894769627149463771383473016001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (966980726377860802123201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (817536040857763689054812815824123012327755044731594787254805323622151381926661805756245832216961095690985167755373628773401446195711951846339201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (447260229602933281215837872795410972222852671356408841222967115903656624880418484150447564132313632965087890625 : Int) * (13493109863399662130625 : Int) * (817536040857763689054812815824123012327755044731594787254805323622151381926661805756245832216961095690985167755373628773401446195711951846339201 : Int) = (6034931415561736606811309646145143225174574087756145714715793839956051731165632572986017640675246784499051147615613996982574462890625 : Int) * 845452260377628684805501132805957198237956402002681552489313214465044078170660841153126911894769627149463771383473016001 * 966980726377860802123201 := rfl
  have hBridge15 : (q11EdgeS002G010082P03LogP5 * (q11EdgeS002G010082P03LogY ^ 2)) = N3.frac (6034931415561736606811309646145143225174574087756145714715793839956051731165632572986017640675246784499051147615613996982574462890625) (817536040857763689054812815824123012327755044731594787254805323622151381926661805756245832216961095690985167755373628773401446195711951846339201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (817536040857763689054812815824123012327755044731594787254805323622151381926661805756245832216961095690985167755373628773401446195711951846339201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (817536040857763689054812815824123012327755044731594787254805323622151381926661805756245832216961095690985167755373628773401446195711951846339201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6034931415561736606811309646145143225174574087756145714715793839956051731165632572986017640675246784499051147615613996982574462890625 : Int) * 817536040857763689054812815824123012327755044731594787254805323622151381926661805756245832216961095690985167755373628773401446195711951846339201 = (6034931415561736606811309646145143225174574087756145714715793839956051731165632572986017640675246784499051147615613996982574462890625 : Int) * 817536040857763689054812815824123012327755044731594787254805323622151381926661805756245832216961095690985167755373628773401446195711951846339201 := rfl
  have hBridge19 : (q11EdgeS002G010082P03LogP5 * (q11EdgeS002G010082P03LogY ^ 2)) = q11EdgeS002G010082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P03LogY ^ 2) 5 q11EdgeS002G010082P03LogP5 q11EdgeS002G010082P03LogP6 q11EdgeS002G010082P03LogP5_exact hBridge19
def q11EdgeS002G010082P03LogPositive : QI := ⟨((1263265530315 : Rat) / 1099511627776), ((1263265530321 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G010082P03LogPositive_exact : logPos q11EdgeS002G010082P03LogArgument q11EdgeS002G010082P03LogK = q11EdgeS002G010082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G010082P03LogArgument q11EdgeS002G010082P03LogK q11EdgeS002G010082P03LogDown q11EdgeS002G010082P03LogUp q11EdgeS002G010082P03LogY q11EdgeS002G010082P03LogH0 q11EdgeS002G010082P03LogP6 q11EdgeS002G010082P03LogPositive
    q11EdgeS002G010082P03LogDown_exact q11EdgeS002G010082P03LogUp_exact q11EdgeS002G010082P03LogY_exact q11EdgeS002G010082P03LogH0_exact q11EdgeS002G010082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P03LogDown = N3.frac (433595967713) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G010082P03LogUp = N3.frac (867191935427) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G010082P03LogY = N3.frac (-116159846175) (983351781601) := rfl
  have hBridge7 : q11EdgeS002G010082P03LogH0 = N3.frac (9343597510098121791841174257670121015872642789315222421851238557933017909962830176291899320155640730326290861727260821636) (9299974864153915532860512460865529180617520422029497077382445359115484859877269252684396030842465898644101485218203176011) := rfl
  have hBridge8 : q11EdgeS002G010082P03LogP6 = N3.frac (6034931415561736606811309646145143225174574087756145714715793839956051731165632572986017640675246784499051147615613996982574462890625) (817536040857763689054812815824123012327755044731594787254805323622151381926661805756245832216961095690985167755373628773401446195711951846339201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (433595967713 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 433595967712 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G010082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (983351781601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 983351781600 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-116159846175 : Int) * 1 < (0 : Int) * 983351781601 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116159846174 rfl
  have hBridge16 : q11EdgeS002G010082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G010082P03LogY) = N3.frac (116159846175) (983351781601) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-116159846175) (983351781601))
  have hInt18 : (983351781601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9299974864153915532860512460865529180617520422029497077382445359115484859877269252684396030842465898644101485218203176011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9145146851510270790718452188213978910247892424357707359218050205528246282467254561829978688701591786399764685719170259366413434373611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-116159846175 : Int) * (9343597510098121791841174257670121015872642789315222421851238557933017909962830176291899320155640730326290861727260821636 : Int) * (9145146851510270790718452188213978910247892424357707359218050205528246282467254561829978688701591786399764685719170259366413434373611 : Int) = (-1085350849494110836496686171802331071097400919797579170108150829622728186374802353245715156927866304293266604056546811845341871842300 : Int) * 983351781601 * 9299974864153915532860512460865529180617520422029497077382445359115484859877269252684396030842465898644101485218203176011 := rfl
  have hBridge22 : (q11EdgeS002G010082P03LogY * q11EdgeS002G010082P03LogH0) = N3.frac (-1085350849494110836496686171802331071097400919797579170108150829622728186374802353245715156927866304293266604056546811845341871842300) (9145146851510270790718452188213978910247892424357707359218050205528246282467254561829978688701591786399764685719170259366413434373611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9145146851510270790718452188213978910247892424357707359218050205528246282467254561829978688701591786399764685719170259366413434373611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9145146851510270790718452188213978910247892424357707359218050205528246282467254561829978688701591786399764685719170259366413434373611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1085350849494110836496686171802331071097400919797579170108150829622728186374802353245715156927866304293266604056546811845341871842300 : Int) * (9145146851510270790718452188213978910247892424357707359218050205528246282467254561829978688701591786399764685719170259366413434373611 : Int) = (-2170701698988221672993372343604662142194801839595158340216301659245456372749604706491430313855732608586533208113093623690683743684600 : Int) * 1 * 9145146851510270790718452188213978910247892424357707359218050205528246282467254561829978688701591786399764685719170259366413434373611 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G010082P03LogY * q11EdgeS002G010082P03LogH0)) = N3.frac (-2170701698988221672993372343604662142194801839595158340216301659245456372749604706491430313855732608586533208113093623690683743684600) (9145146851510270790718452188213978910247892424357707359218050205528246282467254561829978688701591786399764685719170259366413434373611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (983351781601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (817536040857763689054812815824123012327755044731594787254805323622151381926661805756245832216961095690985167755373628773401446195711951846339201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (803925522300509851864696366184218849245880809377529182901017382932261931966107078613004136243879617017835308867112515995736708437343291574706774693116840801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (116159846175 : Int) * (6034931415561736606811309646145143225174574087756145714715793839956051731165632572986017640675246784499051147615613996982574462890625 : Int) * (803925522300509851864696366184218849245880809377529182901017382932261931966107078613004136243879617017835308867112515995736708437343291574706774693116840801 : Int) = (701016704908326325463068185746513518759621913554894837132272046292307537852542333124625269566673089617573155740486939917672763764858245849609375 : Int) * 983351781601 * 817536040857763689054812815824123012327755044731594787254805323622151381926661805756245832216961095690985167755373628773401446195711951846339201 := rfl
  have hBridge32 : ((-q11EdgeS002G010082P03LogY) * q11EdgeS002G010082P03LogP6) = N3.frac (701016704908326325463068185746513518759621913554894837132272046292307537852542333124625269566673089617573155740486939917672763764858245849609375) (803925522300509851864696366184218849245880809377529182901017382932261931966107078613004136243879617017835308867112515995736708437343291574706774693116840801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (983351781601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (983351781601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (966980726377860802123201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-116159846175 : Int) * (-116159846175 : Int) * (966980726377860802123201 : Int) = (13493109863399662130625 : Int) * 983351781601 * 983351781601 := rfl
  have hBridge37 : (q11EdgeS002G010082P03LogY * q11EdgeS002G010082P03LogY) = N3.frac (13493109863399662130625) (966980726377860802123201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G010082P03LogY ^ 2) = (q11EdgeS002G010082P03LogY * q11EdgeS002G010082P03LogY) := pow_two q11EdgeS002G010082P03LogY
  have hBridge39 : (q11EdgeS002G010082P03LogY ^ 2) = N3.frac (13493109863399662130625) (966980726377860802123201) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (966980726377860802123201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (966980726377860802123201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 966980726377860802123201 - (13493109863399662130625 : Int) * 1) * (966980726377860802123201 : Int) = (953487616514461139992576 : Int) * 1 * 966980726377860802123201 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G010082P03LogY ^ 2)) = N3.frac (953487616514461139992576) (966980726377860802123201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (803925522300509851864696366184218849245880809377529182901017382932261931966107078613004136243879617017835308867112515995736708437343291574706774693116840801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (966980726377860802123201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (792707661283750615489460269693294011858209571071098050997202168826246687855366020925219551942645573847053920146209064965997946770202583532272986149068210176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (953487616514461139992576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (701016704908326325463068185746513518759621913554894837132272046292307537852542333124625269566673089617573155740486939917672763764858245849609375 : Int) * 966980726377860802123201 * (792707661283750615489460269693294011858209571071098050997202168826246687855366020925219551942645573847053920146209064965997946770202583532272986149068210176 : Int) = (701016704908326325463068185746513518759621913554894837132272046292307537852542333124625269566673089617573155740486939917672763764858245849609375 : Int) * 803925522300509851864696366184218849245880809377529182901017382932261931966107078613004136243879617017835308867112515995736708437343291574706774693116840801 * (953487616514461139992576 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G010082P03LogY) * q11EdgeS002G010082P03LogP6) / ((1 : Rat) - (q11EdgeS002G010082P03LogY ^ 2))) = N3.frac (701016704908326325463068185746513518759621913554894837132272046292307537852542333124625269566673089617573155740486939917672763764858245849609375) (792707661283750615489460269693294011858209571071098050997202168826246687855366020925219551942645573847053920146209064965997946770202583532272986149068210176) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (792707661283750615489460269693294011858209571071098050997202168826246687855366020925219551942645573847053920146209064965997946770202583532272986149068210176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (396353830641875307744730134846647005929104785535549025498601084413123343927683010462609775971322786923526960073104532482998973385101291766136493074534105088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (701016704908326325463068185746513518759621913554894837132272046292307537852542333124625269566673089617573155740486939917672763764858245849609375 : Int) * (396353830641875307744730134846647005929104785535549025498601084413123343927683010462609775971322786923526960073104532482998973385101291766136493074534105088 : Int) = (701016704908326325463068185746513518759621913554894837132272046292307537852542333124625269566673089617573155740486939917672763764858245849609375 : Int) * 1 * 792707661283750615489460269693294011858209571071098050997202168826246687855366020925219551942645573847053920146209064965997946770202583532272986149068210176 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G010082P03LogY) * q11EdgeS002G010082P03LogP6) / ((1 : Rat) - (q11EdgeS002G010082P03LogY ^ 2)))) = N3.frac (701016704908326325463068185746513518759621913554894837132272046292307537852542333124625269566673089617573155740486939917672763764858245849609375) (396353830641875307744730134846647005929104785535549025498601084413123343927683010462609775971322786923526960073104532482998973385101291766136493074534105088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G010082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G010082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G010082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G010082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((867191935427 : Int) * 549755813888 - (433595967713 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G010082P03LogUp - q11EdgeS002G010082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (867191935426 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (433595967713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (867191935426 : Int) = (1 : Int) * 1099511627776 * (433595967713 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G010082P03LogUp - q11EdgeS002G010082P03LogDown) / q11EdgeS002G010082P03LogDown) = N3.frac (1) (867191935426) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (9145146851510270790718452188213978910247892424357707359218050205528246282467254561829978688701591786399764685719170259366413434373611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (396353830641875307744730134846647005929104785535549025498601084413123343927683010462609775971322786923526960073104532482998973385101291766136493074534105088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4359892137060628385192031483313117065220152640891039280484611928544356783204513115088707535684550656158796560804149857312988707236114209427501423819875155968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2170701698988221672993372343604662142194801839595158340216301659245456372749604706491430313855732608586533208113093623690683743684600 : Int) * 396353830641875307744730134846647005929104785535549025498601084413123343927683010462609775971322786923526960073104532482998973385101291766136493074534105088 - (701016704908326325463068185746513518759621913554894837132272046292307537852542333124625269566673089617573155740486939917672763764858245849609375 : Int) * 9145146851510270790718452188213978910247892424357707359218050205528246282467254561829978688701591786399764685719170259366413434373611) * (4359892137060628385192031483313117065220152640891039280484611928544356783204513115088707535684550656158796560804149857312988707236114209427501423819875155968 : Int) = (-1034868594573796566607633718955859321584110654875086228891067084579368241692500962097218924728414791490443550489354405535747424443790834904797180869788467925 : Int) * 9145146851510270790718452188213978910247892424357707359218050205528246282467254561829978688701591786399764685719170259366413434373611 * 396353830641875307744730134846647005929104785535549025498601084413123343927683010462609775971322786923526960073104532482998973385101291766136493074534105088 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G010082P03LogY * q11EdgeS002G010082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G010082P03LogY) * q11EdgeS002G010082P03LogP6) / ((1 : Rat) - (q11EdgeS002G010082P03LogY ^ 2))))) = N3.frac (-1034868594573796566607633718955859321584110654875086228891067084579368241692500962097218924728414791490443550489354405535747424443790834904797180869788467925) (4359892137060628385192031483313117065220152640891039280484611928544356783204513115088707535684550656158796560804149857312988707236114209427501423819875155968) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G010082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4359892137060628385192031483313117065220152640891039280484611928544356783204513115088707535684550656158796560804149857312988707236114209427501423819875155968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2078958576708139603229537717491682560548855133481521263353639568588426963426834638161042945711398437575720100786280563980573991411263565744162284765184000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1034868594573796566607633718955859321584110654875086228891067084579368241692500962097218924728414791490443550489354405535747424443790834904797180869788467925 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 4359892137060628385192031483313117065220152640891039280484611928544356783204513115088707535684550656158796560804149857312988707236114209427501423819875155968) * (2078958576708139603229537717491682560548855133481521263353639568588426963426834638161042945711398437575720100786280563980573991411263565744162284765184000000000000000000000 : Int) = (2388584752142096445685532050787524814473856317658495702571207929486136783963935948685491085872143872842696169986596603443014081727429011208111032301397019900138300440609831 : Int) * 4359892137060628385192031483313117065220152640891039280484611928544356783204513115088707535684550656158796560804149857312988707236114209427501423819875155968 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G010082P03LogY * q11EdgeS002G010082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G010082P03LogY) * q11EdgeS002G010082P03LogP6) / ((1 : Rat) - (q11EdgeS002G010082P03LogY ^ 2))))) + ((q11EdgeS002G010082P03LogK : Rat) * L2.lo)) = N3.frac (2388584752142096445685532050787524814473856317658495702571207929486136783963935948685491085872143872842696169986596603443014081727429011208111032301397019900138300440609831) (2078958576708139603229537717491682560548855133481521263353639568588426963426834638161042945711398437575720100786280563980573991411263565744162284765184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (9145146851510270790718452188213978910247892424357707359218050205528246282467254561829978688701591786399764685719170259366413434373611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (396353830641875307744730134846647005929104785535549025498601084413123343927683010462609775971322786923526960073104532482998973385101291766136493074534105088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4359892137060628385192031483313117065220152640891039280484611928544356783204513115088707535684550656158796560804149857312988707236114209427501423819875155968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2170701698988221672993372343604662142194801839595158340216301659245456372749604706491430313855732608586533208113093623690683743684600 : Int) * 396353830641875307744730134846647005929104785535549025498601084413123343927683010462609775971322786923526960073104532482998973385101291766136493074534105088 + (701016704908326325463068185746513518759621913554894837132272046292307537852542333124625269566673089617573155740486939917672763764858245849609375 : Int) * 9145146851510270790718452188213978910247892424357707359218050205528246282467254561829978688701591786399764685719170259366413434373611) * (4359892137060628385192031483313117065220152640891039280484611928544356783204513115088707535684550656158796560804149857312988707236114209427501423819875155968 : Int) = (-1034868594558374199099650539795671821497687357462374546792859398162458256674070196264462993399673035559976742517767796109456711765602034101970299461097061675 : Int) * 9145146851510270790718452188213978910247892424357707359218050205528246282467254561829978688701591786399764685719170259366413434373611 * 396353830641875307744730134846647005929104785535549025498601084413123343927683010462609775971322786923526960073104532482998973385101291766136493074534105088 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G010082P03LogY * q11EdgeS002G010082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G010082P03LogY) * q11EdgeS002G010082P03LogP6) / ((1 : Rat) - (q11EdgeS002G010082P03LogY ^ 2))))) = N3.frac (-1034868594558374199099650539795671821497687357462374546792859398162458256674070196264462993399673035559976742517767796109456711765602034101970299461097061675) (4359892137060628385192031483313117065220152640891039280484611928544356783204513115088707535684550656158796560804149857312988707236114209427501423819875155968) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4359892137060628385192031483313117065220152640891039280484611928544356783204513115088707535684550656158796560804149857312988707236114209427501423819875155968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (867191935426 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4359892137060628385192031483313117065220152640891039280484611928544356783204513115088707535684550656158796560804149857312988707236114209427501423819875155968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1034868594558374199099650539795671821497687357462374546792859398162458256674070196264462993399673035559976742517767796109456711765602034101970299461097061675 : Int) * 867191935426 + (1 : Int) * 4359892137060628385192031483313117065220152640891039280484611928544356783204513115088707535684550656158796560804149857312988707236114209427501423819875155968) * (4359892137060628385192031483313117065220152640891039280484611928544356783204513115088707535684550656158796560804149857312988707236114209427501423819875155968 : Int) = (-1034868594553346601449173230195129125498696166925472349389269957277545610304069569552471897523325314807291903935274457625327488789060007429144737670322552107 : Int) * 4359892137060628385192031483313117065220152640891039280484611928544356783204513115088707535684550656158796560804149857312988707236114209427501423819875155968 * 867191935426 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G010082P03LogY * q11EdgeS002G010082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G010082P03LogY) * q11EdgeS002G010082P03LogP6) / ((1 : Rat) - (q11EdgeS002G010082P03LogY ^ 2))))) + ((q11EdgeS002G010082P03LogUp - q11EdgeS002G010082P03LogDown) / q11EdgeS002G010082P03LogDown)) = N3.frac (-1034868594553346601449173230195129125498696166925472349389269957277545610304069569552471897523325314807291903935274457625327488789060007429144737670322552107) (4359892137060628385192031483313117065220152640891039280484611928544356783204513115088707535684550656158796560804149857312988707236114209427501423819875155968) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G010082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4359892137060628385192031483313117065220152640891039280484611928544356783204513115088707535684550656158796560804149857312988707236114209427501423819875155968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2078958576708139603229537717491682560548855133481521263353639568588426963426834638161042945711398437575720100786280563980573991411263565744162284765184000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1034868594553346601449173230195129125498696166925472349389269957277545610304069569552471897523325314807291903935274457625327488789060007429144737670322552107 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 4359892137060628385192031483313117065220152640891039280484611928544356783204513115088707535684550656158796560804149857312988707236114209427501423819875155968) * (2078958576708139603229537717491682560548855133481521263353639568588426963426834638161042945711398437575720100786280563980573991411263565744162284765184000000000000000000000 : Int) = (2388584752151847748961203186229710909165990483859248015056062357102067679745167169122462626691072831217353353455152554190855692052450338794417804826201203973040504404671449 : Int) * 4359892137060628385192031483313117065220152640891039280484611928544356783204513115088707535684550656158796560804149857312988707236114209427501423819875155968 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G010082P03LogY * q11EdgeS002G010082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G010082P03LogY) * q11EdgeS002G010082P03LogP6) / ((1 : Rat) - (q11EdgeS002G010082P03LogY ^ 2))))) + ((q11EdgeS002G010082P03LogUp - q11EdgeS002G010082P03LogDown) / q11EdgeS002G010082P03LogDown)) + ((q11EdgeS002G010082P03LogK : Rat) * L2.hi)) = N3.frac (2388584752151847748961203186229710909165990483859248015056062357102067679745167169122462626691072831217353353455152554190855692052450338794417804826201203973040504404671449) (2078958576708139603229537717491682560548855133481521263353639568588426963426834638161042945711398437575720100786280563980573991411263565744162284765184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2078958576708139603229537717491682560548855133481521263353639568588426963426834638161042945711398437575720100786280563980573991411263565744162284765184000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1263265530315 : Int) * 2078958576708139603229537717491682560548855133481521263353639568588426963426834638161042945711398437575720100786280563980573991411263565744162284765184000000000000000000000 ≤ (2388584752142096445685532050787524814473856317658495702571207929486136783963935948685491085872143872842696169986596603443014081727429011208111032301397019900138300440609831 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 564382998067666014585890022755587160989871806185314101633878636931499740666058113619204059783150166777662420604088437569246416879273140540541780683567684977053296918265856 rfl
  have hInt115 : (2388584752142096445685532050787524814473856317658495702571207929486136783963935948685491085872143872842696169986596603443014081727429011208111032301397019900138300440609831 : Int) * 1099511627776 < ((1263265530315 : Int)+1) * 2078958576708139603229537717491682560548855133481521263353639568588426963426834638161042945711398437575720100786280563980573991411263565744162284765184000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1514575578640473588643647694736095399558983327296207161719760931656927222760776524541838885928248270798057680182192126411327574531990425203620504081616315022946703081734143 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G010082P03LogY * q11EdgeS002G010082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G010082P03LogY) * q11EdgeS002G010082P03LogP6) / ((1 : Rat) - (q11EdgeS002G010082P03LogY ^ 2))))) + ((q11EdgeS002G010082P03LogK : Rat) * L2.lo))) = N3.frac (1263265530315) 1099511627776 := root129_rdn_cert (1263265530315 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2078958576708139603229537717491682560548855133481521263353639568588426963426834638161042945711398437575720100786280563980573991411263565744162284765184000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1263265530321 : Int)-1) * 2078958576708139603229537717491682560548855133481521263353639568588426963426834638161042945711398437575720100786280563980573991411263565744162284765184000000000000000000000 < (2388584752151847748961203186229710909165990483859248015056062357102067679745167169122462626691072831217353353455152554190855692052450338794417804826201203973040504404671449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 891261452097578987334399950158085021019292834796206839258626963940715295617541780421396426649625040382493035563299104755664776159647898660132122509883417960402708462567423 rfl
  have hInt119 : (2388584752151847748961203186229710909165990483859248015056062357102067679745167169122462626691072831217353353455152554190855692052450338794417804826201203973040504404671449 : Int) * 1099511627776 ≤ (1263265530321 : Int) * 2078958576708139603229537717491682560548855133481521263353639568588426963426834638161042945711398437575720100786280563980573991411263565744162284765184000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1187697124610560615895137767333597539529562298685314424095012604647711667809292857739646519061773397193227065222981459224909215251615667084030162255300582039597291537432576 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G010082P03LogY * q11EdgeS002G010082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G010082P03LogY) * q11EdgeS002G010082P03LogP6) / ((1 : Rat) - (q11EdgeS002G010082P03LogY ^ 2))))) + ((q11EdgeS002G010082P03LogUp - q11EdgeS002G010082P03LogDown) / q11EdgeS002G010082P03LogDown)) + ((q11EdgeS002G010082P03LogK : Rat) * L2.hi))) = N3.frac (1263265530321) 1099511627776 := root129_rup_cert (1263265530321 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G010082P03LogPositive.lo = N3.frac (1263265530315) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G010082P03LogPositive.hi = N3.frac (1263265530321) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1263265530315 : Int) * 1099511627776 = (1263265530315 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G010082P03LogY * q11EdgeS002G010082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G010082P03LogY) * q11EdgeS002G010082P03LogP6) / ((1 : Rat) - (q11EdgeS002G010082P03LogY ^ 2))))) + ((q11EdgeS002G010082P03LogK : Rat) * L2.lo))) = q11EdgeS002G010082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1263265530321 : Int) * 1099511627776 = (1263265530321 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G010082P03LogY * q11EdgeS002G010082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G010082P03LogY) * q11EdgeS002G010082P03LogP6) / ((1 : Rat) - (q11EdgeS002G010082P03LogY ^ 2))))) + ((q11EdgeS002G010082P03LogUp - q11EdgeS002G010082P03LogDown) / q11EdgeS002G010082P03LogDown)) + ((q11EdgeS002G010082P03LogK : Rat) * L2.hi))) = q11EdgeS002G010082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G010082P03LogValue : QI := ⟨((1263265530315 : Rat) / 1099511627776), ((1263265530321 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G010082P03LogValue_exact : logI q11EdgeS002G010082P03LogArgument = q11EdgeS002G010082P03LogValue := by
  refine q11LogI082_exact q11EdgeS002G010082P03LogArgument q11EdgeS002G010082P03LogK q11EdgeS002G010082P03LogPositive q11EdgeS002G010082P03LogValue q11EdgeS002G010082P03LogK_exact q11EdgeS002G010082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P03LogArgument = N3.frac (12741592501255036997868657488262360801) (4038762510117869422966345061626562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4038762510117869422966345061626562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4038762510117869422966345061626562499 rfl
  have hInt7 : (0 : Int) * 4038762510117869422966345061626562500 < (12741592501255036997868657488262360801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12741592501255036997868657488262360800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G010082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G010082P03LogPositive.lo = N3.frac (1263265530315) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G010082P03LogPositive.hi = N3.frac (1263265530321) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G010082P03LogValue.lo = N3.frac (1263265530315) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G010082P03LogValue.hi = N3.frac (1263265530321) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1263265530315 : Int) * 1099511627776 = (1263265530315 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G010082P03LogPositive.lo = q11EdgeS002G010082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1263265530321 : Int) * 1099511627776 = (1263265530321 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G010082P03LogPositive.hi = q11EdgeS002G010082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G010082P03AtanMagnitude : Rat := ((1185101979102966533 : Rat) / 106140469500000000)
def q11EdgeS002G010082P03AtanReduced : Rat := ((106140469500000000 : Rat) / 1185101979102966533)
def q11EdgeS002G010082P03AtanRatio : Rat := ((106140469500000000 : Rat) / 1185101979102966533)
def q11EdgeS002G010082P03AtanDown : Rat := ((98474800017 : Rat) / 1099511627776)
def q11EdgeS002G010082P03AtanUp : Rat := ((49237400009 : Rat) / 549755813888)
def q11EdgeS002G010082P03AtanIndex : Nat := 0
theorem q11EdgeS002G010082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G010082P03AtanArgument = q11EdgeS002G010082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G010082P03AtanArgument = N3.frac (1185101979102966533) (106140469500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (106140469500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106140469499999999 rfl
  have hInt5 : (0 : Int) * 106140469500000000 ≤ (1185101979102966533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1185101979102966533 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G010082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G010082P03AtanMagnitude = N3.frac (1185101979102966533) (106140469500000000) := rfl
  have hInt8 : (106140469500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (106140469500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1185101979102966533 : Int) * 106140469500000000 = (1185101979102966533 : Int) * 106140469500000000 := rfl
  have hBridge11 : q11EdgeS002G010082P03AtanArgument = q11EdgeS002G010082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G010082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G010082P03AtanMagnitude = q11EdgeS002G010082P03AtanReduced := by
  have hBridge1 : q11EdgeS002G010082P03AtanMagnitude = N3.frac (1185101979102966533) (106140469500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (106140469500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106140469499999999 rfl
  have hInt5 : (1 : Int) * 106140469500000000 < (1185101979102966533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078961509602966532 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G010082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (106140469500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1185101979102966533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1185101979102966533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 106140469500000000 * (1185101979102966533 : Int) = (106140469500000000 : Int) * 1 * (1185101979102966533 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G010082P03AtanMagnitude) = N3.frac (106140469500000000) (1185101979102966533) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G010082P03AtanReduced = N3.frac (106140469500000000) (1185101979102966533) := rfl
  have hInt14 : (1185101979102966533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1185101979102966533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (106140469500000000 : Int) * 1185101979102966533 = (106140469500000000 : Int) * 1185101979102966533 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G010082P03AtanMagnitude) = q11EdgeS002G010082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G010082P03AtanIndex_exact : atIdx q11EdgeS002G010082P03AtanReduced = q11EdgeS002G010082P03AtanIndex := by
  have hBridge1 : q11EdgeS002G010082P03AtanReduced = N3.frac (106140469500000000) (1185101979102966533) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1185101979102966533 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1185101979102966532 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (106140469500000000 : Int) * 8 < (1 : Int) * 1185101979102966533 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 335978223102966532 rfl
  have hBridge13 : q11EdgeS002G010082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G010082P03AtanIndex]
theorem q11EdgeS002G010082P03AtanRatio_exact : (q11EdgeS002G010082P03AtanReduced - (q11EdgeS002G010082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G010082P03AtanReduced * ((q11EdgeS002G010082P03AtanIndex : Rat) / 4)) = q11EdgeS002G010082P03AtanRatio := by
  have hBridge1 : q11EdgeS002G010082P03AtanReduced = N3.frac (106140469500000000) (1185101979102966533) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G010082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G010082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G010082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G010082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1185101979102966533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1185101979102966533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((106140469500000000 : Int) * 1 - (0 : Int) * 1185101979102966533) * (1185101979102966533 : Int) = (106140469500000000 : Int) * 1185101979102966533 * 1 := rfl
  have hBridge16 : (q11EdgeS002G010082P03AtanReduced - ((q11EdgeS002G010082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (106140469500000000) (1185101979102966533) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1185101979102966533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (106140469500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1185101979102966533 * 1 := rfl
  have hBridge22 : (q11EdgeS002G010082P03AtanReduced * ((q11EdgeS002G010082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G010082P03AtanReduced * ((q11EdgeS002G010082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1185101979102966533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1185101979102966533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (106140469500000000 : Int) * 1 * (1185101979102966533 : Int) = (106140469500000000 : Int) * 1185101979102966533 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G010082P03AtanReduced - ((q11EdgeS002G010082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G010082P03AtanReduced * ((q11EdgeS002G010082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (106140469500000000) (1185101979102966533) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G010082P03AtanRatio = N3.frac (106140469500000000) (1185101979102966533) := rfl
  have hInt35 : (1185101979102966533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1185101979102966533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (106140469500000000 : Int) * 1185101979102966533 = (106140469500000000 : Int) * 1185101979102966533 := rfl
  have hBridge38 : ((q11EdgeS002G010082P03AtanReduced - ((q11EdgeS002G010082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G010082P03AtanReduced * ((q11EdgeS002G010082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G010082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G010082P03AtanDown_exact : rdn q11EdgeS002G010082P03AtanRatio = q11EdgeS002G010082P03AtanDown := by
  have hBridge1 : q11EdgeS002G010082P03AtanRatio = N3.frac (106140469500000000) (1185101979102966533) := rfl
  have hInt2 : 0 < (1185101979102966533 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (98474800017 : Int) * 1185101979102966533 ≤ (106140469500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 938338443381168939 rfl
  have hInt4 : (106140469500000000 : Int) * 1099511627776 < ((98474800017 : Int)+1) * 1185101979102966533 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 246763535721797593 rfl
  have hBridge5 : (rdn q11EdgeS002G010082P03AtanRatio) = N3.frac (98474800017) 1099511627776 := root129_rdn_cert (98474800017 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G010082P03AtanDown = N3.frac (98474800017) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (98474800017 : Int) * 1099511627776 = (98474800017 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G010082P03AtanRatio) = q11EdgeS002G010082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G010082P03AtanUp_exact : rup q11EdgeS002G010082P03AtanRatio = q11EdgeS002G010082P03AtanUp := by
  have hBridge1 : q11EdgeS002G010082P03AtanRatio = N3.frac (106140469500000000) (1185101979102966533) := rfl
  have hInt2 : 0 < (1185101979102966533 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((98474800018 : Int)-1) * 1185101979102966533 < (106140469500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 938338443381168938 rfl
  have hInt4 : (106140469500000000 : Int) * 1099511627776 ≤ (98474800018 : Int) * 1185101979102966533 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 246763535721797594 rfl
  have hBridge5 : (rup q11EdgeS002G010082P03AtanRatio) = N3.frac (98474800018) 1099511627776 := root129_rup_cert (98474800018 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G010082P03AtanUp = N3.frac (49237400009) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (98474800018 : Int) * 549755813888 = (49237400009 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G010082P03AtanRatio) = q11EdgeS002G010082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G010082P03AtanH0 : Rat := ((90138247251643836466960169457283250917783770990309275065485802178549221787277584436140610900108034109528452324023785405207 : Rat) / (35 * 2 ^ 400))
def q11EdgeS002G010082P03AtanH1 : Rat := ((74401788960064516197775707848872400167250961451894208150780947304406806806091166329915425368759131 : Rat) / (105 * 2 ^ 320))
def q11EdgeS002G010082P03AtanH2 : Rat := ((12297505658545358850680008182429784780656755879439609599868279120808556887 : Rat) / (35 * 2 ^ 240))
def q11EdgeS002G010082P03AtanH3 : Rat := ((1452443357287906764135535149410070360520444736181 : Rat) / (7 * 2 ^ 160))
def q11EdgeS002G010082P03AtanH4 : Rat := ((1200991676328675239360485 : Rat) / (9 * 2 ^ 80))
def q11EdgeS002G010082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G010082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G010082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G010082P03AtanP1 : Rat := ((9697286238388143200289 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G010082P03AtanP2 : Rat := ((94037360389232064073222249789494586769683521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G010082P03AtanP3 : Rat := ((911907200796846380333798923243537838118803869289310558404645737569 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G010082P03AtanP4 : Rat := ((8843025148974311617094933829630244186162517615306279067740135390350800118247334498957441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G010082P03AtanP5 : Rat := ((85753346082868851941537227662503981952814665774303814035646200409374759548389557325190897995066175483749900449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G010082P03AtanP6 : Rat := ((831574742865139903675623436767136343486387098140097374043715339227594254504194930401137568986684633243519641342556079936760018029761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G010082P03AtanH6_exact : hsum (-q11EdgeS002G010082P03AtanDown ^ 2) 6 0 = q11EdgeS002G010082P03AtanH6 := by
  have hBridge1 : q11EdgeS002G010082P03AtanDown = N3.frac (98474800017) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (98474800017 : Int) * (98474800017 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9697286238388143200289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G010082P03AtanDown * q11EdgeS002G010082P03AtanDown) = N3.frac (9697286238388143200289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P03AtanDown ^ 2) = (q11EdgeS002G010082P03AtanDown * q11EdgeS002G010082P03AtanDown) := pow_two q11EdgeS002G010082P03AtanDown
  have hBridge8 : (q11EdgeS002G010082P03AtanDown ^ 2) = N3.frac (9697286238388143200289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P03AtanDown ^ 2)) = N3.frac (-9697286238388143200289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9697286238388143200289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G010082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G010082P03AtanH5_exact : hsum (-q11EdgeS002G010082P03AtanDown ^ 2) 5 1 = q11EdgeS002G010082P03AtanH5 := by
  have hBridge1 : q11EdgeS002G010082P03AtanDown = N3.frac (98474800017) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (98474800017 : Int) * (98474800017 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9697286238388143200289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G010082P03AtanDown * q11EdgeS002G010082P03AtanDown) = N3.frac (9697286238388143200289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P03AtanDown ^ 2) = (q11EdgeS002G010082P03AtanDown * q11EdgeS002G010082P03AtanDown) := pow_two q11EdgeS002G010082P03AtanDown
  have hBridge8 : (q11EdgeS002G010082P03AtanDown ^ 2) = N3.frac (9697286238388143200289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P03AtanDown ^ 2)) = N3.frac (-9697286238388143200289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9697286238388143200289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9697286238388143200289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G010082P03AtanDown ^ 2)) * q11EdgeS002G010082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G010082P03AtanDown ^ 2)) * q11EdgeS002G010082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G010082P03AtanDown ^ 2)) * q11EdgeS002G010082P03AtanH6)) = q11EdgeS002G010082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082P03AtanDown ^ 2) 5 0 q11EdgeS002G010082P03AtanH6 q11EdgeS002G010082P03AtanH5 q11EdgeS002G010082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1ba973d8d14a4bf0 : q11EdgeS002G010082P03AtanH4 = N3.frac (1200991676328675239360485) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G010082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P03AtanH4_exact : hsum (-q11EdgeS002G010082P03AtanDown ^ 2) 4 2 = q11EdgeS002G010082P03AtanH4 := by
  have hBridge1 : q11EdgeS002G010082P03AtanDown = N3.frac (98474800017) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (98474800017 : Int) * (98474800017 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9697286238388143200289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G010082P03AtanDown * q11EdgeS002G010082P03AtanDown) = N3.frac (9697286238388143200289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P03AtanDown ^ 2) = (q11EdgeS002G010082P03AtanDown * q11EdgeS002G010082P03AtanDown) := pow_two q11EdgeS002G010082P03AtanDown
  have hBridge8 : (q11EdgeS002G010082P03AtanDown ^ 2) = N3.frac (9697286238388143200289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P03AtanDown ^ 2)) = N3.frac (-9697286238388143200289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9697286238388143200289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P03AtanH4 = N3.frac (1200991676328675239360485) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1ba973d8d14a4bf0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-9697286238388143200289 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-881571476217103927299 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G010082P03AtanDown ^ 2)) * q11EdgeS002G010082P03AtanH5) = N3.frac (-881571476217103927299) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-881571476217103927299 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1200991676328675239360485 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G010082P03AtanDown ^ 2)) * q11EdgeS002G010082P03AtanH5)) = N3.frac (1200991676328675239360485) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1200991676328675239360485 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1200991676328675239360485 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G010082P03AtanDown ^ 2)) * q11EdgeS002G010082P03AtanH5)) = q11EdgeS002G010082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082P03AtanDown ^ 2) 4 1 q11EdgeS002G010082P03AtanH5 q11EdgeS002G010082P03AtanH4 q11EdgeS002G010082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f7d7e072fb106943 : q11EdgeS002G010082P03AtanH3 = N3.frac (1452443357287906764135535149410070360520444736181) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G010082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P03AtanH3_exact : hsum (-q11EdgeS002G010082P03AtanDown ^ 2) 3 3 = q11EdgeS002G010082P03AtanH3 := by
  have hBridge1 : q11EdgeS002G010082P03AtanDown = N3.frac (98474800017) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (98474800017 : Int) * (98474800017 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9697286238388143200289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G010082P03AtanDown * q11EdgeS002G010082P03AtanDown) = N3.frac (9697286238388143200289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P03AtanDown ^ 2) = (q11EdgeS002G010082P03AtanDown * q11EdgeS002G010082P03AtanDown) := pow_two q11EdgeS002G010082P03AtanDown
  have hBridge8 : (q11EdgeS002G010082P03AtanDown ^ 2) = N3.frac (9697286238388143200289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P03AtanDown ^ 2)) = N3.frac (-9697286238388143200289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9697286238388143200289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P03AtanH3 = N3.frac (1452443357287906764135535149410070360520444736181) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f7d7e072fb106943
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082P03AtanH4 = N3.frac (1200991676328675239360485) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1ba973d8d14a4bf0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-9697286238388143200289 : Int) * (1200991676328675239360485 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-1294040006142307724021383329458951305069686685 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082P03AtanDown ^ 2)) * q11EdgeS002G010082P03AtanH4) = N3.frac (-1294040006142307724021383329458951305069686685) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-1294040006142307724021383329458951305069686685 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1452443357287906764135535149410070360520444736181 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G010082P03AtanDown ^ 2)) * q11EdgeS002G010082P03AtanH4)) = N3.frac (1452443357287906764135535149410070360520444736181) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1452443357287906764135535149410070360520444736181 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1452443357287906764135535149410070360520444736181 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G010082P03AtanDown ^ 2)) * q11EdgeS002G010082P03AtanH4)) = q11EdgeS002G010082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082P03AtanDown ^ 2) 3 2 q11EdgeS002G010082P03AtanH4 q11EdgeS002G010082P03AtanH3 q11EdgeS002G010082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5dd275c3d2a168e2 : q11EdgeS002G010082P03AtanH2 = N3.frac (12297505658545358850680008182429784780656755879439609599868279120808556887) (((35 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G010082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P03AtanH2_exact : hsum (-q11EdgeS002G010082P03AtanDown ^ 2) 2 4 = q11EdgeS002G010082P03AtanH2 := by
  have hBridge1 : q11EdgeS002G010082P03AtanDown = N3.frac (98474800017) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (98474800017 : Int) * (98474800017 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9697286238388143200289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G010082P03AtanDown * q11EdgeS002G010082P03AtanDown) = N3.frac (9697286238388143200289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P03AtanDown ^ 2) = (q11EdgeS002G010082P03AtanDown * q11EdgeS002G010082P03AtanDown) := pow_two q11EdgeS002G010082P03AtanDown
  have hBridge8 : (q11EdgeS002G010082P03AtanDown ^ 2) = N3.frac (9697286238388143200289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P03AtanDown ^ 2)) = N3.frac (-9697286238388143200289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9697286238388143200289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P03AtanH2 = N3.frac (12297505658545358850680008182429784780656755879439609599868279120808556887) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5dd275c3d2a168e2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082P03AtanH3 = N3.frac (1452443357287906764135535149410070360520444736181) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f7d7e072fb106943
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-9697286238388143200289 : Int) * (1452443357287906764135535149410070360520444736181 : Int) * (((7 * 2 ^ 240 : Nat) : Int) : Int) = (-14084758980666291280614864554128966027126279737944621396592857647956309 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082P03AtanDown ^ 2)) * q11EdgeS002G010082P03AtanH3) = N3.frac (-14084758980666291280614864554128966027126279737944621396592857647956309) (((7 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 240 : Nat) : Int) + (-14084758980666291280614864554128966027126279737944621396592857647956309 : Int) * 5) * (((35 * 2 ^ 240 : Nat) : Int) : Int) = (12297505658545358850680008182429784780656755879439609599868279120808556887 : Int) * 5 * ((7 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G010082P03AtanDown ^ 2)) * q11EdgeS002G010082P03AtanH3)) = N3.frac (12297505658545358850680008182429784780656755879439609599868279120808556887) (((35 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (12297505658545358850680008182429784780656755879439609599868279120808556887 : Int) * ((35 * 2 ^ 240 : Nat) : Int) = (12297505658545358850680008182429784780656755879439609599868279120808556887 : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G010082P03AtanDown ^ 2)) * q11EdgeS002G010082P03AtanH3)) = q11EdgeS002G010082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082P03AtanDown ^ 2) 2 3 q11EdgeS002G010082P03AtanH3 q11EdgeS002G010082P03AtanH2 q11EdgeS002G010082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_09aa68f1a4bbc5fe : q11EdgeS002G010082P03AtanH1 = N3.frac (74401788960064516197775707848872400167250961451894208150780947304406806806091166329915425368759131) (((105 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G010082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P03AtanH1_exact : hsum (-q11EdgeS002G010082P03AtanDown ^ 2) 1 5 = q11EdgeS002G010082P03AtanH1 := by
  have hBridge1 : q11EdgeS002G010082P03AtanDown = N3.frac (98474800017) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (98474800017 : Int) * (98474800017 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9697286238388143200289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G010082P03AtanDown * q11EdgeS002G010082P03AtanDown) = N3.frac (9697286238388143200289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P03AtanDown ^ 2) = (q11EdgeS002G010082P03AtanDown * q11EdgeS002G010082P03AtanDown) := pow_two q11EdgeS002G010082P03AtanDown
  have hBridge8 : (q11EdgeS002G010082P03AtanDown ^ 2) = N3.frac (9697286238388143200289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P03AtanDown ^ 2)) = N3.frac (-9697286238388143200289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9697286238388143200289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P03AtanH1 = N3.frac (74401788960064516197775707848872400167250961451894208150780947304406806806091166329915425368759131) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_09aa68f1a4bbc5fe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082P03AtanH2 = N3.frac (12297505658545358850680008182429784780656755879439609599868279120808556887) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5dd275c3d2a168e2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-9697286238388143200289 : Int) * (12297505658545358850680008182429784780656755879439609599868279120808556887 : Int) * (((35 * 2 ^ 320 : Nat) : Int) : Int) = (-119252432389112228683350622353974614614565610196212932455169656456961198743750973629415891340343 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082P03AtanDown ^ 2)) * q11EdgeS002G010082P03AtanH2) = N3.frac (-119252432389112228683350622353974614614565610196212932455169656456961198743750973629415891340343) (((35 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 320 : Nat) : Int) + (-119252432389112228683350622353974614614565610196212932455169656456961198743750973629415891340343 : Int) * 3) * (((105 * 2 ^ 320 : Nat) : Int) : Int) = (74401788960064516197775707848872400167250961451894208150780947304406806806091166329915425368759131 : Int) * 3 * ((35 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G010082P03AtanDown ^ 2)) * q11EdgeS002G010082P03AtanH2)) = N3.frac (74401788960064516197775707848872400167250961451894208150780947304406806806091166329915425368759131) (((105 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (74401788960064516197775707848872400167250961451894208150780947304406806806091166329915425368759131 : Int) * ((105 * 2 ^ 320 : Nat) : Int) = (74401788960064516197775707848872400167250961451894208150780947304406806806091166329915425368759131 : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G010082P03AtanDown ^ 2)) * q11EdgeS002G010082P03AtanH2)) = q11EdgeS002G010082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082P03AtanDown ^ 2) 1 4 q11EdgeS002G010082P03AtanH2 q11EdgeS002G010082P03AtanH1 q11EdgeS002G010082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4c90c783c55f4608 : q11EdgeS002G010082P03AtanH0 = N3.frac (90138247251643836466960169457283250917783770990309275065485802178549221787277584436140610900108034109528452324023785405207) (((35 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G010082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P03AtanH0_exact : hsum (-q11EdgeS002G010082P03AtanDown ^ 2) 0 6 = q11EdgeS002G010082P03AtanH0 := by
  have hBridge1 : q11EdgeS002G010082P03AtanDown = N3.frac (98474800017) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (98474800017 : Int) * (98474800017 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9697286238388143200289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G010082P03AtanDown * q11EdgeS002G010082P03AtanDown) = N3.frac (9697286238388143200289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P03AtanDown ^ 2) = (q11EdgeS002G010082P03AtanDown * q11EdgeS002G010082P03AtanDown) := pow_two q11EdgeS002G010082P03AtanDown
  have hBridge8 : (q11EdgeS002G010082P03AtanDown ^ 2) = N3.frac (9697286238388143200289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P03AtanDown ^ 2)) = N3.frac (-9697286238388143200289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9697286238388143200289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P03AtanH0 = N3.frac (90138247251643836466960169457283250917783770990309275065485802178549221787277584436140610900108034109528452324023785405207) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4c90c783c55f4608
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082P03AtanH1 = N3.frac (74401788960064516197775707848872400167250961451894208150780947304406806806091166329915425368759131) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_09aa68f1a4bbc5fe
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-9697286238388143200289 : Int) * (74401788960064516197775707848872400167250961451894208150780947304406806806091166329915425368759131 : Int) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (-240498481397964170997001562822164683755931758713547883587275300373444983311857375896976464696789990728158695022376862953 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082P03AtanDown ^ 2)) * q11EdgeS002G010082P03AtanH1) = N3.frac (-240498481397964170997001562822164683755931758713547883587275300373444983311857375896976464696789990728158695022376862953) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 400 : Nat) : Int) + (-240498481397964170997001562822164683755931758713547883587275300373444983311857375896976464696789990728158695022376862953 : Int) * 1) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (90138247251643836466960169457283250917783770990309275065485802178549221787277584436140610900108034109528452324023785405207 : Int) * 1 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G010082P03AtanDown ^ 2)) * q11EdgeS002G010082P03AtanH1)) = N3.frac (90138247251643836466960169457283250917783770990309275065485802178549221787277584436140610900108034109528452324023785405207) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (90138247251643836466960169457283250917783770990309275065485802178549221787277584436140610900108034109528452324023785405207 : Int) * ((35 * 2 ^ 400 : Nat) : Int) = (90138247251643836466960169457283250917783770990309275065485802178549221787277584436140610900108034109528452324023785405207 : Int) * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G010082P03AtanDown ^ 2)) * q11EdgeS002G010082P03AtanH1)) = q11EdgeS002G010082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082P03AtanDown ^ 2) 0 5 q11EdgeS002G010082P03AtanH1 q11EdgeS002G010082P03AtanH0 q11EdgeS002G010082P03AtanH1_exact hBridge33
theorem q11EdgeS002G010082P03AtanP0_exact : (q11EdgeS002G010082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G010082P03AtanP0 := by
  have hBridge1 : q11EdgeS002G010082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G010082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_adb5504fa5b22663 : q11EdgeS002G010082P03AtanP1 = N3.frac (9697286238388143200289) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G010082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P03AtanP1_exact : (q11EdgeS002G010082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G010082P03AtanP1 := by
  have hBridge1 : q11EdgeS002G010082P03AtanP1 = N3.frac (9697286238388143200289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_adb5504fa5b22663
  have hBridge2 : q11EdgeS002G010082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G010082P03AtanDown = N3.frac (98474800017) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (98474800017 : Int) * (98474800017 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9697286238388143200289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G010082P03AtanDown * q11EdgeS002G010082P03AtanDown) = N3.frac (9697286238388143200289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P03AtanDown ^ 2) = (q11EdgeS002G010082P03AtanDown * q11EdgeS002G010082P03AtanDown) := pow_two q11EdgeS002G010082P03AtanDown
  have hBridge10 : (q11EdgeS002G010082P03AtanDown ^ 2) = N3.frac (9697286238388143200289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9697286238388143200289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9697286238388143200289 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P03AtanP0 * (q11EdgeS002G010082P03AtanDown ^ 2)) = N3.frac (9697286238388143200289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9697286238388143200289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9697286238388143200289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082P03AtanP0 * (q11EdgeS002G010082P03AtanDown ^ 2)) = q11EdgeS002G010082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P03AtanDown ^ 2) 0 q11EdgeS002G010082P03AtanP0 q11EdgeS002G010082P03AtanP1 q11EdgeS002G010082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_72a389ddfee8c8c5 : q11EdgeS002G010082P03AtanP2 = N3.frac (94037360389232064073222249789494586769683521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G010082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P03AtanP2_exact : (q11EdgeS002G010082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G010082P03AtanP2 := by
  have hBridge1 : q11EdgeS002G010082P03AtanP2 = N3.frac (94037360389232064073222249789494586769683521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_72a389ddfee8c8c5
  have hBridge2 : q11EdgeS002G010082P03AtanP1 = N3.frac (9697286238388143200289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_adb5504fa5b22663
  have hBridge3 : q11EdgeS002G010082P03AtanDown = N3.frac (98474800017) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (98474800017 : Int) * (98474800017 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9697286238388143200289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G010082P03AtanDown * q11EdgeS002G010082P03AtanDown) = N3.frac (9697286238388143200289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P03AtanDown ^ 2) = (q11EdgeS002G010082P03AtanDown * q11EdgeS002G010082P03AtanDown) := pow_two q11EdgeS002G010082P03AtanDown
  have hBridge10 : (q11EdgeS002G010082P03AtanDown ^ 2) = N3.frac (9697286238388143200289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9697286238388143200289 : Int) * (9697286238388143200289 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (94037360389232064073222249789494586769683521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P03AtanP1 * (q11EdgeS002G010082P03AtanDown ^ 2)) = N3.frac (94037360389232064073222249789494586769683521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (94037360389232064073222249789494586769683521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (94037360389232064073222249789494586769683521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082P03AtanP1 * (q11EdgeS002G010082P03AtanDown ^ 2)) = q11EdgeS002G010082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P03AtanDown ^ 2) 1 q11EdgeS002G010082P03AtanP1 q11EdgeS002G010082P03AtanP2 q11EdgeS002G010082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bc6c74b7c48b358e : q11EdgeS002G010082P03AtanP3 = N3.frac (911907200796846380333798923243537838118803869289310558404645737569) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G010082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P03AtanP3_exact : (q11EdgeS002G010082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G010082P03AtanP3 := by
  have hBridge1 : q11EdgeS002G010082P03AtanP3 = N3.frac (911907200796846380333798923243537838118803869289310558404645737569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bc6c74b7c48b358e
  have hBridge2 : q11EdgeS002G010082P03AtanP2 = N3.frac (94037360389232064073222249789494586769683521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_72a389ddfee8c8c5
  have hBridge3 : q11EdgeS002G010082P03AtanDown = N3.frac (98474800017) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (98474800017 : Int) * (98474800017 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9697286238388143200289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G010082P03AtanDown * q11EdgeS002G010082P03AtanDown) = N3.frac (9697286238388143200289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P03AtanDown ^ 2) = (q11EdgeS002G010082P03AtanDown * q11EdgeS002G010082P03AtanDown) := pow_two q11EdgeS002G010082P03AtanDown
  have hBridge10 : (q11EdgeS002G010082P03AtanDown ^ 2) = N3.frac (9697286238388143200289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (94037360389232064073222249789494586769683521 : Int) * (9697286238388143200289 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (911907200796846380333798923243537838118803869289310558404645737569 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P03AtanP2 * (q11EdgeS002G010082P03AtanDown ^ 2)) = N3.frac (911907200796846380333798923243537838118803869289310558404645737569) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (911907200796846380333798923243537838118803869289310558404645737569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (911907200796846380333798923243537838118803869289310558404645737569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082P03AtanP2 * (q11EdgeS002G010082P03AtanDown ^ 2)) = q11EdgeS002G010082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P03AtanDown ^ 2) 2 q11EdgeS002G010082P03AtanP2 q11EdgeS002G010082P03AtanP3 q11EdgeS002G010082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c3f4ccb121ee065d : q11EdgeS002G010082P03AtanP4 = N3.frac (8843025148974311617094933829630244186162517615306279067740135390350800118247334498957441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G010082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P03AtanP4_exact : (q11EdgeS002G010082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G010082P03AtanP4 := by
  have hBridge1 : q11EdgeS002G010082P03AtanP4 = N3.frac (8843025148974311617094933829630244186162517615306279067740135390350800118247334498957441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c3f4ccb121ee065d
  have hBridge2 : q11EdgeS002G010082P03AtanP3 = N3.frac (911907200796846380333798923243537838118803869289310558404645737569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bc6c74b7c48b358e
  have hBridge3 : q11EdgeS002G010082P03AtanDown = N3.frac (98474800017) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (98474800017 : Int) * (98474800017 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9697286238388143200289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G010082P03AtanDown * q11EdgeS002G010082P03AtanDown) = N3.frac (9697286238388143200289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P03AtanDown ^ 2) = (q11EdgeS002G010082P03AtanDown * q11EdgeS002G010082P03AtanDown) := pow_two q11EdgeS002G010082P03AtanDown
  have hBridge10 : (q11EdgeS002G010082P03AtanDown ^ 2) = N3.frac (9697286238388143200289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (911907200796846380333798923243537838118803869289310558404645737569 : Int) * (9697286238388143200289 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (8843025148974311617094933829630244186162517615306279067740135390350800118247334498957441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P03AtanP3 * (q11EdgeS002G010082P03AtanDown ^ 2)) = N3.frac (8843025148974311617094933829630244186162517615306279067740135390350800118247334498957441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8843025148974311617094933829630244186162517615306279067740135390350800118247334498957441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (8843025148974311617094933829630244186162517615306279067740135390350800118247334498957441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082P03AtanP3 * (q11EdgeS002G010082P03AtanDown ^ 2)) = q11EdgeS002G010082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P03AtanDown ^ 2) 3 q11EdgeS002G010082P03AtanP3 q11EdgeS002G010082P03AtanP4 q11EdgeS002G010082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6fbbc87a5ca02f0d : q11EdgeS002G010082P03AtanP5 = N3.frac (85753346082868851941537227662503981952814665774303814035646200409374759548389557325190897995066175483749900449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G010082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P03AtanP5_exact : (q11EdgeS002G010082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G010082P03AtanP5 := by
  have hBridge1 : q11EdgeS002G010082P03AtanP5 = N3.frac (85753346082868851941537227662503981952814665774303814035646200409374759548389557325190897995066175483749900449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6fbbc87a5ca02f0d
  have hBridge2 : q11EdgeS002G010082P03AtanP4 = N3.frac (8843025148974311617094933829630244186162517615306279067740135390350800118247334498957441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c3f4ccb121ee065d
  have hBridge3 : q11EdgeS002G010082P03AtanDown = N3.frac (98474800017) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (98474800017 : Int) * (98474800017 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9697286238388143200289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G010082P03AtanDown * q11EdgeS002G010082P03AtanDown) = N3.frac (9697286238388143200289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P03AtanDown ^ 2) = (q11EdgeS002G010082P03AtanDown * q11EdgeS002G010082P03AtanDown) := pow_two q11EdgeS002G010082P03AtanDown
  have hBridge10 : (q11EdgeS002G010082P03AtanDown ^ 2) = N3.frac (9697286238388143200289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8843025148974311617094933829630244186162517615306279067740135390350800118247334498957441 : Int) * (9697286238388143200289 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (85753346082868851941537227662503981952814665774303814035646200409374759548389557325190897995066175483749900449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P03AtanP4 * (q11EdgeS002G010082P03AtanDown ^ 2)) = N3.frac (85753346082868851941537227662503981952814665774303814035646200409374759548389557325190897995066175483749900449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (85753346082868851941537227662503981952814665774303814035646200409374759548389557325190897995066175483749900449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (85753346082868851941537227662503981952814665774303814035646200409374759548389557325190897995066175483749900449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082P03AtanP4 * (q11EdgeS002G010082P03AtanDown ^ 2)) = q11EdgeS002G010082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P03AtanDown ^ 2) 4 q11EdgeS002G010082P03AtanP4 q11EdgeS002G010082P03AtanP5 q11EdgeS002G010082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_850403fb0cbd9d9e : q11EdgeS002G010082P03AtanP6 = N3.frac (831574742865139903675623436767136343486387098140097374043715339227594254504194930401137568986684633243519641342556079936760018029761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G010082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P03AtanP6_exact : (q11EdgeS002G010082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G010082P03AtanP6 := by
  have hBridge1 : q11EdgeS002G010082P03AtanP6 = N3.frac (831574742865139903675623436767136343486387098140097374043715339227594254504194930401137568986684633243519641342556079936760018029761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_850403fb0cbd9d9e
  have hBridge2 : q11EdgeS002G010082P03AtanP5 = N3.frac (85753346082868851941537227662503981952814665774303814035646200409374759548389557325190897995066175483749900449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6fbbc87a5ca02f0d
  have hBridge3 : q11EdgeS002G010082P03AtanDown = N3.frac (98474800017) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (98474800017 : Int) * (98474800017 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9697286238388143200289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G010082P03AtanDown * q11EdgeS002G010082P03AtanDown) = N3.frac (9697286238388143200289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P03AtanDown ^ 2) = (q11EdgeS002G010082P03AtanDown * q11EdgeS002G010082P03AtanDown) := pow_two q11EdgeS002G010082P03AtanDown
  have hBridge10 : (q11EdgeS002G010082P03AtanDown ^ 2) = N3.frac (9697286238388143200289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (85753346082868851941537227662503981952814665774303814035646200409374759548389557325190897995066175483749900449 : Int) * (9697286238388143200289 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (831574742865139903675623436767136343486387098140097374043715339227594254504194930401137568986684633243519641342556079936760018029761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P03AtanP5 * (q11EdgeS002G010082P03AtanDown ^ 2)) = N3.frac (831574742865139903675623436767136343486387098140097374043715339227594254504194930401137568986684633243519641342556079936760018029761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (831574742865139903675623436767136343486387098140097374043715339227594254504194930401137568986684633243519641342556079936760018029761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (831574742865139903675623436767136343486387098140097374043715339227594254504194930401137568986684633243519641342556079936760018029761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082P03AtanP5 * (q11EdgeS002G010082P03AtanDown ^ 2)) = q11EdgeS002G010082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P03AtanDown ^ 2) 5 q11EdgeS002G010082P03AtanP5 q11EdgeS002G010082P03AtanP6 q11EdgeS002G010082P03AtanP5_exact hBridge19
def q11EdgeS002G010082P03AtanSeries : QI := ⟨((139500968210193712599786090293179233963768260915113711606495914576079343677590193766605624757541782673465964945663618490767907846454688443822985651467577405677 : Rat) / (455 * 2 ^ 520)), ((139500968211619840431135065057930923559606292523978905382712060102629310414244965793930840430504640558258522644282954925500117244147553866371829963299990851347 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS002G010082P03AtanShifted : QI := ⟨((139500968210193712599786090293179233963768260915113711606495914576079343677590193766605624757541782673465964945663618490767907846454688443822985651467577405677 : Rat) / (455 * 2 ^ 520)), ((139500968211619840431135065057930923559606292523978905382712060102629310414244965793930840430504640558258522644282954925500117244147553866371829963299990851347 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS002G010082P03AtanPositive : QI := ⟨((44129882671793846378085778762083481122283038989585515531048417998722415561801934596217389097027559257171581278558448931302637715027247069381016679570319887107046769253999993 : Rat) / (8678436279296875 * 2 ^ 520)), ((44129882671821047607928111260693982567035349623584773163511112704312911179474682670026989374815295990495288273375643698129627536497520562166776997814912384513182384739785351 : Rat) / (8678436279296875 * 2 ^ 520))⟩
def q11EdgeS002G010082P03AtanValue : QI := ⟨((1628896068299 : Rat) / 1099511627776), ((1628896068301 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6763557e828aaa25 : q11EdgeS002G010082P03AtanSeries.lo = N3.frac (139500968210193712599786090293179233963768260915113711606495914576079343677590193766605624757541782673465964945663618490767907846454688443822985651467577405677) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G010082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7835a554d45854b6 : q11EdgeS002G010082P03AtanSeries.hi = N3.frac (139500968211619840431135065057930923559606292523978905382712060102629310414244965793930840430504640558258522644282954925500117244147553866371829963299990851347) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G010082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P03AtanSeries_exact : atser q11EdgeS002G010082P03AtanRatio = q11EdgeS002G010082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G010082P03AtanRatio q11EdgeS002G010082P03AtanDown q11EdgeS002G010082P03AtanUp q11EdgeS002G010082P03AtanH0 q11EdgeS002G010082P03AtanP6 q11EdgeS002G010082P03AtanSeries
    q11EdgeS002G010082P03AtanDown_exact q11EdgeS002G010082P03AtanUp_exact q11EdgeS002G010082P03AtanH0_exact q11EdgeS002G010082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P03AtanDown = N3.frac (98474800017) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G010082P03AtanUp = N3.frac (49237400009) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G010082P03AtanH0 = N3.frac (90138247251643836466960169457283250917783770990309275065485802178549221787277584436140610900108034109528452324023785405207) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4c90c783c55f4608
  have hBridge7 : q11EdgeS002G010082P03AtanP6 = N3.frac (831574742865139903675623436767136343486387098140097374043715339227594254504194930401137568986684633243519641342556079936760018029761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_850403fb0cbd9d9e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (98474800017 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98474800017 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G010082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (98474800017 : Int) * (90138247251643836466960169457283250917783770990309275065485802178549221787277584436140610900108034109528452324023785405207 : Int) * (((35 * 2 ^ 440 : Nat) : Int) : Int) = (8876345871988526670594554515210399558252388557118831907053958948485457542693139442215778365680349022630829016779761152529082635488519 : Int) * 1099511627776 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G010082P03AtanDown * q11EdgeS002G010082P03AtanH0) = N3.frac (8876345871988526670594554515210399558252388557118831907053958948485457542693139442215778365680349022630829016779761152529082635488519) (((35 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (98474800017 : Int) * (831574742865139903675623436767136343486387098140097374043715339227594254504194930401137568986684633243519641342556079936760018029761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (81889156502832849615183661173441996422594590051195041557861714646112659460318797258837255695269310594502586742419775363379908782402028829305937 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G010082P03AtanDown * q11EdgeS002G010082P03AtanP6) = N3.frac (81889156502832849615183661173441996422594590051195041557861714646112659460318797258837255695269310594502586742419775363379908782402028829305937) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (81889156502832849615183661173441996422594590051195041557861714646112659460318797258837255695269310594502586742419775363379908782402028829305937 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (81889156502832849615183661173441996422594590051195041557861714646112659460318797258837255695269310594502586742419775363379908782402028829305937 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G010082P03AtanDown * q11EdgeS002G010082P03AtanP6) / (13 : Rat)) = N3.frac (81889156502832849615183661173441996422594590051195041557861714646112659460318797258837255695269310594502586742419775363379908782402028829305937) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : ((8876345871988526670594554515210399558252388557118831907053958948485457542693139442215778365680349022630829016779761152529082635488519 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (81889156502832849615183661173441996422594590051195041557861714646112659460318797258837255695269310594502586742419775363379908782402028829305937 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (139500968210193712599786090293179233963768260915113711606495914576079343677590193766605624757541782673465964945663618490767907846454688443822985651467577405677 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G010082P03AtanDown * q11EdgeS002G010082P03AtanH0) - ((q11EdgeS002G010082P03AtanDown * q11EdgeS002G010082P03AtanP6) / (13 : Rat))) = N3.frac (139500968210193712599786090293179233963768260915113711606495914576079343677590193766605624757541782673465964945663618490767907846454688443822985651467577405677) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt37 : ((8876345871988526670594554515210399558252388557118831907053958948485457542693139442215778365680349022630829016779761152529082635488519 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (81889156502832849615183661173441996422594590051195041557861714646112659460318797258837255695269310594502586742419775363379908782402028829305937 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (139500968210199444840741288592652296820050401854863293227799498228988393997615421652767847073349901281364633797405233671839877230730125037437753793485628821267 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G010082P03AtanDown * q11EdgeS002G010082P03AtanH0) + ((q11EdgeS002G010082P03AtanDown * q11EdgeS002G010082P03AtanP6) / (13 : Rat))) = N3.frac (139500968210199444840741288592652296820050401854863293227799498228988393997615421652767847073349901281364633797405233671839877230730125037437753793485628821267) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((49237400009 : Int) * 1099511627776 - (98474800017 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G010082P03AtanUp - q11EdgeS002G010082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt47 : ((139500968210199444840741288592652296820050401854863293227799498228988393997615421652767847073349901281364633797405233671839877230730125037437753793485628821267 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 520 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (139500968211619840431135065057930923559606292523978905382712060102629310414244965793930840430504640558258522644282954925500117244147553866371829963299990851347 : Int) * ((455 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G010082P03AtanDown * q11EdgeS002G010082P03AtanH0) + ((q11EdgeS002G010082P03AtanDown * q11EdgeS002G010082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G010082P03AtanUp - q11EdgeS002G010082P03AtanDown)) = N3.frac (139500968211619840431135065057930923559606292523978905382712060102629310414244965793930840430504640558258522644282954925500117244147553866371829963299990851347) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G010082P03AtanSeries.lo = N3.frac (139500968210193712599786090293179233963768260915113711606495914576079343677590193766605624757541782673465964945663618490767907846454688443822985651467577405677) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6763557e828aaa25
  have hBridge52 : q11EdgeS002G010082P03AtanSeries.hi = N3.frac (139500968211619840431135065057930923559606292523978905382712060102629310414244965793930840430504640558258522644282954925500117244147553866371829963299990851347) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7835a554d45854b6
  have hInt53 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt54 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (139500968210193712599786090293179233963768260915113711606495914576079343677590193766605624757541782673465964945663618490767907846454688443822985651467577405677 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (139500968210193712599786090293179233963768260915113711606495914576079343677590193766605624757541782673465964945663618490767907846454688443822985651467577405677 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G010082P03AtanDown * q11EdgeS002G010082P03AtanH0) - ((q11EdgeS002G010082P03AtanDown * q11EdgeS002G010082P03AtanP6) / (13 : Rat))) = q11EdgeS002G010082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt58 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (139500968211619840431135065057930923559606292523978905382712060102629310414244965793930840430504640558258522644282954925500117244147553866371829963299990851347 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (139500968211619840431135065057930923559606292523978905382712060102629310414244965793930840430504640558258522644282954925500117244147553866371829963299990851347 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G010082P03AtanDown * q11EdgeS002G010082P03AtanH0) + ((q11EdgeS002G010082P03AtanDown * q11EdgeS002G010082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G010082P03AtanUp - q11EdgeS002G010082P03AtanDown)) = q11EdgeS002G010082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d1c73ffff82f12e9 : q11EdgeS002G010082P03AtanShifted.lo = N3.frac (139500968210193712599786090293179233963768260915113711606495914576079343677590193766605624757541782673465964945663618490767907846454688443822985651467577405677) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G010082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_64f6d3d3dcbe4dfa : q11EdgeS002G010082P03AtanShifted.hi = N3.frac (139500968211619840431135065057930923559606292523978905382712060102629310414244965793930840430504640558258522644282954925500117244147553866371829963299990851347) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G010082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P03AtanShifted_exact : atanS q11EdgeS002G010082P03AtanReduced = q11EdgeS002G010082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G010082P03AtanReduced q11EdgeS002G010082P03AtanRatio q11EdgeS002G010082P03AtanIndex q11EdgeS002G010082P03AtanSeries q11EdgeS002G010082P03AtanShifted
    q11EdgeS002G010082P03AtanIndex_exact q11EdgeS002G010082P03AtanRatio_exact q11EdgeS002G010082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P03AtanSeries.lo = N3.frac (139500968210193712599786090293179233963768260915113711606495914576079343677590193766605624757541782673465964945663618490767907846454688443822985651467577405677) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6763557e828aaa25
  have hBridge5 : q11EdgeS002G010082P03AtanSeries.hi = N3.frac (139500968211619840431135065057930923559606292523978905382712060102629310414244965793930840430504640558258522644282954925500117244147553866371829963299990851347) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7835a554d45854b6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt8 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt9 : ((0 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (139500968210193712599786090293179233963768260915113711606495914576079343677590193766605624757541782673465964945663618490767907846454688443822985651467577405677 : Int) * 1) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (139500968210193712599786090293179233963768260915113711606495914576079343677590193766605624757541782673465964945663618490767907846454688443822985651467577405677 : Int) * 1 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G010082P03AtanSeries.lo) = N3.frac (139500968210193712599786090293179233963768260915113711606495914576079343677590193766605624757541782673465964945663618490767907846454688443822985651467577405677) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt13 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt14 : ((0 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (139500968211619840431135065057930923559606292523978905382712060102629310414244965793930840430504640558258522644282954925500117244147553866371829963299990851347 : Int) * 1) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (139500968211619840431135065057930923559606292523978905382712060102629310414244965793930840430504640558258522644282954925500117244147553866371829963299990851347 : Int) * 1 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G010082P03AtanSeries.hi) = N3.frac (139500968211619840431135065057930923559606292523978905382712060102629310414244965793930840430504640558258522644282954925500117244147553866371829963299990851347) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G010082P03AtanShifted.lo = N3.frac (139500968210193712599786090293179233963768260915113711606495914576079343677590193766605624757541782673465964945663618490767907846454688443822985651467577405677) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d1c73ffff82f12e9
  have hBridge17 : q11EdgeS002G010082P03AtanShifted.hi = N3.frac (139500968211619840431135065057930923559606292523978905382712060102629310414244965793930840430504640558258522644282954925500117244147553866371829963299990851347) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_64f6d3d3dcbe4dfa
  have hInt18 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt19 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt20 : (139500968210193712599786090293179233963768260915113711606495914576079343677590193766605624757541782673465964945663618490767907846454688443822985651467577405677 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (139500968210193712599786090293179233963768260915113711606495914576079343677590193766605624757541782673465964945663618490767907846454688443822985651467577405677 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G010082P03AtanSeries.lo) = q11EdgeS002G010082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt23 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt24 : (139500968211619840431135065057930923559606292523978905382712060102629310414244965793930840430504640558258522644282954925500117244147553866371829963299990851347 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (139500968211619840431135065057930923559606292523978905382712060102629310414244965793930840430504640558258522644282954925500117244147553866371829963299990851347 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G010082P03AtanSeries.hi) = q11EdgeS002G010082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G010082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_651d227d11ee46f7 : q11EdgeS002G010082P03AtanPositive.lo = N3.frac (44129882671793846378085778762083481122283038989585515531048417998722415561801934596217389097027559257171581278558448931302637715027247069381016679570319887107046769253999993) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G010082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2ab75f67f1108d62 : q11EdgeS002G010082P03AtanPositive.hi = N3.frac (44129882671821047607928111260693982567035349623584773163511112704312911179474682670026989374815295990495288273375643698129627536497520562166776997814912384513182384739785351) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G010082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P03AtanPositive_exact : atanP q11EdgeS002G010082P03AtanMagnitude = q11EdgeS002G010082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G010082P03AtanMagnitude q11EdgeS002G010082P03AtanReduced q11EdgeS002G010082P03AtanShifted q11EdgeS002G010082P03AtanPositive
    q11EdgeS002G010082P03AtanReduced_exact q11EdgeS002G010082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P03AtanMagnitude = N3.frac (1185101979102966533) (106140469500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (106140469500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106140469499999999 rfl
  have hInt7 : (1 : Int) * 106140469500000000 < (1185101979102966533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078961509602966532 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G010082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G010082P03AtanShifted.lo = N3.frac (139500968210193712599786090293179233963768260915113711606495914576079343677590193766605624757541782673465964945663618490767907846454688443822985651467577405677) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d1c73ffff82f12e9
  have hBridge24 : q11EdgeS002G010082P03AtanShifted.hi = N3.frac (139500968211619840431135065057930923559606292523978905382712060102629310414244965793930840430504640558258522644282954925500117244147553866371829963299990851347) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_64f6d3d3dcbe4dfa
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((455 * 2 ^ 520 : Nat) : Int) - (139500968211619840431135065057930923559606292523978905382712060102629310414244965793930840430504640558258522644282954925500117244147553866371829963299990851347 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (44129882671793846378085778762083481122283038989585515531048417998722415561801934596217389097027559257171581278558448931302637715027247069381016679570319887107046769253999993 : Int) * 100000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G010082P03AtanShifted.hi) = N3.frac (44129882671793846378085778762083481122283038989585515531048417998722415561801934596217389097027559257171581278558448931302637715027247069381016679570319887107046769253999993) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt42 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt43 : ((314159265358979323847 : Int) * ((455 * 2 ^ 520 : Nat) : Int) - (139500968210193712599786090293179233963768260915113711606495914576079343677590193766605624757541782673465964945663618490767907846454688443822985651467577405677 : Int) * 200000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (44129882671821047607928111260693982567035349623584773163511112704312911179474682670026989374815295990495288273375643698129627536497520562166776997814912384513182384739785351 : Int) * 200000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G010082P03AtanShifted.lo) = N3.frac (44129882671821047607928111260693982567035349623584773163511112704312911179474682670026989374815295990495288273375643698129627536497520562166776997814912384513182384739785351) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G010082P03AtanPositive.lo = N3.frac (44129882671793846378085778762083481122283038989585515531048417998722415561801934596217389097027559257171581278558448931302637715027247069381016679570319887107046769253999993) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_651d227d11ee46f7
  have hBridge46 : q11EdgeS002G010082P03AtanPositive.hi = N3.frac (44129882671821047607928111260693982567035349623584773163511112704312911179474682670026989374815295990495288273375643698129627536497520562166776997814912384513182384739785351) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2ab75f67f1108d62
  have hInt47 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (44129882671793846378085778762083481122283038989585515531048417998722415561801934596217389097027559257171581278558448931302637715027247069381016679570319887107046769253999993 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (44129882671793846378085778762083481122283038989585515531048417998722415561801934596217389097027559257171581278558448931302637715027247069381016679570319887107046769253999993 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G010082P03AtanShifted.hi) = q11EdgeS002G010082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt52 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt53 : (44129882671821047607928111260693982567035349623584773163511112704312911179474682670026989374815295990495288273375643698129627536497520562166776997814912384513182384739785351 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (44129882671821047607928111260693982567035349623584773163511112704312911179474682670026989374815295990495288273375643698129627536497520562166776997814912384513182384739785351 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G010082P03AtanShifted.lo) = q11EdgeS002G010082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G010082P03AtanValue_exact : atanI q11EdgeS002G010082P03AtanArgument = q11EdgeS002G010082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G010082P03AtanArgument q11EdgeS002G010082P03AtanMagnitude q11EdgeS002G010082P03AtanPositive q11EdgeS002G010082P03AtanValue
    q11EdgeS002G010082P03AtanMagnitude_exact q11EdgeS002G010082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P03AtanArgument = N3.frac (1185101979102966533) (106140469500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (106140469500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106140469499999999 rfl
  have hInt7 : (0 : Int) * 106140469500000000 ≤ (1185101979102966533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1185101979102966533 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G010082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G010082P03AtanPositive.lo = N3.frac (44129882671793846378085778762083481122283038989585515531048417998722415561801934596217389097027559257171581278558448931302637715027247069381016679570319887107046769253999993) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_651d227d11ee46f7
  have hBridge10 : q11EdgeS002G010082P03AtanPositive.hi = N3.frac (44129882671821047607928111260693982567035349623584773163511112704312911179474682670026989374815295990495288273375643698129627536497520562166776997814912384513182384739785351) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2ab75f67f1108d62
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1628896068299 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) ≤ (44129882671793846378085778762083481122283038989585515531048417998722415561801934596217389097027559257171581278558448931302637715027247069381016679570319887107046769253999993 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 26966763689232699300776882238799383605472082263512499109641757896857223607411225465510357011276149474480340455148090320444605370415380736034259352691590422627401502522605568 rfl
  have hInt13 : (44129882671793846378085778762083481122283038989585515531048417998722415561801934596217389097027559257171581278558448931302637715027247069381016679570319887107046769253999993 : Int) * 1099511627776 < ((1628896068299 : Int)+1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2821090842622191716343144002331768679699360355479390474656193552817593939871312983927400828889578355592728370412706325739271664152176340751030248371731177372598497477394431 rfl
  have hBridge14 : (rdn q11EdgeS002G010082P03AtanPositive.lo) = N3.frac (1628896068299) 1099511627776 := root129_rdn_cert (1628896068299 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt16 : ((1628896068301 : Int)-1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) < (44129882671821047607928111260693982567035349623584773163511112704312911179474682670026989374815295990495288273375643698129627536497520562166776997814912384513182384739785351 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 27086977658829921663514557724881029646018967889170004864486730309140193569690881942368791038808322246338285257559638849224769984624144006148657484445497175210893466849509375 rfl
  have hInt17 : (44129882671821047607928111260693982567035349623584773163511112704312911179474682670026989374815295990495288273375643698129627536497520562166776997814912384513182384739785351 : Int) * 1099511627776 ≤ (1628896068301 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2700876873024969353605468516250122639152474729821884719811221140534623977591656507068966801357405583734783568001157796959107049943413070636632116617824424789106533150490624 rfl
  have hBridge18 : (rup q11EdgeS002G010082P03AtanPositive.hi) = N3.frac (1628896068301) 1099511627776 := root129_rup_cert (1628896068301 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G010082P03AtanValue.lo = N3.frac (1628896068299) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G010082P03AtanValue.hi = N3.frac (1628896068301) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1628896068299 : Int) * 1099511627776 = (1628896068299 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G010082P03AtanPositive.lo) = q11EdgeS002G010082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1628896068301 : Int) * 1099511627776 = (1628896068301 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G010082P03AtanPositive.hi) = q11EdgeS002G010082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G010082P03 : EV := ⟨⟨((-569635152353 : Rat) / 1099511627776), ((-569635152347 : Rat) / 1099511627776)⟩, ⟨((1263265530315 : Rat) / 2199023255552), ((1263265530321 : Rat) / 2199023255552)⟩, ⟨((1628896068299 : Rat) / 1099511627776), ((1628896068301 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G010082P03AtU_exact : edge q11EdgeS002G010082P03U q11EdgeS002G010082Y = q11EdgeS002G010082P03 := by
  refine q11Edge082_exact q11EdgeS002G010082P03U q11EdgeS002G010082Y q11EdgeS002G010082P03LogArgument q11EdgeS002G010082P03AtanArgument q11EdgeS002G010082P03LogValue q11EdgeS002G010082P03AtanValue q11EdgeS002G010082P03
    q11EdgeS002G010082P03LogArgument_exact q11EdgeS002G010082P03AtanArgument_exact q11EdgeS002G010082P03LogValue_exact q11EdgeS002G010082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P03U = N3.frac (3555305937308899599) (2009667263533411250) := rfl
  have hBridge5 : q11EdgeS002G010082Y = N3.frac (254737126800000) (1607733810826729) := rfl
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
  have hInt17 : 0 < (2009667263533411250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2009667263533411249 rfl
  have hInt18 : (0 : Int) * 2009667263533411250 ≤ (3555305937308899599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3555305937308899599 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G010082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1607733810826729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1607733810826728 rfl
  have hInt22 : (0 : Int) * 1607733810826729 ≤ (254737126800000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 254737126800000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G010082P03LogValue.lo = N3.frac (1263265530315) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G010082P03LogValue.hi = N3.frac (1263265530321) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1263265530315 : Int) * (2199023255552 : Int) = (1263265530315 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P03LogValue.lo) = N3.frac (1263265530315) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1263265530321 : Int) * (2199023255552 : Int) = (1263265530321 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P03LogValue.hi) = N3.frac (1263265530321) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G010082P03AtanValue.lo = N3.frac (1628896068299) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G010082P03AtanValue.hi = N3.frac (1628896068301) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1263265530315 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-935757725237 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P03LogValue.lo) - (1 : Rat)) = N3.frac (-935757725237) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2009667263533411250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4419305048431521137699061760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3555305937308899599 : Int) * (-935757725237 : Int) * (4419305048431521137699061760000 : Int) = (-3326904996417776018155861479963 : Int) * 2009667263533411250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G010082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P03LogValue.lo) - (1 : Rat))) = N3.frac (-3326904996417776018155861479963) (4419305048431521137699061760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (13810328276348503555309568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (254737126800000 : Int) * (1628896068299 : Int) * (13810328276348503555309568 : Int) = (3241721127299248619634375 : Int) * 1607733810826729 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G010082Y * q11EdgeS002G010082P03AtanValue.lo) = N3.frac (3241721127299248619634375) (13810328276348503555309568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4419305048431521137699061760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (13810328276348503555309568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (4419305048431521137699061760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3326904996417776018155861479963 : Int) * 13810328276348503555309568 + (3241721127299248619634375 : Int) * 4419305048431521137699061760000) * (4419305048431521137699061760000 : Int) = (-2289554235682016459872861479963 : Int) * 4419305048431521137699061760000 * 13810328276348503555309568 := rfl
  have hBridge57 : ((q11EdgeS002G010082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082P03AtanValue.lo)) = N3.frac (-2289554235682016459872861479963) (4419305048431521137699061760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1263265530321 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-935757725231 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P03LogValue.hi) - (1 : Rat)) = N3.frac (-935757725231) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2009667263533411250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (4419305048431521137699061760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3555305937308899599 : Int) * (-935757725231 : Int) * (4419305048431521137699061760000 : Int) = (-3326904996396444182532008082369 : Int) * 2009667263533411250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G010082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P03LogValue.hi) - (1 : Rat))) = N3.frac (-3326904996396444182532008082369) (4419305048431521137699061760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (13810328276348503555309568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (254737126800000 : Int) * (1628896068301 : Int) * (13810328276348503555309568 : Int) = (3241721127303228887240625 : Int) * 1607733810826729 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G010082Y * q11EdgeS002G010082P03AtanValue.hi) = N3.frac (3241721127303228887240625) (13810328276348503555309568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (4419305048431521137699061760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (13810328276348503555309568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (4419305048431521137699061760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3326904996396444182532008082369 : Int) * 13810328276348503555309568 + (3241721127303228887240625 : Int) * 4419305048431521137699061760000) * (4419305048431521137699061760000 : Int) = (-2289554235659410938615008082369 : Int) * 4419305048431521137699061760000 * 13810328276348503555309568 := rfl
  have hBridge77 : ((q11EdgeS002G010082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082P03AtanValue.hi)) = N3.frac (-2289554235659410938615008082369) (4419305048431521137699061760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4419305048431521137699061760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-569635152353 : Int) * 4419305048431521137699061760000 ≤ (-2289554235682016459872861479963 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1502127635910025681669783027712 rfl
  have hInt80 : (-2289554235682016459872861479963 : Int) * 1099511627776 < ((-569635152353 : Int)+1) * 4419305048431521137699061760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2917177412521495456029278732287 rfl
  have hBridge81 : (rdn ((q11EdgeS002G010082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082P03AtanValue.lo))) = N3.frac (-569635152353) 1099511627776 := root129_rdn_cert (-569635152353 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (4419305048431521137699061760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-569635152347 : Int)-1) * 4419305048431521137699061760000 < (-2289554235659410938615008082369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4260635868699780205325536198655 rfl
  have hInt84 : (-2289554235659410938615008082369 : Int) * 1099511627776 ≤ (-569635152347 : Int) * 4419305048431521137699061760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 158669179731740932373525561344 rfl
  have hBridge85 : (rup ((q11EdgeS002G010082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082P03AtanValue.hi))) = N3.frac (-569635152347) 1099511627776 := root129_rup_cert (-569635152347 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G010082P03.g.lo = N3.frac (-569635152353) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-569635152353 : Int) * 1099511627776 = (-569635152353 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G010082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082P03AtanValue.lo))) = q11EdgeS002G010082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G010082P03.g.hi = N3.frac (-569635152347) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-569635152347 : Int) * 1099511627776 = (-569635152347 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G010082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082P03AtanValue.hi))) = q11EdgeS002G010082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G010082P03.l.lo = N3.frac (1263265530315) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1263265530315 : Int) * 2199023255552 = (1263265530315 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P03LogValue.lo) = q11EdgeS002G010082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G010082P03.l.hi = N3.frac (1263265530321) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1263265530321 : Int) * 2199023255552 = (1263265530321 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P03LogValue.hi) = q11EdgeS002G010082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G010082P03.a.lo = N3.frac (1628896068299) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1628896068299 : Int) * 1099511627776 = (1628896068299 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G010082P03AtanValue.lo = q11EdgeS002G010082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G010082P03.a.hi = N3.frac (1628896068301) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1628896068301 : Int) * 1099511627776 = (1628896068301 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G010082P03AtanValue.hi = q11EdgeS002G010082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G010082P03_exact : edge (q11EdgeS002G010082X - pinnedEdge 3) q11EdgeS002G010082Y = q11EdgeS002G010082P03 := by
  rw [q11EdgeS002G010082P03U_exact]
  exact q11EdgeS002G010082P03AtU_exact

end Li2Lean.P0.Q11Data
end
