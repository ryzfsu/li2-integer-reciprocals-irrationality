/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G014.Coordinates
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
def q11EdgeS003G014082P03U : Rat := ((88524169702621273791 : Rat) / 50704115450694951250)
def q11EdgeS003G014082P03LogArgument : Rat := ((8021151213287959954322413741687383511681 : Rat) / 2570907323637402479324726582239876562500)
def q11EdgeS003G014082P03AtanArgument : Rat := ((88524169702621273791 : Rat) / 13587589622500000000)
theorem q11EdgeS003G014082P03U_exact : q11EdgeS003G014082X - pinnedEdge 3 = q11EdgeS003G014082P03U := by
  have hBridge1 : q11EdgeS003G014082X = N3.frac (480856967437222473289) (202816461802779805000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (202816461802779805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50704115450694951250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((480856967437222473289 : Int) * 32 - (20 : Int) * 202816461802779805000) * (50704115450694951250 : Int) = (88524169702621273791 : Int) * 202816461802779805000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G014082X - pinnedEdge 3) = N3.frac (88524169702621273791) (50704115450694951250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G014082P03U = N3.frac (88524169702621273791) (50704115450694951250) := rfl
  have hInt9 : (50704115450694951250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50704115450694951250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (88524169702621273791 : Int) * 50704115450694951250 = (88524169702621273791 : Int) * 50704115450694951250 := rfl
  have hBridge12 : (q11EdgeS003G014082X - pinnedEdge 3) = q11EdgeS003G014082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G014082P03LogArgument_exact : q11EdgeS003G014082P03U ^ 2 + q11EdgeS003G014082Y ^ 2 = q11EdgeS003G014082P03LogArgument := by
  have hBridge1 : q11EdgeS003G014082P03U = N3.frac (88524169702621273791) (50704115450694951250) := rfl
  have hInt2 : (50704115450694951250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50704115450694951250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2570907323637402479324726582239876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88524169702621273791 : Int) * (88524169702621273791 : Int) * (2570907323637402479324726582239876562500 : Int) = (7836528621538490261816163741687383511681 : Int) * 50704115450694951250 * 50704115450694951250 := rfl
  have hBridge6 : (q11EdgeS003G014082P03U * q11EdgeS003G014082P03U) = N3.frac (7836528621538490261816163741687383511681) (2570907323637402479324726582239876562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P03U ^ 2) = (q11EdgeS003G014082P03U * q11EdgeS003G014082P03U) := pow_two q11EdgeS003G014082P03U
  have hBridge8 : (q11EdgeS003G014082P03U ^ 2) = N3.frac (7836528621538490261816163741687383511681) (2570907323637402479324726582239876562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082Y = N3.frac (10870071698000000) (40563292360555961) := rfl
  have hInt10 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1645380687127937586767825012633521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10870071698000000 : Int) * (10870071698000000 : Int) * (1645380687127937586767825012633521 : Int) = (118158458719660603204000000000000 : Int) * 40563292360555961 * 40563292360555961 := rfl
  have hBridge14 : (q11EdgeS003G014082Y * q11EdgeS003G014082Y) = N3.frac (118158458719660603204000000000000) (1645380687127937586767825012633521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G014082Y ^ 2) = (q11EdgeS003G014082Y * q11EdgeS003G014082Y) := pow_two q11EdgeS003G014082Y
  have hBridge16 : (q11EdgeS003G014082Y ^ 2) = N3.frac (118158458719660603204000000000000) (1645380687127937586767825012633521) := hBridge15.trans hBridge14
  have hInt17 : (2570907323637402479324726582239876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1645380687127937586767825012633521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2570907323637402479324726582239876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((7836528621538490261816163741687383511681 : Int) * 1645380687127937586767825012633521 + (118158458719660603204000000000000 : Int) * 2570907323637402479324726582239876562500) * (2570907323637402479324726582239876562500 : Int) = (8021151213287959954322413741687383511681 : Int) * 2570907323637402479324726582239876562500 * 1645380687127937586767825012633521 := rfl
  have hBridge21 : ((q11EdgeS003G014082P03U ^ 2) + (q11EdgeS003G014082Y ^ 2)) = N3.frac (8021151213287959954322413741687383511681) (2570907323637402479324726582239876562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G014082P03LogArgument = N3.frac (8021151213287959954322413741687383511681) (2570907323637402479324726582239876562500) := rfl
  have hInt23 : (2570907323637402479324726582239876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2570907323637402479324726582239876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8021151213287959954322413741687383511681 : Int) * 2570907323637402479324726582239876562500 = (8021151213287959954322413741687383511681 : Int) * 2570907323637402479324726582239876562500 := rfl
  have hBridge26 : ((q11EdgeS003G014082P03U ^ 2) + (q11EdgeS003G014082Y ^ 2)) = q11EdgeS003G014082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G014082P03AtanArgument_exact : q11EdgeS003G014082P03U / q11EdgeS003G014082Y = q11EdgeS003G014082P03AtanArgument := by
  have hBridge1 : q11EdgeS003G014082P03U = N3.frac (88524169702621273791) (50704115450694951250) := rfl
  have hBridge2 : q11EdgeS003G014082Y = N3.frac (10870071698000000) (40563292360555961) := rfl
  have hInt3 : (50704115450694951250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13587589622500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10870071698000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88524169702621273791 : Int) * 40563292360555961 * (13587589622500000000 : Int) = (88524169702621273791 : Int) * 50704115450694951250 * (10870071698000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G014082P03U / q11EdgeS003G014082Y) = N3.frac (88524169702621273791) (13587589622500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G014082P03AtanArgument = N3.frac (88524169702621273791) (13587589622500000000) := rfl
  have hInt10 : (13587589622500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (13587589622500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (88524169702621273791 : Int) * 13587589622500000000 = (88524169702621273791 : Int) * 13587589622500000000 := rfl
  have hBridge13 : (q11EdgeS003G014082P03U / q11EdgeS003G014082Y) = q11EdgeS003G014082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G014082P03LogK : Int := 2
def q11EdgeS003G014082P03LogDown : Rat := ((857610555043 : Rat) / 1099511627776)
def q11EdgeS003G014082P03LogUp : Rat := ((214402638761 : Rat) / 274877906944)
def q11EdgeS003G014082P03LogY : Rat := ((-241901072733 : Rat) / 1957122182819)
theorem q11EdgeS003G014082P03LogK_exact : logRed q11EdgeS003G014082P03LogArgument = q11EdgeS003G014082P03LogK := by
  have hBridge1 : q11EdgeS003G014082P03LogArgument = N3.frac (8021151213287959954322413741687383511681) (2570907323637402479324726582239876562500) := rfl
  have hInt2 : (2570907323637402479324726582239876562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1112898459171161980903777082201321363721 : Int) * 8021151213287959954322413741687383511681 + (-3472208719455995979789754941097641649346 : Int) * 2570907323637402479324726582239876562500 = 1 := rfl
  have hBridge4 : q11EdgeS003G014082P03LogArgument.num = (8021151213287959954322413741687383511681 : Int) ∧ q11EdgeS003G014082P03LogArgument.den = (2570907323637402479324726582239876562500 : Nat) := N3.canonical hInt2 (1112898459171161980903777082201321363721) (-3472208719455995979789754941097641649346) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 8021151213287959954322413741687383511681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (8021151213287959954322413741687383511681 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 8021151213287959954322413741687383511681 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2570907323637402479324726582239876562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2570907323637402479324726582239876562500 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2570907323637402479324726582239876562500 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (2570907323637402479324726582239876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10283629294549609917298906328959506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8021151213287959954322413741687383511681 : Int) * 1 * (10283629294549609917298906328959506250000 : Int) = (8021151213287959954322413741687383511681 : Int) * 2570907323637402479324726582239876562500 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G014082P03LogArgument / pow2z (2 : Int)) = N3.frac (8021151213287959954322413741687383511681) (10283629294549609917298906328959506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (10283629294549609917298906328959506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10283629294549609917298906328959506249999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (8021151213287959954322413741687383511681 : Int) * 3 ≤ (4 : Int) * 10283629294549609917298906328959506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17071063538334559806228384090775874464957 rfl
  have hBridge42 : (q11EdgeS003G014082P03LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (10283629294549609917298906328959506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10283629294549609917298906328959506249999 rfl
  have hInt45 : (2 : Int) * 10283629294549609917298906328959506250000 ≤ (8021151213287959954322413741687383511681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3496195050764660028369428567143138035043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G014082P03LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 130 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G014082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G014082P03LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 8021151213287959954322413741687383511681 : Int) - (Nat.log2 2570907323637402479324726582239876562500 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G014082P03LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G014082P03LogDown_exact : rdn (q11EdgeS003G014082P03LogArgument / pow2z q11EdgeS003G014082P03LogK) = q11EdgeS003G014082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G014082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G014082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G014082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P03LogArgument = N3.frac (8021151213287959954322413741687383511681) (2570907323637402479324726582239876562500) := rfl
  have hInt10 : (2570907323637402479324726582239876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10283629294549609917298906328959506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8021151213287959954322413741687383511681 : Int) * 1 * (10283629294549609917298906328959506250000 : Int) = (8021151213287959954322413741687383511681 : Int) * 2570907323637402479324726582239876562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P03LogArgument / pow2z q11EdgeS003G014082P03LogK) = N3.frac (8021151213287959954322413741687383511681) (10283629294549609917298906328959506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10283629294549609917298906328959506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (857610555043 : Int) * 10283629294549609917298906328959506250000 ≤ (8021151213287959954322413741687383511681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4536714525487356128218134117031901301456 rfl
  have hInt18 : (8021151213287959954322413741687383511681 : Int) * 1099511627776 < ((857610555043 : Int)+1) * 10283629294549609917298906328959506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5746914769062253789080772211927604948543 rfl
  have hBridge19 : (rdn (q11EdgeS003G014082P03LogArgument / pow2z q11EdgeS003G014082P03LogK)) = N3.frac (857610555043) 1099511627776 := root129_rdn_cert (857610555043 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G014082P03LogDown = N3.frac (857610555043) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (857610555043 : Int) * 1099511627776 = (857610555043 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G014082P03LogArgument / pow2z q11EdgeS003G014082P03LogK)) = q11EdgeS003G014082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G014082P03LogUp_exact : rup (q11EdgeS003G014082P03LogArgument / pow2z q11EdgeS003G014082P03LogK) = q11EdgeS003G014082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G014082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G014082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G014082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P03LogArgument = N3.frac (8021151213287959954322413741687383511681) (2570907323637402479324726582239876562500) := rfl
  have hInt10 : (2570907323637402479324726582239876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10283629294549609917298906328959506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8021151213287959954322413741687383511681 : Int) * 1 * (10283629294549609917298906328959506250000 : Int) = (8021151213287959954322413741687383511681 : Int) * 2570907323637402479324726582239876562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P03LogArgument / pow2z q11EdgeS003G014082P03LogK) = N3.frac (8021151213287959954322413741687383511681) (10283629294549609917298906328959506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10283629294549609917298906328959506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((857610555044 : Int)-1) * 10283629294549609917298906328959506250000 < (8021151213287959954322413741687383511681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4536714525487356128218134117031901301455 rfl
  have hInt18 : (8021151213287959954322413741687383511681 : Int) * 1099511627776 ≤ (857610555044 : Int) * 10283629294549609917298906328959506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5746914769062253789080772211927604948544 rfl
  have hBridge19 : (rup (q11EdgeS003G014082P03LogArgument / pow2z q11EdgeS003G014082P03LogK)) = N3.frac (857610555044) 1099511627776 := root129_rup_cert (857610555044 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G014082P03LogUp = N3.frac (214402638761) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (857610555044 : Int) * 274877906944 = (214402638761 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G014082P03LogArgument / pow2z q11EdgeS003G014082P03LogK)) = q11EdgeS003G014082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G014082P03LogY_exact : logCoordinate q11EdgeS003G014082P03LogDown = q11EdgeS003G014082P03LogY := by
  have hBridge1 : q11EdgeS003G014082P03LogDown = N3.frac (857610555043) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((857610555043 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-241901072733 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G014082P03LogDown - (1 : Rat)) = N3.frac (-241901072733) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((857610555043 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1957122182819 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G014082P03LogDown + (1 : Rat)) = N3.frac (1957122182819) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1957122182819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1957122182819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-241901072733 : Int) * 1099511627776 * (1957122182819 : Int) = (-241901072733 : Int) * 1099511627776 * (1957122182819 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G014082P03LogDown - (1 : Rat)) / (q11EdgeS003G014082P03LogDown + (1 : Rat))) = N3.frac (-241901072733) (1957122182819) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G014082P03LogDown = ((q11EdgeS003G014082P03LogDown - (1 : Rat)) / (q11EdgeS003G014082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G014082P03LogDown = N3.frac (-241901072733) (1957122182819) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G014082P03LogY = N3.frac (-241901072733) (1957122182819) := rfl
  have hInt23 : (1957122182819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1957122182819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-241901072733 : Int) * 1957122182819 = (-241901072733 : Int) * 1957122182819 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G014082P03LogDown = q11EdgeS003G014082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G014082P03LogH0 : Rat := ((319055682408698668674724250679190649082067983536126852542492120446799298382047293814328663566338131991021715963256401326336492 : Rat) / 317424265907325979004682314789392184489930563313460169044917641182962165643461866218111086516870986795014092430146493861873385)
def q11EdgeS003G014082P03LogH1 : Rat := ((83639324552836366516528106888198388442843299698240030872338660120496930675048870015380111571916743489 : Rat) / 248613953438433210972132776105119230962837141998122510732522669600924657167073487886497811776505120355)
def q11EdgeS003G014082P03LogH2 : Rat := ((4374900580343873938045383703567638624305431020116946419559320306807010626912 : Rat) / 21635571232720414586057475657622672252093509721216305884249574947988061196185)
def q11EdgeS003G014082P03LogH3 : Rat := ((163327050593065806842336477893876016420266295363815 : Rat) / 1129698320047122351650510141495653628610408503076317)
def q11EdgeS003G014082P03LogH4 : Rat := ((42660244784208665251457972 : Rat) / 379202396609738518619889339)
def q11EdgeS003G014082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G014082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G014082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G014082P03LogP1 : Rat := ((58516128989376156089289 : Rat) / 3830327238482207258786761)
def q11EdgeS003G014082P03LogP2 : Rat := ((3424137351901308558602807344001151194140525521 : Rat) / 14671406753858731839617014824618878293641668871121)
def q11EdgeS003G014082P03LogP3 : Rat := ((200367262961197866128571128795173596129194534346184340760490659244569 : Rat) / 56196288916156921002746690019799148706736388886276119179869025838930029081)
def q11EdgeS003G014082P03LogP4 : Rat := ((11724716604685705802388047117913565382020003318692942187953975865404401628292991570052321441 : Rat) / 215250176137171611231283788835601065768690166232140701932920060260540828716080941893071698507796641)
def q11EdgeS003G014082P03LogP5 : Rat := ((686085029203669206083085086651224948088279809786067735717765072419822999095403935742857066446123878471362525145449 : Rat) / 824478612746301244168006012439979699973845618996000439077708158916784845827173678488600224719145420246789850467912971069801)
def q11EdgeS003G014082P03LogP6 : Rat := ((40147040066561814276750011947995129812995572782140243488336207507702142668700163512328598164634340852933282443530078497159161021755995761 : Rat) / 3158022887948181211070707468031756468725949841100692331241801997455163572042161800771342836716258092335608380909915885177311729845825743847505704561)
theorem q11EdgeS003G014082P03LogH6_exact : hsum (q11EdgeS003G014082P03LogY ^ 2) 6 0 = q11EdgeS003G014082P03LogH6 := by
  have hBridge1 : q11EdgeS003G014082P03LogY = N3.frac (-241901072733) (1957122182819) := rfl
  have hInt2 : (1957122182819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1957122182819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3830327238482207258786761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-241901072733 : Int) * (-241901072733 : Int) * (3830327238482207258786761 : Int) = (58516128989376156089289 : Int) * 1957122182819 * 1957122182819 := rfl
  have hBridge6 : (q11EdgeS003G014082P03LogY * q11EdgeS003G014082P03LogY) = N3.frac (58516128989376156089289) (3830327238482207258786761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P03LogY ^ 2) = (q11EdgeS003G014082P03LogY * q11EdgeS003G014082P03LogY) := pow_two q11EdgeS003G014082P03LogY
  have hBridge8 : (q11EdgeS003G014082P03LogY ^ 2) = N3.frac (58516128989376156089289) (3830327238482207258786761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G014082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G014082P03LogH5_exact : hsum (q11EdgeS003G014082P03LogY ^ 2) 5 1 = q11EdgeS003G014082P03LogH5 := by
  have hBridge1 : q11EdgeS003G014082P03LogY = N3.frac (-241901072733) (1957122182819) := rfl
  have hInt2 : (1957122182819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1957122182819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3830327238482207258786761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-241901072733 : Int) * (-241901072733 : Int) * (3830327238482207258786761 : Int) = (58516128989376156089289 : Int) * 1957122182819 * 1957122182819 := rfl
  have hBridge6 : (q11EdgeS003G014082P03LogY * q11EdgeS003G014082P03LogY) = N3.frac (58516128989376156089289) (3830327238482207258786761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P03LogY ^ 2) = (q11EdgeS003G014082P03LogY * q11EdgeS003G014082P03LogY) := pow_two q11EdgeS003G014082P03LogY
  have hBridge8 : (q11EdgeS003G014082P03LogY ^ 2) = N3.frac (58516128989376156089289) (3830327238482207258786761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3830327238482207258786761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (58516128989376156089289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3830327238482207258786761 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G014082P03LogY ^ 2) * q11EdgeS003G014082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G014082P03LogY ^ 2) * q11EdgeS003G014082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G014082P03LogY ^ 2) * q11EdgeS003G014082P03LogH6)) = q11EdgeS003G014082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082P03LogY ^ 2) 5 0 q11EdgeS003G014082P03LogH6 q11EdgeS003G014082P03LogH5 q11EdgeS003G014082P03LogH6_exact hBridge32
theorem q11EdgeS003G014082P03LogH4_exact : hsum (q11EdgeS003G014082P03LogY ^ 2) 4 2 = q11EdgeS003G014082P03LogH4 := by
  have hBridge1 : q11EdgeS003G014082P03LogY = N3.frac (-241901072733) (1957122182819) := rfl
  have hInt2 : (1957122182819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1957122182819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3830327238482207258786761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-241901072733 : Int) * (-241901072733 : Int) * (3830327238482207258786761 : Int) = (58516128989376156089289 : Int) * 1957122182819 * 1957122182819 := rfl
  have hBridge6 : (q11EdgeS003G014082P03LogY * q11EdgeS003G014082P03LogY) = N3.frac (58516128989376156089289) (3830327238482207258786761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P03LogY ^ 2) = (q11EdgeS003G014082P03LogY * q11EdgeS003G014082P03LogY) := pow_two q11EdgeS003G014082P03LogY
  have hBridge8 : (q11EdgeS003G014082P03LogY ^ 2) = N3.frac (58516128989376156089289) (3830327238482207258786761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P03LogH4 = N3.frac (42660244784208665251457972) (379202396609738518619889339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3830327238482207258786761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42133599623304279846654371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (58516128989376156089289 : Int) * (1 : Int) * (42133599623304279846654371 : Int) = (58516128989376156089289 : Int) * 3830327238482207258786761 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G014082P03LogY ^ 2) * q11EdgeS003G014082P03LogH5) = N3.frac (58516128989376156089289) (42133599623304279846654371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42133599623304279846654371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (379202396609738518619889339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42133599623304279846654371 + (58516128989376156089289 : Int) * 9) * (379202396609738518619889339 : Int) = (42660244784208665251457972 : Int) * 9 * 42133599623304279846654371 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G014082P03LogY ^ 2) * q11EdgeS003G014082P03LogH5)) = N3.frac (42660244784208665251457972) (379202396609738518619889339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (379202396609738518619889339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (379202396609738518619889339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42660244784208665251457972 : Int) * 379202396609738518619889339 = (42660244784208665251457972 : Int) * 379202396609738518619889339 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G014082P03LogY ^ 2) * q11EdgeS003G014082P03LogH5)) = q11EdgeS003G014082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082P03LogY ^ 2) 4 1 q11EdgeS003G014082P03LogH5 q11EdgeS003G014082P03LogH4 q11EdgeS003G014082P03LogH5_exact hBridge32
theorem q11EdgeS003G014082P03LogH3_exact : hsum (q11EdgeS003G014082P03LogY ^ 2) 3 3 = q11EdgeS003G014082P03LogH3 := by
  have hBridge1 : q11EdgeS003G014082P03LogY = N3.frac (-241901072733) (1957122182819) := rfl
  have hInt2 : (1957122182819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1957122182819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3830327238482207258786761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-241901072733 : Int) * (-241901072733 : Int) * (3830327238482207258786761 : Int) = (58516128989376156089289 : Int) * 1957122182819 * 1957122182819 := rfl
  have hBridge6 : (q11EdgeS003G014082P03LogY * q11EdgeS003G014082P03LogY) = N3.frac (58516128989376156089289) (3830327238482207258786761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P03LogY ^ 2) = (q11EdgeS003G014082P03LogY * q11EdgeS003G014082P03LogY) := pow_two q11EdgeS003G014082P03LogY
  have hBridge8 : (q11EdgeS003G014082P03LogY ^ 2) = N3.frac (58516128989376156089289) (3830327238482207258786761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P03LogH3 = N3.frac (163327050593065806842336477893876016420266295363815) (1129698320047122351650510141495653628610408503076317) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082P03LogH4 = N3.frac (42660244784208665251457972) (379202396609738518619889339) := rfl
  have hInt19 : (3830327238482207258786761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (379202396609738518619889339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (161385474292446050235787163070807661230058357582331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (58516128989376156089289 : Int) * (42660244784208665251457972 : Int) * (161385474292446050235787163070807661230058357582331 : Int) = (277368042945679515221330689009765027172562540212 : Int) * 3830327238482207258786761 * 379202396609738518619889339 := rfl
  have hBridge23 : ((q11EdgeS003G014082P03LogY ^ 2) * q11EdgeS003G014082P03LogH4) = N3.frac (277368042945679515221330689009765027172562540212) (161385474292446050235787163070807661230058357582331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (161385474292446050235787163070807661230058357582331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1129698320047122351650510141495653628610408503076317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 161385474292446050235787163070807661230058357582331 + (277368042945679515221330689009765027172562540212 : Int) * 7) * (1129698320047122351650510141495653628610408503076317 : Int) = (163327050593065806842336477893876016420266295363815 : Int) * 7 * 161385474292446050235787163070807661230058357582331 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G014082P03LogY ^ 2) * q11EdgeS003G014082P03LogH4)) = N3.frac (163327050593065806842336477893876016420266295363815) (1129698320047122351650510141495653628610408503076317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1129698320047122351650510141495653628610408503076317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1129698320047122351650510141495653628610408503076317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (163327050593065806842336477893876016420266295363815 : Int) * 1129698320047122351650510141495653628610408503076317 = (163327050593065806842336477893876016420266295363815 : Int) * 1129698320047122351650510141495653628610408503076317 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G014082P03LogY ^ 2) * q11EdgeS003G014082P03LogH4)) = q11EdgeS003G014082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082P03LogY ^ 2) 3 2 q11EdgeS003G014082P03LogH4 q11EdgeS003G014082P03LogH3 q11EdgeS003G014082P03LogH4_exact hBridge32
theorem q11EdgeS003G014082P03LogH2_exact : hsum (q11EdgeS003G014082P03LogY ^ 2) 2 4 = q11EdgeS003G014082P03LogH2 := by
  have hBridge1 : q11EdgeS003G014082P03LogY = N3.frac (-241901072733) (1957122182819) := rfl
  have hInt2 : (1957122182819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1957122182819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3830327238482207258786761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-241901072733 : Int) * (-241901072733 : Int) * (3830327238482207258786761 : Int) = (58516128989376156089289 : Int) * 1957122182819 * 1957122182819 := rfl
  have hBridge6 : (q11EdgeS003G014082P03LogY * q11EdgeS003G014082P03LogY) = N3.frac (58516128989376156089289) (3830327238482207258786761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P03LogY ^ 2) = (q11EdgeS003G014082P03LogY * q11EdgeS003G014082P03LogY) := pow_two q11EdgeS003G014082P03LogY
  have hBridge8 : (q11EdgeS003G014082P03LogY ^ 2) = N3.frac (58516128989376156089289) (3830327238482207258786761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P03LogH2 = N3.frac (4374900580343873938045383703567638624305431020116946419559320306807010626912) (21635571232720414586057475657622672252093509721216305884249574947988061196185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082P03LogH3 = N3.frac (163327050593065806842336477893876016420266295363815) (1129698320047122351650510141495653628610408503076317) := rfl
  have hInt19 : (3830327238482207258786761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1129698320047122351650510141495653628610408503076317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4327114246544082917211495131524534450418701944243261176849914989597612239237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (58516128989376156089289 : Int) * (163327050593065806842336477893876016420266295363815 : Int) * (4327114246544082917211495131524534450418701944243261176849914989597612239237 : Int) = (9557266759958204166777714408620834777345815174737048541881063441879677535 : Int) * 3830327238482207258786761 * 1129698320047122351650510141495653628610408503076317 := rfl
  have hBridge23 : ((q11EdgeS003G014082P03LogY ^ 2) * q11EdgeS003G014082P03LogH3) = N3.frac (9557266759958204166777714408620834777345815174737048541881063441879677535) (4327114246544082917211495131524534450418701944243261176849914989597612239237) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4327114246544082917211495131524534450418701944243261176849914989597612239237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21635571232720414586057475657622672252093509721216305884249574947988061196185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4327114246544082917211495131524534450418701944243261176849914989597612239237 + (9557266759958204166777714408620834777345815174737048541881063441879677535 : Int) * 5) * (21635571232720414586057475657622672252093509721216305884249574947988061196185 : Int) = (4374900580343873938045383703567638624305431020116946419559320306807010626912 : Int) * 5 * 4327114246544082917211495131524534450418701944243261176849914989597612239237 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G014082P03LogY ^ 2) * q11EdgeS003G014082P03LogH3)) = N3.frac (4374900580343873938045383703567638624305431020116946419559320306807010626912) (21635571232720414586057475657622672252093509721216305884249574947988061196185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21635571232720414586057475657622672252093509721216305884249574947988061196185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21635571232720414586057475657622672252093509721216305884249574947988061196185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4374900580343873938045383703567638624305431020116946419559320306807010626912 : Int) * 21635571232720414586057475657622672252093509721216305884249574947988061196185 = (4374900580343873938045383703567638624305431020116946419559320306807010626912 : Int) * 21635571232720414586057475657622672252093509721216305884249574947988061196185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G014082P03LogY ^ 2) * q11EdgeS003G014082P03LogH3)) = q11EdgeS003G014082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082P03LogY ^ 2) 2 3 q11EdgeS003G014082P03LogH3 q11EdgeS003G014082P03LogH2 q11EdgeS003G014082P03LogH3_exact hBridge32
theorem q11EdgeS003G014082P03LogH1_exact : hsum (q11EdgeS003G014082P03LogY ^ 2) 1 5 = q11EdgeS003G014082P03LogH1 := by
  have hBridge1 : q11EdgeS003G014082P03LogY = N3.frac (-241901072733) (1957122182819) := rfl
  have hInt2 : (1957122182819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1957122182819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3830327238482207258786761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-241901072733 : Int) * (-241901072733 : Int) * (3830327238482207258786761 : Int) = (58516128989376156089289 : Int) * 1957122182819 * 1957122182819 := rfl
  have hBridge6 : (q11EdgeS003G014082P03LogY * q11EdgeS003G014082P03LogY) = N3.frac (58516128989376156089289) (3830327238482207258786761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P03LogY ^ 2) = (q11EdgeS003G014082P03LogY * q11EdgeS003G014082P03LogY) := pow_two q11EdgeS003G014082P03LogY
  have hBridge8 : (q11EdgeS003G014082P03LogY ^ 2) = N3.frac (58516128989376156089289) (3830327238482207258786761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P03LogH1 = N3.frac (83639324552836366516528106888198388442843299698240030872338660120496930675048870015380111571916743489) (248613953438433210972132776105119230962837141998122510732522669600924657167073487886497811776505120355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082P03LogH2 = N3.frac (4374900580343873938045383703567638624305431020116946419559320306807010626912) (21635571232720414586057475657622672252093509721216305884249574947988061196185) := rfl
  have hInt19 : (3830327238482207258786761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21635571232720414586057475657622672252093509721216305884249574947988061196185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (82871317812811070324044258701706410320945713999374170244174223200308219055691162628832603925501706785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (58516128989376156089289 : Int) * (4374900580343873938045383703567638624305431020116946419559320306807010626912 : Int) * (82871317812811070324044258701706410320945713999374170244174223200308219055691162628832603925501706785 : Int) = (256002246675098730827949395497326040632528566288620209388145640062903873119235795515835882138345568 : Int) * 3830327238482207258786761 * 21635571232720414586057475657622672252093509721216305884249574947988061196185 := rfl
  have hBridge23 : ((q11EdgeS003G014082P03LogY ^ 2) * q11EdgeS003G014082P03LogH2) = N3.frac (256002246675098730827949395497326040632528566288620209388145640062903873119235795515835882138345568) (82871317812811070324044258701706410320945713999374170244174223200308219055691162628832603925501706785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (82871317812811070324044258701706410320945713999374170244174223200308219055691162628832603925501706785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (248613953438433210972132776105119230962837141998122510732522669600924657167073487886497811776505120355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 82871317812811070324044258701706410320945713999374170244174223200308219055691162628832603925501706785 + (256002246675098730827949395497326040632528566288620209388145640062903873119235795515835882138345568 : Int) * 3) * (248613953438433210972132776105119230962837141998122510732522669600924657167073487886497811776505120355 : Int) = (83639324552836366516528106888198388442843299698240030872338660120496930675048870015380111571916743489 : Int) * 3 * 82871317812811070324044258701706410320945713999374170244174223200308219055691162628832603925501706785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G014082P03LogY ^ 2) * q11EdgeS003G014082P03LogH2)) = N3.frac (83639324552836366516528106888198388442843299698240030872338660120496930675048870015380111571916743489) (248613953438433210972132776105119230962837141998122510732522669600924657167073487886497811776505120355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (248613953438433210972132776105119230962837141998122510732522669600924657167073487886497811776505120355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (248613953438433210972132776105119230962837141998122510732522669600924657167073487886497811776505120355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (83639324552836366516528106888198388442843299698240030872338660120496930675048870015380111571916743489 : Int) * 248613953438433210972132776105119230962837141998122510732522669600924657167073487886497811776505120355 = (83639324552836366516528106888198388442843299698240030872338660120496930675048870015380111571916743489 : Int) * 248613953438433210972132776105119230962837141998122510732522669600924657167073487886497811776505120355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G014082P03LogY ^ 2) * q11EdgeS003G014082P03LogH2)) = q11EdgeS003G014082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082P03LogY ^ 2) 1 4 q11EdgeS003G014082P03LogH2 q11EdgeS003G014082P03LogH1 q11EdgeS003G014082P03LogH2_exact hBridge32
theorem q11EdgeS003G014082P03LogH0_exact : hsum (q11EdgeS003G014082P03LogY ^ 2) 0 6 = q11EdgeS003G014082P03LogH0 := by
  have hBridge1 : q11EdgeS003G014082P03LogY = N3.frac (-241901072733) (1957122182819) := rfl
  have hInt2 : (1957122182819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1957122182819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3830327238482207258786761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-241901072733 : Int) * (-241901072733 : Int) * (3830327238482207258786761 : Int) = (58516128989376156089289 : Int) * 1957122182819 * 1957122182819 := rfl
  have hBridge6 : (q11EdgeS003G014082P03LogY * q11EdgeS003G014082P03LogY) = N3.frac (58516128989376156089289) (3830327238482207258786761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P03LogY ^ 2) = (q11EdgeS003G014082P03LogY * q11EdgeS003G014082P03LogY) := pow_two q11EdgeS003G014082P03LogY
  have hBridge8 : (q11EdgeS003G014082P03LogY ^ 2) = N3.frac (58516128989376156089289) (3830327238482207258786761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G014082P03LogH0 = N3.frac (319055682408698668674724250679190649082067983536126852542492120446799298382047293814328663566338131991021715963256401326336492) (317424265907325979004682314789392184489930563313460169044917641182962165643461866218111086516870986795014092430146493861873385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G014082P03LogH1 = N3.frac (83639324552836366516528106888198388442843299698240030872338660120496930675048870015380111571916743489) (248613953438433210972132776105119230962837141998122510732522669600924657167073487886497811776505120355) := rfl
  have hInt19 : (3830327238482207258786761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (248613953438433210972132776105119230962837141998122510732522669600924657167073487886497811776505120355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (317424265907325979004682314789392184489930563313460169044917641182962165643461866218111086516870986795014092430146493861873385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (58516128989376156089289 : Int) * (83639324552836366516528106888198388442843299698240030872338660120496930675048870015380111571916743489 : Int) * (317424265907325979004682314789392184489930563313460169044917641182962165643461866218111086516870986795014092430146493861873385 : Int) = (1631416501372689670041935889798464592137420222666683497574479263837132738585427596217577049467145196007623533109907464463107 : Int) * 3830327238482207258786761 * 248613953438433210972132776105119230962837141998122510732522669600924657167073487886497811776505120355 := rfl
  have hBridge23 : ((q11EdgeS003G014082P03LogY ^ 2) * q11EdgeS003G014082P03LogH1) = N3.frac (1631416501372689670041935889798464592137420222666683497574479263837132738585427596217577049467145196007623533109907464463107) (317424265907325979004682314789392184489930563313460169044917641182962165643461866218111086516870986795014092430146493861873385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (317424265907325979004682314789392184489930563313460169044917641182962165643461866218111086516870986795014092430146493861873385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (317424265907325979004682314789392184489930563313460169044917641182962165643461866218111086516870986795014092430146493861873385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 317424265907325979004682314789392184489930563313460169044917641182962165643461866218111086516870986795014092430146493861873385 + (1631416501372689670041935889798464592137420222666683497574479263837132738585427596217577049467145196007623533109907464463107 : Int) * 1) * (317424265907325979004682314789392184489930563313460169044917641182962165643461866218111086516870986795014092430146493861873385 : Int) = (319055682408698668674724250679190649082067983536126852542492120446799298382047293814328663566338131991021715963256401326336492 : Int) * 1 * 317424265907325979004682314789392184489930563313460169044917641182962165643461866218111086516870986795014092430146493861873385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G014082P03LogY ^ 2) * q11EdgeS003G014082P03LogH1)) = N3.frac (319055682408698668674724250679190649082067983536126852542492120446799298382047293814328663566338131991021715963256401326336492) (317424265907325979004682314789392184489930563313460169044917641182962165643461866218111086516870986795014092430146493861873385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (317424265907325979004682314789392184489930563313460169044917641182962165643461866218111086516870986795014092430146493861873385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (317424265907325979004682314789392184489930563313460169044917641182962165643461866218111086516870986795014092430146493861873385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (319055682408698668674724250679190649082067983536126852542492120446799298382047293814328663566338131991021715963256401326336492 : Int) * 317424265907325979004682314789392184489930563313460169044917641182962165643461866218111086516870986795014092430146493861873385 = (319055682408698668674724250679190649082067983536126852542492120446799298382047293814328663566338131991021715963256401326336492 : Int) * 317424265907325979004682314789392184489930563313460169044917641182962165643461866218111086516870986795014092430146493861873385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G014082P03LogY ^ 2) * q11EdgeS003G014082P03LogH1)) = q11EdgeS003G014082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G014082P03LogY ^ 2) 0 5 q11EdgeS003G014082P03LogH1 q11EdgeS003G014082P03LogH0 q11EdgeS003G014082P03LogH1_exact hBridge32
theorem q11EdgeS003G014082P03LogP0_exact : (q11EdgeS003G014082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G014082P03LogP0 := by
  have hBridge1 : q11EdgeS003G014082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G014082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G014082P03LogP1_exact : (q11EdgeS003G014082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G014082P03LogP1 := by
  have hBridge1 : q11EdgeS003G014082P03LogP1 = N3.frac (58516128989376156089289) (3830327238482207258786761) := rfl
  have hBridge2 : q11EdgeS003G014082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G014082P03LogY = N3.frac (-241901072733) (1957122182819) := rfl
  have hInt4 : (1957122182819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1957122182819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3830327238482207258786761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-241901072733 : Int) * (-241901072733 : Int) * (3830327238482207258786761 : Int) = (58516128989376156089289 : Int) * 1957122182819 * 1957122182819 := rfl
  have hBridge8 : (q11EdgeS003G014082P03LogY * q11EdgeS003G014082P03LogY) = N3.frac (58516128989376156089289) (3830327238482207258786761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P03LogY ^ 2) = (q11EdgeS003G014082P03LogY * q11EdgeS003G014082P03LogY) := pow_two q11EdgeS003G014082P03LogY
  have hBridge10 : (q11EdgeS003G014082P03LogY ^ 2) = N3.frac (58516128989376156089289) (3830327238482207258786761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3830327238482207258786761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3830327238482207258786761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (58516128989376156089289 : Int) * (3830327238482207258786761 : Int) = (58516128989376156089289 : Int) * 1 * 3830327238482207258786761 := rfl
  have hBridge15 : (q11EdgeS003G014082P03LogP0 * (q11EdgeS003G014082P03LogY ^ 2)) = N3.frac (58516128989376156089289) (3830327238482207258786761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3830327238482207258786761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3830327238482207258786761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (58516128989376156089289 : Int) * 3830327238482207258786761 = (58516128989376156089289 : Int) * 3830327238482207258786761 := rfl
  have hBridge19 : (q11EdgeS003G014082P03LogP0 * (q11EdgeS003G014082P03LogY ^ 2)) = q11EdgeS003G014082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P03LogY ^ 2) 0 q11EdgeS003G014082P03LogP0 q11EdgeS003G014082P03LogP1 q11EdgeS003G014082P03LogP0_exact hBridge19
theorem q11EdgeS003G014082P03LogP2_exact : (q11EdgeS003G014082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G014082P03LogP2 := by
  have hBridge1 : q11EdgeS003G014082P03LogP2 = N3.frac (3424137351901308558602807344001151194140525521) (14671406753858731839617014824618878293641668871121) := rfl
  have hBridge2 : q11EdgeS003G014082P03LogP1 = N3.frac (58516128989376156089289) (3830327238482207258786761) := rfl
  have hBridge3 : q11EdgeS003G014082P03LogY = N3.frac (-241901072733) (1957122182819) := rfl
  have hInt4 : (1957122182819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1957122182819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3830327238482207258786761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-241901072733 : Int) * (-241901072733 : Int) * (3830327238482207258786761 : Int) = (58516128989376156089289 : Int) * 1957122182819 * 1957122182819 := rfl
  have hBridge8 : (q11EdgeS003G014082P03LogY * q11EdgeS003G014082P03LogY) = N3.frac (58516128989376156089289) (3830327238482207258786761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P03LogY ^ 2) = (q11EdgeS003G014082P03LogY * q11EdgeS003G014082P03LogY) := pow_two q11EdgeS003G014082P03LogY
  have hBridge10 : (q11EdgeS003G014082P03LogY ^ 2) = N3.frac (58516128989376156089289) (3830327238482207258786761) := hBridge9.trans hBridge8
  have hInt11 : (3830327238482207258786761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3830327238482207258786761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14671406753858731839617014824618878293641668871121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58516128989376156089289 : Int) * (58516128989376156089289 : Int) * (14671406753858731839617014824618878293641668871121 : Int) = (3424137351901308558602807344001151194140525521 : Int) * 3830327238482207258786761 * 3830327238482207258786761 := rfl
  have hBridge15 : (q11EdgeS003G014082P03LogP1 * (q11EdgeS003G014082P03LogY ^ 2)) = N3.frac (3424137351901308558602807344001151194140525521) (14671406753858731839617014824618878293641668871121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14671406753858731839617014824618878293641668871121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14671406753858731839617014824618878293641668871121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3424137351901308558602807344001151194140525521 : Int) * 14671406753858731839617014824618878293641668871121 = (3424137351901308558602807344001151194140525521 : Int) * 14671406753858731839617014824618878293641668871121 := rfl
  have hBridge19 : (q11EdgeS003G014082P03LogP1 * (q11EdgeS003G014082P03LogY ^ 2)) = q11EdgeS003G014082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P03LogY ^ 2) 1 q11EdgeS003G014082P03LogP1 q11EdgeS003G014082P03LogP2 q11EdgeS003G014082P03LogP1_exact hBridge19
theorem q11EdgeS003G014082P03LogP3_exact : (q11EdgeS003G014082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G014082P03LogP3 := by
  have hBridge1 : q11EdgeS003G014082P03LogP3 = N3.frac (200367262961197866128571128795173596129194534346184340760490659244569) (56196288916156921002746690019799148706736388886276119179869025838930029081) := rfl
  have hBridge2 : q11EdgeS003G014082P03LogP2 = N3.frac (3424137351901308558602807344001151194140525521) (14671406753858731839617014824618878293641668871121) := rfl
  have hBridge3 : q11EdgeS003G014082P03LogY = N3.frac (-241901072733) (1957122182819) := rfl
  have hInt4 : (1957122182819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1957122182819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3830327238482207258786761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-241901072733 : Int) * (-241901072733 : Int) * (3830327238482207258786761 : Int) = (58516128989376156089289 : Int) * 1957122182819 * 1957122182819 := rfl
  have hBridge8 : (q11EdgeS003G014082P03LogY * q11EdgeS003G014082P03LogY) = N3.frac (58516128989376156089289) (3830327238482207258786761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P03LogY ^ 2) = (q11EdgeS003G014082P03LogY * q11EdgeS003G014082P03LogY) := pow_two q11EdgeS003G014082P03LogY
  have hBridge10 : (q11EdgeS003G014082P03LogY ^ 2) = N3.frac (58516128989376156089289) (3830327238482207258786761) := hBridge9.trans hBridge8
  have hInt11 : (14671406753858731839617014824618878293641668871121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3830327238482207258786761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (56196288916156921002746690019799148706736388886276119179869025838930029081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3424137351901308558602807344001151194140525521 : Int) * (58516128989376156089289 : Int) * (56196288916156921002746690019799148706736388886276119179869025838930029081 : Int) = (200367262961197866128571128795173596129194534346184340760490659244569 : Int) * 14671406753858731839617014824618878293641668871121 * 3830327238482207258786761 := rfl
  have hBridge15 : (q11EdgeS003G014082P03LogP2 * (q11EdgeS003G014082P03LogY ^ 2)) = N3.frac (200367262961197866128571128795173596129194534346184340760490659244569) (56196288916156921002746690019799148706736388886276119179869025838930029081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (56196288916156921002746690019799148706736388886276119179869025838930029081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (56196288916156921002746690019799148706736388886276119179869025838930029081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (200367262961197866128571128795173596129194534346184340760490659244569 : Int) * 56196288916156921002746690019799148706736388886276119179869025838930029081 = (200367262961197866128571128795173596129194534346184340760490659244569 : Int) * 56196288916156921002746690019799148706736388886276119179869025838930029081 := rfl
  have hBridge19 : (q11EdgeS003G014082P03LogP2 * (q11EdgeS003G014082P03LogY ^ 2)) = q11EdgeS003G014082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P03LogY ^ 2) 2 q11EdgeS003G014082P03LogP2 q11EdgeS003G014082P03LogP3 q11EdgeS003G014082P03LogP2_exact hBridge19
theorem q11EdgeS003G014082P03LogP4_exact : (q11EdgeS003G014082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G014082P03LogP4 := by
  have hBridge1 : q11EdgeS003G014082P03LogP4 = N3.frac (11724716604685705802388047117913565382020003318692942187953975865404401628292991570052321441) (215250176137171611231283788835601065768690166232140701932920060260540828716080941893071698507796641) := rfl
  have hBridge2 : q11EdgeS003G014082P03LogP3 = N3.frac (200367262961197866128571128795173596129194534346184340760490659244569) (56196288916156921002746690019799148706736388886276119179869025838930029081) := rfl
  have hBridge3 : q11EdgeS003G014082P03LogY = N3.frac (-241901072733) (1957122182819) := rfl
  have hInt4 : (1957122182819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1957122182819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3830327238482207258786761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-241901072733 : Int) * (-241901072733 : Int) * (3830327238482207258786761 : Int) = (58516128989376156089289 : Int) * 1957122182819 * 1957122182819 := rfl
  have hBridge8 : (q11EdgeS003G014082P03LogY * q11EdgeS003G014082P03LogY) = N3.frac (58516128989376156089289) (3830327238482207258786761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P03LogY ^ 2) = (q11EdgeS003G014082P03LogY * q11EdgeS003G014082P03LogY) := pow_two q11EdgeS003G014082P03LogY
  have hBridge10 : (q11EdgeS003G014082P03LogY ^ 2) = N3.frac (58516128989376156089289) (3830327238482207258786761) := hBridge9.trans hBridge8
  have hInt11 : (56196288916156921002746690019799148706736388886276119179869025838930029081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3830327238482207258786761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (215250176137171611231283788835601065768690166232140701932920060260540828716080941893071698507796641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (200367262961197866128571128795173596129194534346184340760490659244569 : Int) * (58516128989376156089289 : Int) * (215250176137171611231283788835601065768690166232140701932920060260540828716080941893071698507796641 : Int) = (11724716604685705802388047117913565382020003318692942187953975865404401628292991570052321441 : Int) * 56196288916156921002746690019799148706736388886276119179869025838930029081 * 3830327238482207258786761 := rfl
  have hBridge15 : (q11EdgeS003G014082P03LogP3 * (q11EdgeS003G014082P03LogY ^ 2)) = N3.frac (11724716604685705802388047117913565382020003318692942187953975865404401628292991570052321441) (215250176137171611231283788835601065768690166232140701932920060260540828716080941893071698507796641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (215250176137171611231283788835601065768690166232140701932920060260540828716080941893071698507796641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (215250176137171611231283788835601065768690166232140701932920060260540828716080941893071698507796641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11724716604685705802388047117913565382020003318692942187953975865404401628292991570052321441 : Int) * 215250176137171611231283788835601065768690166232140701932920060260540828716080941893071698507796641 = (11724716604685705802388047117913565382020003318692942187953975865404401628292991570052321441 : Int) * 215250176137171611231283788835601065768690166232140701932920060260540828716080941893071698507796641 := rfl
  have hBridge19 : (q11EdgeS003G014082P03LogP3 * (q11EdgeS003G014082P03LogY ^ 2)) = q11EdgeS003G014082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P03LogY ^ 2) 3 q11EdgeS003G014082P03LogP3 q11EdgeS003G014082P03LogP4 q11EdgeS003G014082P03LogP3_exact hBridge19
theorem q11EdgeS003G014082P03LogP5_exact : (q11EdgeS003G014082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G014082P03LogP5 := by
  have hBridge1 : q11EdgeS003G014082P03LogP5 = N3.frac (686085029203669206083085086651224948088279809786067735717765072419822999095403935742857066446123878471362525145449) (824478612746301244168006012439979699973845618996000439077708158916784845827173678488600224719145420246789850467912971069801) := rfl
  have hBridge2 : q11EdgeS003G014082P03LogP4 = N3.frac (11724716604685705802388047117913565382020003318692942187953975865404401628292991570052321441) (215250176137171611231283788835601065768690166232140701932920060260540828716080941893071698507796641) := rfl
  have hBridge3 : q11EdgeS003G014082P03LogY = N3.frac (-241901072733) (1957122182819) := rfl
  have hInt4 : (1957122182819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1957122182819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3830327238482207258786761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-241901072733 : Int) * (-241901072733 : Int) * (3830327238482207258786761 : Int) = (58516128989376156089289 : Int) * 1957122182819 * 1957122182819 := rfl
  have hBridge8 : (q11EdgeS003G014082P03LogY * q11EdgeS003G014082P03LogY) = N3.frac (58516128989376156089289) (3830327238482207258786761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P03LogY ^ 2) = (q11EdgeS003G014082P03LogY * q11EdgeS003G014082P03LogY) := pow_two q11EdgeS003G014082P03LogY
  have hBridge10 : (q11EdgeS003G014082P03LogY ^ 2) = N3.frac (58516128989376156089289) (3830327238482207258786761) := hBridge9.trans hBridge8
  have hInt11 : (215250176137171611231283788835601065768690166232140701932920060260540828716080941893071698507796641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3830327238482207258786761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (824478612746301244168006012439979699973845618996000439077708158916784845827173678488600224719145420246789850467912971069801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11724716604685705802388047117913565382020003318692942187953975865404401628292991570052321441 : Int) * (58516128989376156089289 : Int) * (824478612746301244168006012439979699973845618996000439077708158916784845827173678488600224719145420246789850467912971069801 : Int) = (686085029203669206083085086651224948088279809786067735717765072419822999095403935742857066446123878471362525145449 : Int) * 215250176137171611231283788835601065768690166232140701932920060260540828716080941893071698507796641 * 3830327238482207258786761 := rfl
  have hBridge15 : (q11EdgeS003G014082P03LogP4 * (q11EdgeS003G014082P03LogY ^ 2)) = N3.frac (686085029203669206083085086651224948088279809786067735717765072419822999095403935742857066446123878471362525145449) (824478612746301244168006012439979699973845618996000439077708158916784845827173678488600224719145420246789850467912971069801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (824478612746301244168006012439979699973845618996000439077708158916784845827173678488600224719145420246789850467912971069801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (824478612746301244168006012439979699973845618996000439077708158916784845827173678488600224719145420246789850467912971069801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (686085029203669206083085086651224948088279809786067735717765072419822999095403935742857066446123878471362525145449 : Int) * 824478612746301244168006012439979699973845618996000439077708158916784845827173678488600224719145420246789850467912971069801 = (686085029203669206083085086651224948088279809786067735717765072419822999095403935742857066446123878471362525145449 : Int) * 824478612746301244168006012439979699973845618996000439077708158916784845827173678488600224719145420246789850467912971069801 := rfl
  have hBridge19 : (q11EdgeS003G014082P03LogP4 * (q11EdgeS003G014082P03LogY ^ 2)) = q11EdgeS003G014082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P03LogY ^ 2) 4 q11EdgeS003G014082P03LogP4 q11EdgeS003G014082P03LogP5 q11EdgeS003G014082P03LogP4_exact hBridge19
theorem q11EdgeS003G014082P03LogP6_exact : (q11EdgeS003G014082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G014082P03LogP6 := by
  have hBridge1 : q11EdgeS003G014082P03LogP6 = N3.frac (40147040066561814276750011947995129812995572782140243488336207507702142668700163512328598164634340852933282443530078497159161021755995761) (3158022887948181211070707468031756468725949841100692331241801997455163572042161800771342836716258092335608380909915885177311729845825743847505704561) := rfl
  have hBridge2 : q11EdgeS003G014082P03LogP5 = N3.frac (686085029203669206083085086651224948088279809786067735717765072419822999095403935742857066446123878471362525145449) (824478612746301244168006012439979699973845618996000439077708158916784845827173678488600224719145420246789850467912971069801) := rfl
  have hBridge3 : q11EdgeS003G014082P03LogY = N3.frac (-241901072733) (1957122182819) := rfl
  have hInt4 : (1957122182819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1957122182819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3830327238482207258786761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-241901072733 : Int) * (-241901072733 : Int) * (3830327238482207258786761 : Int) = (58516128989376156089289 : Int) * 1957122182819 * 1957122182819 := rfl
  have hBridge8 : (q11EdgeS003G014082P03LogY * q11EdgeS003G014082P03LogY) = N3.frac (58516128989376156089289) (3830327238482207258786761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P03LogY ^ 2) = (q11EdgeS003G014082P03LogY * q11EdgeS003G014082P03LogY) := pow_two q11EdgeS003G014082P03LogY
  have hBridge10 : (q11EdgeS003G014082P03LogY ^ 2) = N3.frac (58516128989376156089289) (3830327238482207258786761) := hBridge9.trans hBridge8
  have hInt11 : (824478612746301244168006012439979699973845618996000439077708158916784845827173678488600224719145420246789850467912971069801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3830327238482207258786761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3158022887948181211070707468031756468725949841100692331241801997455163572042161800771342836716258092335608380909915885177311729845825743847505704561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (686085029203669206083085086651224948088279809786067735717765072419822999095403935742857066446123878471362525145449 : Int) * (58516128989376156089289 : Int) * (3158022887948181211070707468031756468725949841100692331241801997455163572042161800771342836716258092335608380909915885177311729845825743847505704561 : Int) = (40147040066561814276750011947995129812995572782140243488336207507702142668700163512328598164634340852933282443530078497159161021755995761 : Int) * 824478612746301244168006012439979699973845618996000439077708158916784845827173678488600224719145420246789850467912971069801 * 3830327238482207258786761 := rfl
  have hBridge15 : (q11EdgeS003G014082P03LogP5 * (q11EdgeS003G014082P03LogY ^ 2)) = N3.frac (40147040066561814276750011947995129812995572782140243488336207507702142668700163512328598164634340852933282443530078497159161021755995761) (3158022887948181211070707468031756468725949841100692331241801997455163572042161800771342836716258092335608380909915885177311729845825743847505704561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3158022887948181211070707468031756468725949841100692331241801997455163572042161800771342836716258092335608380909915885177311729845825743847505704561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3158022887948181211070707468031756468725949841100692331241801997455163572042161800771342836716258092335608380909915885177311729845825743847505704561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40147040066561814276750011947995129812995572782140243488336207507702142668700163512328598164634340852933282443530078497159161021755995761 : Int) * 3158022887948181211070707468031756468725949841100692331241801997455163572042161800771342836716258092335608380909915885177311729845825743847505704561 = (40147040066561814276750011947995129812995572782140243488336207507702142668700163512328598164634340852933282443530078497159161021755995761 : Int) * 3158022887948181211070707468031756468725949841100692331241801997455163572042161800771342836716258092335608380909915885177311729845825743847505704561 := rfl
  have hBridge19 : (q11EdgeS003G014082P03LogP5 * (q11EdgeS003G014082P03LogY ^ 2)) = q11EdgeS003G014082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P03LogY ^ 2) 5 q11EdgeS003G014082P03LogP5 q11EdgeS003G014082P03LogP6 q11EdgeS003G014082P03LogP5_exact hBridge19
def q11EdgeS003G014082P03LogPositive : QI := ⟨((625524849865 : Rat) / 549755813888), ((1251049699739 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G014082P03LogPositive_exact : logPos q11EdgeS003G014082P03LogArgument q11EdgeS003G014082P03LogK = q11EdgeS003G014082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G014082P03LogArgument q11EdgeS003G014082P03LogK q11EdgeS003G014082P03LogDown q11EdgeS003G014082P03LogUp q11EdgeS003G014082P03LogY q11EdgeS003G014082P03LogH0 q11EdgeS003G014082P03LogP6 q11EdgeS003G014082P03LogPositive
    q11EdgeS003G014082P03LogDown_exact q11EdgeS003G014082P03LogUp_exact q11EdgeS003G014082P03LogY_exact q11EdgeS003G014082P03LogH0_exact q11EdgeS003G014082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082P03LogDown = N3.frac (857610555043) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G014082P03LogUp = N3.frac (214402638761) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G014082P03LogY = N3.frac (-241901072733) (1957122182819) := rfl
  have hBridge7 : q11EdgeS003G014082P03LogH0 = N3.frac (319055682408698668674724250679190649082067983536126852542492120446799298382047293814328663566338131991021715963256401326336492) (317424265907325979004682314789392184489930563313460169044917641182962165643461866218111086516870986795014092430146493861873385) := rfl
  have hBridge8 : q11EdgeS003G014082P03LogP6 = N3.frac (40147040066561814276750011947995129812995572782140243488336207507702142668700163512328598164634340852933282443530078497159161021755995761) (3158022887948181211070707468031756468725949841100692331241801997455163572042161800771342836716258092335608380909915885177311729845825743847505704561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (857610555043 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 857610555042 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G014082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1957122182819 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1957122182818 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-241901072733 : Int) * 1 < (0 : Int) * 1957122182819 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 241901072732 rfl
  have hBridge16 : q11EdgeS003G014082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G014082P03LogY) = N3.frac (241901072733) (1957122182819) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-241901072733) (1957122182819))
  have hInt18 : (1957122182819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (317424265907325979004682314789392184489930563313460169044917641182962165643461866218111086516870986795014092430146493861873385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (621238072172264503593030016942260918375191660197781447365001948370079522976423535308576925994922305346068505482754530346889224331800372315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-241901072733 : Int) * (319055682408698668674724250679190649082067983536126852542492120446799298382047293814328663566338131991021715963256401326336492 : Int) * (621238072172264503593030016942260918375191660197781447365001948370079522976423535308576925994922305346068505482754530346889224331800372315 : Int) = (-77179911836223565282964739682265821853174806971423268289995752401280593534968991642425739042927447637231498216210153892769961419724072636 : Int) * 1957122182819 * 317424265907325979004682314789392184489930563313460169044917641182962165643461866218111086516870986795014092430146493861873385 := rfl
  have hBridge22 : (q11EdgeS003G014082P03LogY * q11EdgeS003G014082P03LogH0) = N3.frac (-77179911836223565282964739682265821853174806971423268289995752401280593534968991642425739042927447637231498216210153892769961419724072636) (621238072172264503593030016942260918375191660197781447365001948370079522976423535308576925994922305346068505482754530346889224331800372315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (621238072172264503593030016942260918375191660197781447365001948370079522976423535308576925994922305346068505482754530346889224331800372315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (621238072172264503593030016942260918375191660197781447365001948370079522976423535308576925994922305346068505482754530346889224331800372315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-77179911836223565282964739682265821853174806971423268289995752401280593534968991642425739042927447637231498216210153892769961419724072636 : Int) * (621238072172264503593030016942260918375191660197781447365001948370079522976423535308576925994922305346068505482754530346889224331800372315 : Int) = (-154359823672447130565929479364531643706349613942846536579991504802561187069937983284851478085854895274462996432420307785539922839448145272 : Int) * 1 * 621238072172264503593030016942260918375191660197781447365001948370079522976423535308576925994922305346068505482754530346889224331800372315 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G014082P03LogY * q11EdgeS003G014082P03LogH0)) = N3.frac (-154359823672447130565929479364531643706349613942846536579991504802561187069937983284851478085854895274462996432420307785539922839448145272) (621238072172264503593030016942260918375191660197781447365001948370079522976423535308576925994922305346068505482754530346889224331800372315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1957122182819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3158022887948181211070707468031756468725949841100692331241801997455163572042161800771342836716258092335608380909915885177311729845825743847505704561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6180636647853506659971665967984915881683554260924093176892089314158444013197848865025190290495922535817638728366764986599902899570275310134334723978978844137459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (241901072733 : Int) * (40147040066561814276750011947995129812995572782140243488336207507702142668700163512328598164634340852933282443530078497159161021755995761 : Int) * (6180636647853506659971665967984915881683554260924093176892089314158444013197848865025190290495922535817638728366764986599902899570275310134334723978978844137459 : Int) = (9711612059156034596600542431090588910423218740179502203478346569478036671401180976364792966819141995014927212768801483814497544201055725960500684813 : Int) * 1957122182819 * 3158022887948181211070707468031756468725949841100692331241801997455163572042161800771342836716258092335608380909915885177311729845825743847505704561 := rfl
  have hBridge32 : ((-q11EdgeS003G014082P03LogY) * q11EdgeS003G014082P03LogP6) = N3.frac (9711612059156034596600542431090588910423218740179502203478346569478036671401180976364792966819141995014927212768801483814497544201055725960500684813) (6180636647853506659971665967984915881683554260924093176892089314158444013197848865025190290495922535817638728366764986599902899570275310134334723978978844137459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1957122182819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1957122182819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3830327238482207258786761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-241901072733 : Int) * (-241901072733 : Int) * (3830327238482207258786761 : Int) = (58516128989376156089289 : Int) * 1957122182819 * 1957122182819 := rfl
  have hBridge37 : (q11EdgeS003G014082P03LogY * q11EdgeS003G014082P03LogY) = N3.frac (58516128989376156089289) (3830327238482207258786761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G014082P03LogY ^ 2) = (q11EdgeS003G014082P03LogY * q11EdgeS003G014082P03LogY) := pow_two q11EdgeS003G014082P03LogY
  have hBridge39 : (q11EdgeS003G014082P03LogY ^ 2) = N3.frac (58516128989376156089289) (3830327238482207258786761) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3830327238482207258786761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3830327238482207258786761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3830327238482207258786761 - (58516128989376156089289 : Int) * 1) * (3830327238482207258786761 : Int) = (3771811109492831102697472 : Int) * 1 * 3830327238482207258786761 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G014082P03LogY ^ 2)) = N3.frac (3771811109492831102697472) (3830327238482207258786761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6180636647853506659971665967984915881683554260924093176892089314158444013197848865025190290495922535817638728366764986599902899570275310134334723978978844137459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3830327238482207258786761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6086214707166899897363298292697785854864574245946170293358122007663444976830730051001624489410370860791649481377908645613938830570117851318246648156262884179968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3771811109492831102697472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (9711612059156034596600542431090588910423218740179502203478346569478036671401180976364792966819141995014927212768801483814497544201055725960500684813 : Int) * 3830327238482207258786761 * (6086214707166899897363298292697785854864574245946170293358122007663444976830730051001624489410370860791649481377908645613938830570117851318246648156262884179968 : Int) = (9711612059156034596600542431090588910423218740179502203478346569478036671401180976364792966819141995014927212768801483814497544201055725960500684813 : Int) * 6180636647853506659971665967984915881683554260924093176892089314158444013197848865025190290495922535817638728366764986599902899570275310134334723978978844137459 * (3771811109492831102697472 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G014082P03LogY) * q11EdgeS003G014082P03LogP6) / ((1 : Rat) - (q11EdgeS003G014082P03LogY ^ 2))) = N3.frac (9711612059156034596600542431090588910423218740179502203478346569478036671401180976364792966819141995014927212768801483814497544201055725960500684813) (6086214707166899897363298292697785854864574245946170293358122007663444976830730051001624489410370860791649481377908645613938830570117851318246648156262884179968) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6086214707166899897363298292697785854864574245946170293358122007663444976830730051001624489410370860791649481377908645613938830570117851318246648156262884179968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3043107353583449948681649146348892927432287122973085146679061003831722488415365025500812244705185430395824740688954322806969415285058925659123324078131442089984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (9711612059156034596600542431090588910423218740179502203478346569478036671401180976364792966819141995014927212768801483814497544201055725960500684813 : Int) * (3043107353583449948681649146348892927432287122973085146679061003831722488415365025500812244705185430395824740688954322806969415285058925659123324078131442089984 : Int) = (9711612059156034596600542431090588910423218740179502203478346569478036671401180976364792966819141995014927212768801483814497544201055725960500684813 : Int) * 1 * 6086214707166899897363298292697785854864574245946170293358122007663444976830730051001624489410370860791649481377908645613938830570117851318246648156262884179968 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G014082P03LogY) * q11EdgeS003G014082P03LogP6) / ((1 : Rat) - (q11EdgeS003G014082P03LogY ^ 2)))) = N3.frac (9711612059156034596600542431090588910423218740179502203478346569478036671401180976364792966819141995014927212768801483814497544201055725960500684813) (3043107353583449948681649146348892927432287122973085146679061003831722488415365025500812244705185430395824740688954322806969415285058925659123324078131442089984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G014082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G014082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G014082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G014082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((214402638761 : Int) * 1099511627776 - (857610555043 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G014082P03LogUp - q11EdgeS003G014082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (857610555043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (857610555043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (857610555043 : Int) = (1 : Int) * 1099511627776 * (857610555043 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G014082P03LogUp - q11EdgeS003G014082P03LogDown) / q11EdgeS003G014082P03LogDown) = N3.frac (1) (857610555043) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (621238072172264503593030016942260918375191660197781447365001948370079522976423535308576925994922305346068505482754530346889224331800372315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3043107353583449948681649146348892927432287122973085146679061003831722488415365025500812244705185430395824740688954322806969415285058925659123324078131442089984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (106508757375420748203857720122211252460130049304057980133767135134110287094537775892528428564681490063853865924113401298243929534977062398069316342734600473149440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-154359823672447130565929479364531643706349613942846536579991504802561187069937983284851478085854895274462996432420307785539922839448145272 : Int) * 3043107353583449948681649146348892927432287122973085146679061003831722488415365025500812244705185430395824740688954322806969415285058925659123324078131442089984 - (9711612059156034596600542431090588910423218740179502203478346569478036671401180976364792966819141995014927212768801483814497544201055725960500684813 : Int) * 621238072172264503593030016942260918375191660197781447365001948370079522976423535308576925994922305346068505482754530346889224331800372315) * (106508757375420748203857720122211252460130049304057980133767135134110287094537775892528428564681490063853865924113401298243929534977062398069316342734600473149440 : Int) = (-26464368081571296712817085233960140272962159849160272519109442873279593087505531391617984975139689057806114639231697960155121433282289892053024505723682365929927 : Int) * 621238072172264503593030016942260918375191660197781447365001948370079522976423535308576925994922305346068505482754530346889224331800372315 * 3043107353583449948681649146348892927432287122973085146679061003831722488415365025500812244705185430395824740688954322806969415285058925659123324078131442089984 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G014082P03LogY * q11EdgeS003G014082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G014082P03LogY) * q11EdgeS003G014082P03LogP6) / ((1 : Rat) - (q11EdgeS003G014082P03LogY ^ 2))))) = N3.frac (-26464368081571296712817085233960140272962159849160272519109442873279593087505531391617984975139689057806114639231697960155121433282289892053024505723682365929927) (106508757375420748203857720122211252460130049304057980133767135134110287094537775892528428564681490063853865924113401298243929534977062398069316342734600473149440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G014082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (106508757375420748203857720122211252460130049304057980133767135134110287094537775892528428564681490063853865924113401298243929534977062398069316342734600473149440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (10157466638128351993928691875668645139706616335302160275818551553164509496167924489262431007831715589890848724757518892120736077783304443175250658296070144000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-26464368081571296712817085233960140272962159849160272519109442873279593087505531391617984975139689057806114639231697960155121433282289892053024505723682365929927 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 106508757375420748203857720122211252460130049304057980133767135134110287094537775892528428564681490063853865924113401298243929534977062398069316342734600473149440) * (10157466638128351993928691875668645139706616335302160275818551553164509496167924489262431007831715589890848724757518892120736077783304443175250658296070144000000000000000000000 : Int) = (11557399909769158111340647295099386779289606665957496288353386355964269313299469674248261965676767764697003923347227701636861634061508911530294026015701291345866629873035007721 : Int) * 106508757375420748203857720122211252460130049304057980133767135134110287094537775892528428564681490063853865924113401298243929534977062398069316342734600473149440 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G014082P03LogY * q11EdgeS003G014082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G014082P03LogY) * q11EdgeS003G014082P03LogP6) / ((1 : Rat) - (q11EdgeS003G014082P03LogY ^ 2))))) + ((q11EdgeS003G014082P03LogK : Rat) * L2.lo)) = N3.frac (11557399909769158111340647295099386779289606665957496288353386355964269313299469674248261965676767764697003923347227701636861634061508911530294026015701291345866629873035007721) (10157466638128351993928691875668645139706616335302160275818551553164509496167924489262431007831715589890848724757518892120736077783304443175250658296070144000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (621238072172264503593030016942260918375191660197781447365001948370079522976423535308576925994922305346068505482754530346889224331800372315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3043107353583449948681649146348892927432287122973085146679061003831722488415365025500812244705185430395824740688954322806969415285058925659123324078131442089984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (106508757375420748203857720122211252460130049304057980133767135134110287094537775892528428564681490063853865924113401298243929534977062398069316342734600473149440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-154359823672447130565929479364531643706349613942846536579991504802561187069937983284851478085854895274462996432420307785539922839448145272 : Int) * 3043107353583449948681649146348892927432287122973085146679061003831722488415365025500812244705185430395824740688954322806969415285058925659123324078131442089984 + (9711612059156034596600542431090588910423218740179502203478346569478036671401180976364792966819141995014927212768801483814497544201055725960500684813 : Int) * 621238072172264503593030016942260918375191660197781447365001948370079522976423535308576925994922305346068505482754530346889224331800372315) * (106508757375420748203857720122211252460130049304057980133767135134110287094537775892528428564681490063853865924113401298243929534977062398069316342734600473149440 : Int) = (-26464368080891483868676162812198102302785818625430647207296877719036108827642068824619902306794153550128774699580653055261305329415275063958950604906447317993017 : Int) * 621238072172264503593030016942260918375191660197781447365001948370079522976423535308576925994922305346068505482754530346889224331800372315 * 3043107353583449948681649146348892927432287122973085146679061003831722488415365025500812244705185430395824740688954322806969415285058925659123324078131442089984 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G014082P03LogY * q11EdgeS003G014082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G014082P03LogY) * q11EdgeS003G014082P03LogP6) / ((1 : Rat) - (q11EdgeS003G014082P03LogY ^ 2))))) = N3.frac (-26464368080891483868676162812198102302785818625430647207296877719036108827642068824619902306794153550128774699580653055261305329415275063958950604906447317993017) (106508757375420748203857720122211252460130049304057980133767135134110287094537775892528428564681490063853865924113401298243929534977062398069316342734600473149440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (106508757375420748203857720122211252460130049304057980133767135134110287094537775892528428564681490063853865924113401298243929534977062398069316342734600473149440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (857610555043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (106508757375420748203857720122211252460130049304057980133767135134110287094537775892528428564681490063853865924113401298243929534977062398069316342734600473149440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-26464368080891483868676162812198102302785818625430647207296877719036108827642068824619902306794153550128774699580653055261305329415275063958950604906447317993017 : Int) * 857610555043 + (1 : Int) * 106508757375420748203857720122211252460130049304057980133767135134110287094537775892528428564681490063853865924113401298243929534977062398069316342734600473149440) * (106508757375420748203857720122211252460130049304057980133767135134110287094537775892528428564681490063853865924113401298243929534977062398069316342734600473149440 : Int) = (-26464368080767291417045153591720721023771961505327298907042324528254983998866469252554016300652711727155176279169433729903968781350193871052948449763765773370937 : Int) * 106508757375420748203857720122211252460130049304057980133767135134110287094537775892528428564681490063853865924113401298243929534977062398069316342734600473149440 * 857610555043 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G014082P03LogY * q11EdgeS003G014082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G014082P03LogY) * q11EdgeS003G014082P03LogP6) / ((1 : Rat) - (q11EdgeS003G014082P03LogY ^ 2))))) + ((q11EdgeS003G014082P03LogUp - q11EdgeS003G014082P03LogDown) / q11EdgeS003G014082P03LogDown)) = N3.frac (-26464368080767291417045153591720721023771961505327298907042324528254983998866469252554016300652711727155176279169433729903968781350193871052948449763765773370937) (106508757375420748203857720122211252460130049304057980133767135134110287094537775892528428564681490063853865924113401298243929534977062398069316342734600473149440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G014082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (106508757375420748203857720122211252460130049304057980133767135134110287094537775892528428564681490063853865924113401298243929534977062398069316342734600473149440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (10157466638128351993928691875668645139706616335302160275818551553164509496167924489262431007831715589890848724757518892120736077783304443175250658296070144000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-26464368080767291417045153591720721023771961505327298907042324528254983998866469252554016300652711727155176279169433729903968781350193871052948449763765773370937 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 106508757375420748203857720122211252460130049304057980133767135134110287094537775892528428564681490063853865924113401298243929534977062398069316342734600473149440) * (10157466638128351993928691875668645139706616335302160275818551553164509496167924489262431007831715589890848724757518892120736077783304443175250658296070144000000000000000000000 : Int) = (11557399909845834031444192403607521692314310052653109779124429985003339924195255617215885604657256816748166186949639659413776267219269800926633815885951107988163290552420116759 : Int) * 106508757375420748203857720122211252460130049304057980133767135134110287094537775892528428564681490063853865924113401298243929534977062398069316342734600473149440 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G014082P03LogY * q11EdgeS003G014082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G014082P03LogY) * q11EdgeS003G014082P03LogP6) / ((1 : Rat) - (q11EdgeS003G014082P03LogY ^ 2))))) + ((q11EdgeS003G014082P03LogUp - q11EdgeS003G014082P03LogDown) / q11EdgeS003G014082P03LogDown)) + ((q11EdgeS003G014082P03LogK : Rat) * L2.hi)) = N3.frac (11557399909845834031444192403607521692314310052653109779124429985003339924195255617215885604657256816748166186949639659413776267219269800926633815885951107988163290552420116759) (10157466638128351993928691875668645139706616335302160275818551553164509496167924489262431007831715589890848724757518892120736077783304443175250658296070144000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (10157466638128351993928691875668645139706616335302160275818551553164509496167924489262431007831715589890848724757518892120736077783304443175250658296070144000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1251049699730 : Int) * 10157466638128351993928691875668645139706616335302160275818551553164509496167924489262431007831715589890848724757518892120736077783304443175250658296070144000000000000000000000 ≤ (11557399909769158111340647295099386779289606665957496288353386355964269313299469674248261965676767764697003923347227701636861634061508911530294026015701291345866629873035007721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 515228197032198981269190390243203631626417753777202418117982286730108941177061502423299324621610607021233636215861893671961781831375851628831491661178901100029548749438058496 rfl
  have hInt115 : (11557399909769158111340647295099386779289606665957496288353386355964269313299469674248261965676767764697003923347227701636861634061508911530294026015701291345866629873035007721 : Int) * 1099511627776 < ((1251049699730 : Int)+1) * 10157466638128351993928691875668645139706616335302160275818551553164509496167924489262431007831715589890848724757518892120736077783304443175250658296070144000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9642238441096153012659501485425441508080198581524957857700569266434400554990862986839131683210104982869615088541656998448774295951928591546419166634891242899970451250561941503 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G014082P03LogY * q11EdgeS003G014082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G014082P03LogY) * q11EdgeS003G014082P03LogP6) / ((1 : Rat) - (q11EdgeS003G014082P03LogY ^ 2))))) + ((q11EdgeS003G014082P03LogK : Rat) * L2.lo))) = N3.frac (1251049699730) 1099511627776 := root129_rdn_cert (1251049699730 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (10157466638128351993928691875668645139706616335302160275818551553164509496167924489262431007831715589890848724757518892120736077783304443175250658296070144000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1251049699739 : Int)-1) * 10157466638128351993928691875668645139706616335302160275818551553164509496167924489262431007831715589890848724757518892120736077783304443175250658296070144000000000000000000000 < (11557399909845834031444192403607521692314310052653109779124429985003339924195255617215885604657256816748166186949639659413776267219269800926633815885951107988163290552420116759 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3561560816276787753861620542501846919247458147975654102632399949642356623024632950297933987288497974087213213178101334989651667124000682862997957429753863779884833896067497983 rfl
  have hInt119 : (11557399909845834031444192403607521692314310052653109779124429985003339924195255617215885604657256816748166186949639659413776267219269800926633815885951107988163290552420116759 : Int) * 1099511627776 ≤ (1251049699739 : Int) * 10157466638128351993928691875668645139706616335302160275818551553164509496167924489262431007831715589890848724757518892120736077783304443175250658296070144000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6595905821851564240067071333166798220459158187326506173186151603522152873143291538964497020543217615803635511579417557131084410659303760312252700866316280220115166103932502016 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G014082P03LogY * q11EdgeS003G014082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G014082P03LogY) * q11EdgeS003G014082P03LogP6) / ((1 : Rat) - (q11EdgeS003G014082P03LogY ^ 2))))) + ((q11EdgeS003G014082P03LogUp - q11EdgeS003G014082P03LogDown) / q11EdgeS003G014082P03LogDown)) + ((q11EdgeS003G014082P03LogK : Rat) * L2.hi))) = N3.frac (1251049699739) 1099511627776 := root129_rup_cert (1251049699739 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G014082P03LogPositive.lo = N3.frac (625524849865) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G014082P03LogPositive.hi = N3.frac (1251049699739) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1251049699730 : Int) * 549755813888 = (625524849865 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G014082P03LogY * q11EdgeS003G014082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G014082P03LogY) * q11EdgeS003G014082P03LogP6) / ((1 : Rat) - (q11EdgeS003G014082P03LogY ^ 2))))) + ((q11EdgeS003G014082P03LogK : Rat) * L2.lo))) = q11EdgeS003G014082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1251049699739 : Int) * 1099511627776 = (1251049699739 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G014082P03LogY * q11EdgeS003G014082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G014082P03LogY) * q11EdgeS003G014082P03LogP6) / ((1 : Rat) - (q11EdgeS003G014082P03LogY ^ 2))))) + ((q11EdgeS003G014082P03LogUp - q11EdgeS003G014082P03LogDown) / q11EdgeS003G014082P03LogDown)) + ((q11EdgeS003G014082P03LogK : Rat) * L2.hi))) = q11EdgeS003G014082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G014082P03LogValue : QI := ⟨((625524849865 : Rat) / 549755813888), ((1251049699739 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G014082P03LogValue_exact : logI q11EdgeS003G014082P03LogArgument = q11EdgeS003G014082P03LogValue := by
  refine q11LogI082_exact q11EdgeS003G014082P03LogArgument q11EdgeS003G014082P03LogK q11EdgeS003G014082P03LogPositive q11EdgeS003G014082P03LogValue q11EdgeS003G014082P03LogK_exact q11EdgeS003G014082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082P03LogArgument = N3.frac (8021151213287959954322413741687383511681) (2570907323637402479324726582239876562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2570907323637402479324726582239876562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2570907323637402479324726582239876562499 rfl
  have hInt7 : (0 : Int) * 2570907323637402479324726582239876562500 < (8021151213287959954322413741687383511681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8021151213287959954322413741687383511680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G014082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G014082P03LogPositive.lo = N3.frac (625524849865) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G014082P03LogPositive.hi = N3.frac (1251049699739) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G014082P03LogValue.lo = N3.frac (625524849865) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G014082P03LogValue.hi = N3.frac (1251049699739) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (625524849865 : Int) * 549755813888 = (625524849865 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G014082P03LogPositive.lo = q11EdgeS003G014082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1251049699739 : Int) * 1099511627776 = (1251049699739 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G014082P03LogPositive.hi = q11EdgeS003G014082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G014082P03AtanMagnitude : Rat := ((88524169702621273791 : Rat) / 13587589622500000000)
def q11EdgeS003G014082P03AtanReduced : Rat := ((13587589622500000000 : Rat) / 88524169702621273791)
def q11EdgeS003G014082P03AtanRatio : Rat := ((-34173811212621273791 : Rat) / 367684268432985095164)
def q11EdgeS003G014082P03AtanDown : Rat := ((-51096152351 : Rat) / 549755813888)
def q11EdgeS003G014082P03AtanUp : Rat := ((-102192304701 : Rat) / 1099511627776)
def q11EdgeS003G014082P03AtanIndex : Nat := 1
theorem q11EdgeS003G014082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G014082P03AtanArgument = q11EdgeS003G014082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G014082P03AtanArgument = N3.frac (88524169702621273791) (13587589622500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13587589622500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13587589622499999999 rfl
  have hInt5 : (0 : Int) * 13587589622500000000 ≤ (88524169702621273791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88524169702621273791 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G014082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G014082P03AtanMagnitude = N3.frac (88524169702621273791) (13587589622500000000) := rfl
  have hInt8 : (13587589622500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13587589622500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (88524169702621273791 : Int) * 13587589622500000000 = (88524169702621273791 : Int) * 13587589622500000000 := rfl
  have hBridge11 : q11EdgeS003G014082P03AtanArgument = q11EdgeS003G014082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G014082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G014082P03AtanMagnitude = q11EdgeS003G014082P03AtanReduced := by
  have hBridge1 : q11EdgeS003G014082P03AtanMagnitude = N3.frac (88524169702621273791) (13587589622500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13587589622500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13587589622499999999 rfl
  have hInt5 : (1 : Int) * 13587589622500000000 < (88524169702621273791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74936580080121273790 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G014082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (13587589622500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (88524169702621273791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (88524169702621273791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 13587589622500000000 * (88524169702621273791 : Int) = (13587589622500000000 : Int) * 1 * (88524169702621273791 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G014082P03AtanMagnitude) = N3.frac (13587589622500000000) (88524169702621273791) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G014082P03AtanReduced = N3.frac (13587589622500000000) (88524169702621273791) := rfl
  have hInt14 : (88524169702621273791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (88524169702621273791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (13587589622500000000 : Int) * 88524169702621273791 = (13587589622500000000 : Int) * 88524169702621273791 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G014082P03AtanMagnitude) = q11EdgeS003G014082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G014082P03AtanIndex_exact : atIdx q11EdgeS003G014082P03AtanReduced = q11EdgeS003G014082P03AtanIndex := by
  have hBridge1 : q11EdgeS003G014082P03AtanReduced = N3.frac (13587589622500000000) (88524169702621273791) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (88524169702621273791 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88524169702621273790 rfl
  have hInt12 : (1 : Int) * 88524169702621273791 ≤ (13587589622500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20176547277378726209 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G014082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (88524169702621273791 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88524169702621273790 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (13587589622500000000 : Int) * 8 < (3 : Int) * 88524169702621273791 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156871792127863821372 rfl
  have hBridge25 : q11EdgeS003G014082P03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G014082P03AtanIndex]
theorem q11EdgeS003G014082P03AtanRatio_exact : (q11EdgeS003G014082P03AtanReduced - (q11EdgeS003G014082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G014082P03AtanReduced * ((q11EdgeS003G014082P03AtanIndex : Rat) / 4)) = q11EdgeS003G014082P03AtanRatio := by
  have hBridge1 : q11EdgeS003G014082P03AtanReduced = N3.frac (13587589622500000000) (88524169702621273791) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G014082P03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G014082P03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G014082P03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G014082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (88524169702621273791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (354096678810485095164 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((13587589622500000000 : Int) * 4 - (1 : Int) * 88524169702621273791) * (354096678810485095164 : Int) = (-34173811212621273791 : Int) * 88524169702621273791 * 4 := rfl
  have hBridge16 : (q11EdgeS003G014082P03AtanReduced - ((q11EdgeS003G014082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-34173811212621273791) (354096678810485095164) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (88524169702621273791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88524169702621273791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13587589622500000000 : Int) * (1 : Int) * (88524169702621273791 : Int) = (3396897405625000000 : Int) * 88524169702621273791 * 4 := rfl
  have hBridge22 : (q11EdgeS003G014082P03AtanReduced * ((q11EdgeS003G014082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (3396897405625000000) (88524169702621273791) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (88524169702621273791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (88524169702621273791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 88524169702621273791 + (3396897405625000000 : Int) * 1) * (88524169702621273791 : Int) = (91921067108246273791 : Int) * 1 * 88524169702621273791 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G014082P03AtanReduced * ((q11EdgeS003G014082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (91921067108246273791) (88524169702621273791) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (354096678810485095164 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (88524169702621273791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (367684268432985095164 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (91921067108246273791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-34173811212621273791 : Int) * 88524169702621273791 * (367684268432985095164 : Int) = (-34173811212621273791 : Int) * 354096678810485095164 * (91921067108246273791 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G014082P03AtanReduced - ((q11EdgeS003G014082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G014082P03AtanReduced * ((q11EdgeS003G014082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-34173811212621273791) (367684268432985095164) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G014082P03AtanRatio = N3.frac (-34173811212621273791) (367684268432985095164) := rfl
  have hInt35 : (367684268432985095164 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (367684268432985095164 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-34173811212621273791 : Int) * 367684268432985095164 = (-34173811212621273791 : Int) * 367684268432985095164 := rfl
  have hBridge38 : ((q11EdgeS003G014082P03AtanReduced - ((q11EdgeS003G014082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G014082P03AtanReduced * ((q11EdgeS003G014082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G014082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G014082P03AtanDown_exact : rdn q11EdgeS003G014082P03AtanRatio = q11EdgeS003G014082P03AtanDown := by
  have hBridge1 : q11EdgeS003G014082P03AtanRatio = N3.frac (-34173811212621273791) (367684268432985095164) := rfl
  have hInt2 : 0 < (367684268432985095164 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-102192304702 : Int) * 367684268432985095164 ≤ (-34173811212621273791 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 136635730674978242312 rfl
  have hInt4 : (-34173811212621273791 : Int) * 1099511627776 < ((-102192304702 : Int)+1) * 367684268432985095164 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 231048537758006852851 rfl
  have hBridge5 : (rdn q11EdgeS003G014082P03AtanRatio) = N3.frac (-102192304702) 1099511627776 := root129_rdn_cert (-102192304702 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G014082P03AtanDown = N3.frac (-51096152351) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-102192304702 : Int) * 549755813888 = (-51096152351 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G014082P03AtanRatio) = q11EdgeS003G014082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G014082P03AtanUp_exact : rup q11EdgeS003G014082P03AtanRatio = q11EdgeS003G014082P03AtanUp := by
  have hBridge1 : q11EdgeS003G014082P03AtanRatio = N3.frac (-34173811212621273791) (367684268432985095164) := rfl
  have hInt2 : 0 < (367684268432985095164 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-102192304701 : Int)-1) * 367684268432985095164 < (-34173811212621273791 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136635730674978242311 rfl
  have hInt4 : (-34173811212621273791 : Int) * 1099511627776 ≤ (-102192304701 : Int) * 367684268432985095164 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 231048537758006852852 rfl
  have hBridge5 : (rup q11EdgeS003G014082P03AtanRatio) = N3.frac (-102192304701) 1099511627776 := root129_rup_cert (-102192304701 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G014082P03AtanUp = N3.frac (-102192304701) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-102192304701 : Int) * 1099511627776 = (-102192304701 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G014082P03AtanRatio) = q11EdgeS003G014082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G014082P03AtanH0 : Rat := ((8712758132813356433524431161000499521521733977812853301277870904452441751655971956703830631305298101716732148163952331397 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G014082P03AtanH1 : Rat := ((9587329697801395140949760588332275619018078819172830086299045470643627983819061026413936519151163 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G014082P03AtanH2 : Rat := ((19014379792430298630215840915882607395631445698226397312424053108164397317 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G014082P03AtanH3 : Rat := ((8982712348366006291338553951890402604884355509439 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G014082P03AtanH4 : Rat := ((3301048652874540804997175 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G014082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G014082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G014082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G014082P03AtanP1 : Rat := ((2610816785076602827201 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G014082P03AtanP2 : Rat := ((6816364285237728119075518730705186265494401 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G014082P03AtanP3 : Rat := ((17796278289095341064029976547018355901701896690690971108636001601 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G014082P03AtanP4 : Rat := ((46462822069064444145869700846253913061382451715305129552387885640303399814448962348801 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G014082P03AtanP5 : Rat := ((121305915739941063552958956294967593324375192213181830486895073546455076408759147003281724750623958092536001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G014082P03AtanP6 : Rat := ((316707520942926199736702750856254277723641415205098375282607909064074887750343186482699805643399515952122866506269985852474563201 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G014082P03AtanH6_exact : hsum (-q11EdgeS003G014082P03AtanDown ^ 2) 6 0 = q11EdgeS003G014082P03AtanH6 := by
  have hBridge1 : q11EdgeS003G014082P03AtanDown = N3.frac (-51096152351) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-51096152351 : Int) * (-51096152351 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2610816785076602827201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G014082P03AtanDown * q11EdgeS003G014082P03AtanDown) = N3.frac (2610816785076602827201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P03AtanDown ^ 2) = (q11EdgeS003G014082P03AtanDown * q11EdgeS003G014082P03AtanDown) := pow_two q11EdgeS003G014082P03AtanDown
  have hBridge8 : (q11EdgeS003G014082P03AtanDown ^ 2) = N3.frac (2610816785076602827201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P03AtanDown ^ 2)) = N3.frac (-2610816785076602827201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2610816785076602827201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G014082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G014082P03AtanH5_exact : hsum (-q11EdgeS003G014082P03AtanDown ^ 2) 5 1 = q11EdgeS003G014082P03AtanH5 := by
  have hBridge1 : q11EdgeS003G014082P03AtanDown = N3.frac (-51096152351) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-51096152351 : Int) * (-51096152351 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2610816785076602827201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G014082P03AtanDown * q11EdgeS003G014082P03AtanDown) = N3.frac (2610816785076602827201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P03AtanDown ^ 2) = (q11EdgeS003G014082P03AtanDown * q11EdgeS003G014082P03AtanDown) := pow_two q11EdgeS003G014082P03AtanDown
  have hBridge8 : (q11EdgeS003G014082P03AtanDown ^ 2) = N3.frac (2610816785076602827201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P03AtanDown ^ 2)) = N3.frac (-2610816785076602827201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2610816785076602827201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2610816785076602827201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G014082P03AtanDown ^ 2)) * q11EdgeS003G014082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G014082P03AtanDown ^ 2)) * q11EdgeS003G014082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G014082P03AtanDown ^ 2)) * q11EdgeS003G014082P03AtanH6)) = q11EdgeS003G014082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082P03AtanDown ^ 2) 5 0 q11EdgeS003G014082P03AtanH6 q11EdgeS003G014082P03AtanH5 q11EdgeS003G014082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_75a3a906e81b3865 : q11EdgeS003G014082P03AtanH4 = N3.frac (3301048652874540804997175) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G014082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P03AtanH4_exact : hsum (-q11EdgeS003G014082P03AtanDown ^ 2) 4 2 = q11EdgeS003G014082P03AtanH4 := by
  have hBridge1 : q11EdgeS003G014082P03AtanDown = N3.frac (-51096152351) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-51096152351 : Int) * (-51096152351 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2610816785076602827201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G014082P03AtanDown * q11EdgeS003G014082P03AtanDown) = N3.frac (2610816785076602827201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P03AtanDown ^ 2) = (q11EdgeS003G014082P03AtanDown * q11EdgeS003G014082P03AtanDown) := pow_two q11EdgeS003G014082P03AtanDown
  have hBridge8 : (q11EdgeS003G014082P03AtanDown ^ 2) = N3.frac (2610816785076602827201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P03AtanDown ^ 2)) = N3.frac (-2610816785076602827201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2610816785076602827201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P03AtanH4 = N3.frac (3301048652874540804997175) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_75a3a906e81b3865
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2610816785076602827201 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2610816785076602827201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G014082P03AtanDown ^ 2)) * q11EdgeS003G014082P03AtanH5) = N3.frac (-2610816785076602827201) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2610816785076602827201 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3301048652874540804997175 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G014082P03AtanDown ^ 2)) * q11EdgeS003G014082P03AtanH5)) = N3.frac (3301048652874540804997175) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3301048652874540804997175 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3301048652874540804997175 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G014082P03AtanDown ^ 2)) * q11EdgeS003G014082P03AtanH5)) = q11EdgeS003G014082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082P03AtanDown ^ 2) 4 1 q11EdgeS003G014082P03AtanH5 q11EdgeS003G014082P03AtanH4 q11EdgeS003G014082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ec9906db5183ac89 : q11EdgeS003G014082P03AtanH3 = N3.frac (8982712348366006291338553951890402604884355509439) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G014082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P03AtanH3_exact : hsum (-q11EdgeS003G014082P03AtanDown ^ 2) 3 3 = q11EdgeS003G014082P03AtanH3 := by
  have hBridge1 : q11EdgeS003G014082P03AtanDown = N3.frac (-51096152351) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-51096152351 : Int) * (-51096152351 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2610816785076602827201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G014082P03AtanDown * q11EdgeS003G014082P03AtanDown) = N3.frac (2610816785076602827201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P03AtanDown ^ 2) = (q11EdgeS003G014082P03AtanDown * q11EdgeS003G014082P03AtanDown) := pow_two q11EdgeS003G014082P03AtanDown
  have hBridge8 : (q11EdgeS003G014082P03AtanDown ^ 2) = N3.frac (2610816785076602827201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P03AtanDown ^ 2)) = N3.frac (-2610816785076602827201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2610816785076602827201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P03AtanH3 = N3.frac (8982712348366006291338553951890402604884355509439) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ec9906db5183ac89
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082P03AtanH4 = N3.frac (3301048652874540804997175) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_75a3a906e81b3865
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2610816785076602827201 : Int) * (3301048652874540804997175 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-8618433231279359292392278648799797033818157175 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082P03AtanDown ^ 2)) * q11EdgeS003G014082P03AtanH4) = N3.frac (-8618433231279359292392278648799797033818157175) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-8618433231279359292392278648799797033818157175 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8982712348366006291338553951890402604884355509439 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G014082P03AtanDown ^ 2)) * q11EdgeS003G014082P03AtanH4)) = N3.frac (8982712348366006291338553951890402604884355509439) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8982712348366006291338553951890402604884355509439 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8982712348366006291338553951890402604884355509439 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G014082P03AtanDown ^ 2)) * q11EdgeS003G014082P03AtanH4)) = q11EdgeS003G014082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082P03AtanDown ^ 2) 3 2 q11EdgeS003G014082P03AtanH4 q11EdgeS003G014082P03AtanH3 q11EdgeS003G014082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ba9f3920aff91951 : q11EdgeS003G014082P03AtanH2 = N3.frac (19014379792430298630215840915882607395631445698226397312424053108164397317) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G014082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P03AtanH2_exact : hsum (-q11EdgeS003G014082P03AtanDown ^ 2) 2 4 = q11EdgeS003G014082P03AtanH2 := by
  have hBridge1 : q11EdgeS003G014082P03AtanDown = N3.frac (-51096152351) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-51096152351 : Int) * (-51096152351 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2610816785076602827201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G014082P03AtanDown * q11EdgeS003G014082P03AtanDown) = N3.frac (2610816785076602827201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P03AtanDown ^ 2) = (q11EdgeS003G014082P03AtanDown * q11EdgeS003G014082P03AtanDown) := pow_two q11EdgeS003G014082P03AtanDown
  have hBridge8 : (q11EdgeS003G014082P03AtanDown ^ 2) = N3.frac (2610816785076602827201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P03AtanDown ^ 2)) = N3.frac (-2610816785076602827201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2610816785076602827201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P03AtanH2 = N3.frac (19014379792430298630215840915882607395631445698226397312424053108164397317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ba9f3920aff91951
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082P03AtanH3 = N3.frac (8982712348366006291338553951890402604884355509439) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ec9906db5183ac89
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2610816785076602827201 : Int) * (8982712348366006291338553951890402604884355509439 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-23452216174628837710660466869861431712605674525982843697292808041450239 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082P03AtanDown ^ 2)) * q11EdgeS003G014082P03AtanH3) = N3.frac (-23452216174628837710660466869861431712605674525982843697292808041450239) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-23452216174628837710660466869861431712605674525982843697292808041450239 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19014379792430298630215840915882607395631445698226397312424053108164397317 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G014082P03AtanDown ^ 2)) * q11EdgeS003G014082P03AtanH3)) = N3.frac (19014379792430298630215840915882607395631445698226397312424053108164397317) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19014379792430298630215840915882607395631445698226397312424053108164397317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19014379792430298630215840915882607395631445698226397312424053108164397317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G014082P03AtanDown ^ 2)) * q11EdgeS003G014082P03AtanH3)) = q11EdgeS003G014082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082P03AtanDown ^ 2) 2 3 q11EdgeS003G014082P03AtanH3 q11EdgeS003G014082P03AtanH2 q11EdgeS003G014082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3d4b98657d2dc491 : q11EdgeS003G014082P03AtanH1 = N3.frac (9587329697801395140949760588332275619018078819172830086299045470643627983819061026413936519151163) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G014082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P03AtanH1_exact : hsum (-q11EdgeS003G014082P03AtanDown ^ 2) 1 5 = q11EdgeS003G014082P03AtanH1 := by
  have hBridge1 : q11EdgeS003G014082P03AtanDown = N3.frac (-51096152351) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-51096152351 : Int) * (-51096152351 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2610816785076602827201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G014082P03AtanDown * q11EdgeS003G014082P03AtanDown) = N3.frac (2610816785076602827201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P03AtanDown ^ 2) = (q11EdgeS003G014082P03AtanDown * q11EdgeS003G014082P03AtanDown) := pow_two q11EdgeS003G014082P03AtanDown
  have hBridge8 : (q11EdgeS003G014082P03AtanDown ^ 2) = N3.frac (2610816785076602827201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P03AtanDown ^ 2)) = N3.frac (-2610816785076602827201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2610816785076602827201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P03AtanH1 = N3.frac (9587329697801395140949760588332275619018078819172830086299045470643627983819061026413936519151163) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3d4b98657d2dc491
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082P03AtanH2 = N3.frac (19014379792430298630215840915882607395631445698226397312424053108164397317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ba9f3920aff91951
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2610816785076602827201 : Int) * (19014379792430298630215840915882607395631445698226397312424053108164397317 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-49643061919898394855903750049883335537091975053474403110458658398027419605313330134974459019717 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082P03AtanDown ^ 2)) * q11EdgeS003G014082P03AtanH2) = N3.frac (-49643061919898394855903750049883335537091975053474403110458658398027419605313330134974459019717) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-49643061919898394855903750049883335537091975053474403110458658398027419605313330134974459019717 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9587329697801395140949760588332275619018078819172830086299045470643627983819061026413936519151163 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G014082P03AtanDown ^ 2)) * q11EdgeS003G014082P03AtanH2)) = N3.frac (9587329697801395140949760588332275619018078819172830086299045470643627983819061026413936519151163) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9587329697801395140949760588332275619018078819172830086299045470643627983819061026413936519151163 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9587329697801395140949760588332275619018078819172830086299045470643627983819061026413936519151163 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G014082P03AtanDown ^ 2)) * q11EdgeS003G014082P03AtanH2)) = q11EdgeS003G014082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082P03AtanDown ^ 2) 1 4 q11EdgeS003G014082P03AtanH2 q11EdgeS003G014082P03AtanH1 q11EdgeS003G014082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b1e12f925b26f2f8 : q11EdgeS003G014082P03AtanH0 = N3.frac (8712758132813356433524431161000499521521733977812853301277870904452441751655971956703830631305298101716732148163952331397) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G014082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P03AtanH0_exact : hsum (-q11EdgeS003G014082P03AtanDown ^ 2) 0 6 = q11EdgeS003G014082P03AtanH0 := by
  have hBridge1 : q11EdgeS003G014082P03AtanDown = N3.frac (-51096152351) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-51096152351 : Int) * (-51096152351 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2610816785076602827201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G014082P03AtanDown * q11EdgeS003G014082P03AtanDown) = N3.frac (2610816785076602827201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G014082P03AtanDown ^ 2) = (q11EdgeS003G014082P03AtanDown * q11EdgeS003G014082P03AtanDown) := pow_two q11EdgeS003G014082P03AtanDown
  have hBridge8 : (q11EdgeS003G014082P03AtanDown ^ 2) = N3.frac (2610816785076602827201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G014082P03AtanDown ^ 2)) = N3.frac (-2610816785076602827201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2610816785076602827201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G014082P03AtanH0 = N3.frac (8712758132813356433524431161000499521521733977812853301277870904452441751655971956703830631305298101716732148163952331397) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b1e12f925b26f2f8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G014082P03AtanH1 = N3.frac (9587329697801395140949760588332275619018078819172830086299045470643627983819061026413936519151163) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3d4b98657d2dc491
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2610816785076602827201 : Int) * (9587329697801395140949760588332275619018078819172830086299045470643627983819061026413936519151163 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-25030761299083276590568771607348275892749002805564151806342640873089508391249468483397053377980790788545674966487184763 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G014082P03AtanDown ^ 2)) * q11EdgeS003G014082P03AtanH1) = N3.frac (-25030761299083276590568771607348275892749002805564151806342640873089508391249468483397053377980790788545674966487184763) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-25030761299083276590568771607348275892749002805564151806342640873089508391249468483397053377980790788545674966487184763 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8712758132813356433524431161000499521521733977812853301277870904452441751655971956703830631305298101716732148163952331397 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G014082P03AtanDown ^ 2)) * q11EdgeS003G014082P03AtanH1)) = N3.frac (8712758132813356433524431161000499521521733977812853301277870904452441751655971956703830631305298101716732148163952331397) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8712758132813356433524431161000499521521733977812853301277870904452441751655971956703830631305298101716732148163952331397 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8712758132813356433524431161000499521521733977812853301277870904452441751655971956703830631305298101716732148163952331397 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G014082P03AtanDown ^ 2)) * q11EdgeS003G014082P03AtanH1)) = q11EdgeS003G014082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G014082P03AtanDown ^ 2) 0 5 q11EdgeS003G014082P03AtanH1 q11EdgeS003G014082P03AtanH0 q11EdgeS003G014082P03AtanH1_exact hBridge33
theorem q11EdgeS003G014082P03AtanP0_exact : (q11EdgeS003G014082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G014082P03AtanP0 := by
  have hBridge1 : q11EdgeS003G014082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G014082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d98100c64ea5635a : q11EdgeS003G014082P03AtanP1 = N3.frac (2610816785076602827201) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G014082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P03AtanP1_exact : (q11EdgeS003G014082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G014082P03AtanP1 := by
  have hBridge1 : q11EdgeS003G014082P03AtanP1 = N3.frac (2610816785076602827201) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d98100c64ea5635a
  have hBridge2 : q11EdgeS003G014082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G014082P03AtanDown = N3.frac (-51096152351) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-51096152351 : Int) * (-51096152351 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2610816785076602827201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G014082P03AtanDown * q11EdgeS003G014082P03AtanDown) = N3.frac (2610816785076602827201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P03AtanDown ^ 2) = (q11EdgeS003G014082P03AtanDown * q11EdgeS003G014082P03AtanDown) := pow_two q11EdgeS003G014082P03AtanDown
  have hBridge10 : (q11EdgeS003G014082P03AtanDown ^ 2) = N3.frac (2610816785076602827201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2610816785076602827201 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2610816785076602827201 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P03AtanP0 * (q11EdgeS003G014082P03AtanDown ^ 2)) = N3.frac (2610816785076602827201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2610816785076602827201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2610816785076602827201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082P03AtanP0 * (q11EdgeS003G014082P03AtanDown ^ 2)) = q11EdgeS003G014082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P03AtanDown ^ 2) 0 q11EdgeS003G014082P03AtanP0 q11EdgeS003G014082P03AtanP1 q11EdgeS003G014082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_dae76019a0dd7ef5 : q11EdgeS003G014082P03AtanP2 = N3.frac (6816364285237728119075518730705186265494401) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G014082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P03AtanP2_exact : (q11EdgeS003G014082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G014082P03AtanP2 := by
  have hBridge1 : q11EdgeS003G014082P03AtanP2 = N3.frac (6816364285237728119075518730705186265494401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_dae76019a0dd7ef5
  have hBridge2 : q11EdgeS003G014082P03AtanP1 = N3.frac (2610816785076602827201) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d98100c64ea5635a
  have hBridge3 : q11EdgeS003G014082P03AtanDown = N3.frac (-51096152351) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-51096152351 : Int) * (-51096152351 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2610816785076602827201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G014082P03AtanDown * q11EdgeS003G014082P03AtanDown) = N3.frac (2610816785076602827201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P03AtanDown ^ 2) = (q11EdgeS003G014082P03AtanDown * q11EdgeS003G014082P03AtanDown) := pow_two q11EdgeS003G014082P03AtanDown
  have hBridge10 : (q11EdgeS003G014082P03AtanDown ^ 2) = N3.frac (2610816785076602827201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2610816785076602827201 : Int) * (2610816785076602827201 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (6816364285237728119075518730705186265494401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P03AtanP1 * (q11EdgeS003G014082P03AtanDown ^ 2)) = N3.frac (6816364285237728119075518730705186265494401) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6816364285237728119075518730705186265494401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (6816364285237728119075518730705186265494401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082P03AtanP1 * (q11EdgeS003G014082P03AtanDown ^ 2)) = q11EdgeS003G014082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P03AtanDown ^ 2) 1 q11EdgeS003G014082P03AtanP1 q11EdgeS003G014082P03AtanP2 q11EdgeS003G014082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6f834acb7d6773c4 : q11EdgeS003G014082P03AtanP3 = N3.frac (17796278289095341064029976547018355901701896690690971108636001601) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G014082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P03AtanP3_exact : (q11EdgeS003G014082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G014082P03AtanP3 := by
  have hBridge1 : q11EdgeS003G014082P03AtanP3 = N3.frac (17796278289095341064029976547018355901701896690690971108636001601) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6f834acb7d6773c4
  have hBridge2 : q11EdgeS003G014082P03AtanP2 = N3.frac (6816364285237728119075518730705186265494401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_dae76019a0dd7ef5
  have hBridge3 : q11EdgeS003G014082P03AtanDown = N3.frac (-51096152351) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-51096152351 : Int) * (-51096152351 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2610816785076602827201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G014082P03AtanDown * q11EdgeS003G014082P03AtanDown) = N3.frac (2610816785076602827201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P03AtanDown ^ 2) = (q11EdgeS003G014082P03AtanDown * q11EdgeS003G014082P03AtanDown) := pow_two q11EdgeS003G014082P03AtanDown
  have hBridge10 : (q11EdgeS003G014082P03AtanDown ^ 2) = N3.frac (2610816785076602827201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6816364285237728119075518730705186265494401 : Int) * (2610816785076602827201 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (17796278289095341064029976547018355901701896690690971108636001601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P03AtanP2 * (q11EdgeS003G014082P03AtanDown ^ 2)) = N3.frac (17796278289095341064029976547018355901701896690690971108636001601) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17796278289095341064029976547018355901701896690690971108636001601 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (17796278289095341064029976547018355901701896690690971108636001601 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082P03AtanP2 * (q11EdgeS003G014082P03AtanDown ^ 2)) = q11EdgeS003G014082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P03AtanDown ^ 2) 2 q11EdgeS003G014082P03AtanP2 q11EdgeS003G014082P03AtanP3 q11EdgeS003G014082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_859e9295084f1dbe : q11EdgeS003G014082P03AtanP4 = N3.frac (46462822069064444145869700846253913061382451715305129552387885640303399814448962348801) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G014082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P03AtanP4_exact : (q11EdgeS003G014082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G014082P03AtanP4 := by
  have hBridge1 : q11EdgeS003G014082P03AtanP4 = N3.frac (46462822069064444145869700846253913061382451715305129552387885640303399814448962348801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_859e9295084f1dbe
  have hBridge2 : q11EdgeS003G014082P03AtanP3 = N3.frac (17796278289095341064029976547018355901701896690690971108636001601) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6f834acb7d6773c4
  have hBridge3 : q11EdgeS003G014082P03AtanDown = N3.frac (-51096152351) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-51096152351 : Int) * (-51096152351 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2610816785076602827201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G014082P03AtanDown * q11EdgeS003G014082P03AtanDown) = N3.frac (2610816785076602827201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P03AtanDown ^ 2) = (q11EdgeS003G014082P03AtanDown * q11EdgeS003G014082P03AtanDown) := pow_two q11EdgeS003G014082P03AtanDown
  have hBridge10 : (q11EdgeS003G014082P03AtanDown ^ 2) = N3.frac (2610816785076602827201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17796278289095341064029976547018355901701896690690971108636001601 : Int) * (2610816785076602827201 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (46462822069064444145869700846253913061382451715305129552387885640303399814448962348801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P03AtanP3 * (q11EdgeS003G014082P03AtanDown ^ 2)) = N3.frac (46462822069064444145869700846253913061382451715305129552387885640303399814448962348801) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46462822069064444145869700846253913061382451715305129552387885640303399814448962348801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (46462822069064444145869700846253913061382451715305129552387885640303399814448962348801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082P03AtanP3 * (q11EdgeS003G014082P03AtanDown ^ 2)) = q11EdgeS003G014082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P03AtanDown ^ 2) 3 q11EdgeS003G014082P03AtanP3 q11EdgeS003G014082P03AtanP4 q11EdgeS003G014082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_92cce4968261eaac : q11EdgeS003G014082P03AtanP5 = N3.frac (121305915739941063552958956294967593324375192213181830486895073546455076408759147003281724750623958092536001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G014082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P03AtanP5_exact : (q11EdgeS003G014082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G014082P03AtanP5 := by
  have hBridge1 : q11EdgeS003G014082P03AtanP5 = N3.frac (121305915739941063552958956294967593324375192213181830486895073546455076408759147003281724750623958092536001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_92cce4968261eaac
  have hBridge2 : q11EdgeS003G014082P03AtanP4 = N3.frac (46462822069064444145869700846253913061382451715305129552387885640303399814448962348801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_859e9295084f1dbe
  have hBridge3 : q11EdgeS003G014082P03AtanDown = N3.frac (-51096152351) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-51096152351 : Int) * (-51096152351 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2610816785076602827201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G014082P03AtanDown * q11EdgeS003G014082P03AtanDown) = N3.frac (2610816785076602827201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P03AtanDown ^ 2) = (q11EdgeS003G014082P03AtanDown * q11EdgeS003G014082P03AtanDown) := pow_two q11EdgeS003G014082P03AtanDown
  have hBridge10 : (q11EdgeS003G014082P03AtanDown ^ 2) = N3.frac (2610816785076602827201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46462822069064444145869700846253913061382451715305129552387885640303399814448962348801 : Int) * (2610816785076602827201 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (121305915739941063552958956294967593324375192213181830486895073546455076408759147003281724750623958092536001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P03AtanP4 * (q11EdgeS003G014082P03AtanDown ^ 2)) = N3.frac (121305915739941063552958956294967593324375192213181830486895073546455076408759147003281724750623958092536001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (121305915739941063552958956294967593324375192213181830486895073546455076408759147003281724750623958092536001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (121305915739941063552958956294967593324375192213181830486895073546455076408759147003281724750623958092536001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082P03AtanP4 * (q11EdgeS003G014082P03AtanDown ^ 2)) = q11EdgeS003G014082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P03AtanDown ^ 2) 4 q11EdgeS003G014082P03AtanP4 q11EdgeS003G014082P03AtanP5 q11EdgeS003G014082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2ddfb69df9a2dd6e : q11EdgeS003G014082P03AtanP6 = N3.frac (316707520942926199736702750856254277723641415205098375282607909064074887750343186482699805643399515952122866506269985852474563201) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G014082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P03AtanP6_exact : (q11EdgeS003G014082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G014082P03AtanP6 := by
  have hBridge1 : q11EdgeS003G014082P03AtanP6 = N3.frac (316707520942926199736702750856254277723641415205098375282607909064074887750343186482699805643399515952122866506269985852474563201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2ddfb69df9a2dd6e
  have hBridge2 : q11EdgeS003G014082P03AtanP5 = N3.frac (121305915739941063552958956294967593324375192213181830486895073546455076408759147003281724750623958092536001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_92cce4968261eaac
  have hBridge3 : q11EdgeS003G014082P03AtanDown = N3.frac (-51096152351) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-51096152351 : Int) * (-51096152351 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2610816785076602827201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G014082P03AtanDown * q11EdgeS003G014082P03AtanDown) = N3.frac (2610816785076602827201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G014082P03AtanDown ^ 2) = (q11EdgeS003G014082P03AtanDown * q11EdgeS003G014082P03AtanDown) := pow_two q11EdgeS003G014082P03AtanDown
  have hBridge10 : (q11EdgeS003G014082P03AtanDown ^ 2) = N3.frac (2610816785076602827201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (121305915739941063552958956294967593324375192213181830486895073546455076408759147003281724750623958092536001 : Int) * (2610816785076602827201 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (316707520942926199736702750856254277723641415205098375282607909064074887750343186482699805643399515952122866506269985852474563201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G014082P03AtanP5 * (q11EdgeS003G014082P03AtanDown ^ 2)) = N3.frac (316707520942926199736702750856254277723641415205098375282607909064074887750343186482699805643399515952122866506269985852474563201) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (316707520942926199736702750856254277723641415205098375282607909064074887750343186482699805643399515952122866506269985852474563201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (316707520942926199736702750856254277723641415205098375282607909064074887750343186482699805643399515952122866506269985852474563201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G014082P03AtanP5 * (q11EdgeS003G014082P03AtanDown ^ 2)) = q11EdgeS003G014082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G014082P03AtanDown ^ 2) 5 q11EdgeS003G014082P03AtanP5 q11EdgeS003G014082P03AtanP6 q11EdgeS003G014082P03AtanP5_exact hBridge19
def q11EdgeS003G014082P03AtanSeries : QI := ⟨((-1749149258500230032605040615862785795349620152111513087196185073468347904413813228162018985923644959002947402006107223889797944754460012136483665219072882199 : Rat) / (45045 * 2 ^ 507)), ((-1749149258482952462406650782584463718730924254164799141487391680722692616461775912624334647601232198705339733066597623879374910115819482238729708557764332009 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G014082P03AtanShifted : QI := ⟨((274131419459130281030888350630965662095393003734619983525855318186873110415342652045830409584955836105225410449018800151930640759575151988748194505703320453007143709158297 : Rat) / (4295825958251953125 * 2 ^ 507)), ((274131419460777998529299243359875020550630430034618776353896647077906455679134659455375570557391710378595695070693109912662493048240081512959903112376805113890314693661799 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G014082P03AtanPositive : QI := ⟨((2553184617948950630617791653596350377023763224009805852294514281470997005525052553997823397667692194832180284665372941651086190479559246539665069052981464434874934297078681 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2553184617950598348125202172785994703163006029331630768402072128975556342820233407823133350318536795016482997345446931145635284631415456788889606719781255707701903104169063 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G014082P03AtanValue : QI := ⟨((1559651496393 : Rat) / 1099511627776), ((1559651496395 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2cc74c074e73986d : q11EdgeS003G014082P03AtanSeries.lo = N3.frac (-1749149258500230032605040615862785795349620152111513087196185073468347904413813228162018985923644959002947402006107223889797944754460012136483665219072882199) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G014082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_75f05f6ab1f0e77a : q11EdgeS003G014082P03AtanSeries.hi = N3.frac (-1749149258482952462406650782584463718730924254164799141487391680722692616461775912624334647601232198705339733066597623879374910115819482238729708557764332009) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G014082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P03AtanSeries_exact : atser q11EdgeS003G014082P03AtanRatio = q11EdgeS003G014082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G014082P03AtanRatio q11EdgeS003G014082P03AtanDown q11EdgeS003G014082P03AtanUp q11EdgeS003G014082P03AtanH0 q11EdgeS003G014082P03AtanP6 q11EdgeS003G014082P03AtanSeries
    q11EdgeS003G014082P03AtanDown_exact q11EdgeS003G014082P03AtanUp_exact q11EdgeS003G014082P03AtanH0_exact q11EdgeS003G014082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082P03AtanDown = N3.frac (-51096152351) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G014082P03AtanUp = N3.frac (-102192304701) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G014082P03AtanH0 = N3.frac (8712758132813356433524431161000499521521733977812853301277870904452441751655971956703830631305298101716732148163952331397) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b1e12f925b26f2f8
  have hBridge7 : q11EdgeS003G014082P03AtanP6 = N3.frac (316707520942926199736702750856254277723641415205098375282607909064074887750343186482699805643399515952122866506269985852474563201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2ddfb69df9a2dd6e
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-51096152351 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51096152350 rfl
  have hBridge11 : q11EdgeS003G014082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-51096152351 : Int) * (8712758132813356433524431161000499521521733977812853301277870904452441751655971956703830631305298101716732148163952331397 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-445188416951645552575030338483093333138777122688018806048107394718812127976566849638722505722476021798789240488444813251362752664347 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G014082P03AtanDown * q11EdgeS003G014082P03AtanH0) = N3.frac (-445188416951645552575030338483093333138777122688018806048107394718812127976566849638722505722476021798789240488444813251362752664347) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G014082P03AtanDown) = N3.frac (51096152351) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-51096152351) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (51096152351 : Int) * (316707520942926199736702750856254277723641415205098375282607909064074887750343186482699805643399515952122866506269985852474563201 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (16182535740807280277496019844151964275762647225812954495382706402135524285364759109054833094953231244649324808875206293856654891670474235551 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G014082P03AtanDown) * q11EdgeS003G014082P03AtanP6) = N3.frac (16182535740807280277496019844151964275762647225812954495382706402135524285364759109054833094953231244649324808875206293856654891670474235551) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (16182535740807280277496019844151964275762647225812954495382706402135524285364759109054833094953231244649324808875206293856654891670474235551 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (16182535740807280277496019844151964275762647225812954495382706402135524285364759109054833094953231244649324808875206293856654891670474235551 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G014082P03AtanDown) * q11EdgeS003G014082P03AtanP6) / (13 : Rat)) = N3.frac (16182535740807280277496019844151964275762647225812954495382706402135524285364759109054833094953231244649324808875206293856654891670474235551) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-445188416951645552575030338483093333138777122688018806048107394718812127976566849638722505722476021798789240488444813251362752664347 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (16182535740807280277496019844151964275762647225812954495382706402135524285364759109054833094953231244649324808875206293856654891670474235551 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1749149258500230032605040615862785795349620152111513087196185073468347904413813228162018985923644959002947402006107223889797944754460012136483665219072882199 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G014082P03AtanDown * q11EdgeS003G014082P03AtanH0) - (((-q11EdgeS003G014082P03AtanDown) * q11EdgeS003G014082P03AtanP6) / (13 : Rat))) = N3.frac (-1749149258500230032605040615862785795349620152111513087196185073468347904413813228162018985923644959002947402006107223889797944754460012136483665219072882199) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-445188416951645552575030338483093333138777122688018806048107394718812127976566849638722505722476021798789240488444813251362752664347 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (16182535740807280277496019844151964275762647225812954495382706402135524285364759109054833094953231244649324808875206293856654891670474235551 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1749149258500117887632356821410462747932100178999082052050910189693694902258446428978721408143019209009599376113581804068872439574843585518084388832620513769 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G014082P03AtanDown * q11EdgeS003G014082P03AtanH0) + (((-q11EdgeS003G014082P03AtanDown) * q11EdgeS003G014082P03AtanP6) / (13 : Rat))) = N3.frac (-1749149258500117887632356821410462747932100178999082052050910189693694902258446428978721408143019209009599376113581804068872439574843585518084388832620513769) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-102192304701 : Int) * 549755813888 - (-51096152351 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G014082P03AtanUp - q11EdgeS003G014082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-1749149258500117887632356821410462747932100178999082052050910189693694902258446428978721408143019209009599376113581804068872439574843585518084388832620513769 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1749149258482952462406650782584463718730924254164799141487391680722692616461775912624334647601232198705339733066597623879374910115819482238729708557764332009 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G014082P03AtanDown * q11EdgeS003G014082P03AtanH0) + (((-q11EdgeS003G014082P03AtanDown) * q11EdgeS003G014082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G014082P03AtanUp - q11EdgeS003G014082P03AtanDown)) = N3.frac (-1749149258482952462406650782584463718730924254164799141487391680722692616461775912624334647601232198705339733066597623879374910115819482238729708557764332009) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G014082P03AtanSeries.lo = N3.frac (-1749149258500230032605040615862785795349620152111513087196185073468347904413813228162018985923644959002947402006107223889797944754460012136483665219072882199) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2cc74c074e73986d
  have hBridge53 : q11EdgeS003G014082P03AtanSeries.hi = N3.frac (-1749149258482952462406650782584463718730924254164799141487391680722692616461775912624334647601232198705339733066597623879374910115819482238729708557764332009) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_75f05f6ab1f0e77a
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-1749149258500230032605040615862785795349620152111513087196185073468347904413813228162018985923644959002947402006107223889797944754460012136483665219072882199 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1749149258500230032605040615862785795349620152111513087196185073468347904413813228162018985923644959002947402006107223889797944754460012136483665219072882199 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G014082P03AtanDown * q11EdgeS003G014082P03AtanH0) - (((-q11EdgeS003G014082P03AtanDown) * q11EdgeS003G014082P03AtanP6) / (13 : Rat))) = q11EdgeS003G014082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-1749149258482952462406650782584463718730924254164799141487391680722692616461775912624334647601232198705339733066597623879374910115819482238729708557764332009 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1749149258482952462406650782584463718730924254164799141487391680722692616461775912624334647601232198705339733066597623879374910115819482238729708557764332009 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G014082P03AtanDown * q11EdgeS003G014082P03AtanH0) + (((-q11EdgeS003G014082P03AtanDown) * q11EdgeS003G014082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G014082P03AtanUp - q11EdgeS003G014082P03AtanDown)) = q11EdgeS003G014082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_19dc09697da5ed51 : q11EdgeS003G014082P03AtanShifted.lo = N3.frac (274131419459130281030888350630965662095393003734619983525855318186873110415342652045830409584955836105225410449018800151930640759575151988748194505703320453007143709158297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G014082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7a6ee76588fd933e : q11EdgeS003G014082P03AtanShifted.hi = N3.frac (274131419460777998529299243359875020550630430034618776353896647077906455679134659455375570557391710378595695070693109912662493048240081512959903112376805113890314693661799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G014082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P03AtanShifted_exact : atanS q11EdgeS003G014082P03AtanReduced = q11EdgeS003G014082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G014082P03AtanReduced q11EdgeS003G014082P03AtanRatio q11EdgeS003G014082P03AtanIndex q11EdgeS003G014082P03AtanSeries q11EdgeS003G014082P03AtanShifted
    q11EdgeS003G014082P03AtanIndex_exact q11EdgeS003G014082P03AtanRatio_exact q11EdgeS003G014082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G014082P03AtanSeries.lo = N3.frac (-1749149258500230032605040615862785795349620152111513087196185073468347904413813228162018985923644959002947402006107223889797944754460012136483665219072882199) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2cc74c074e73986d
  have hBridge9 : q11EdgeS003G014082P03AtanSeries.hi = N3.frac (-1749149258482952462406650782584463718730924254164799141487391680722692616461775912624334647601232198705339733066597623879374910115819482238729708557764332009) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_75f05f6ab1f0e77a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1749149258500230032605040615862785795349620152111513087196185073468347904413813228162018985923644959002947402006107223889797944754460012136483665219072882199 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (274131419459130281030888350630965662095393003734619983525855318186873110415342652045830409584955836105225410449018800151930640759575151988748194505703320453007143709158297 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G014082P03AtanSeries.lo) = N3.frac (274131419459130281030888350630965662095393003734619983525855318186873110415342652045830409584955836105225410449018800151930640759575151988748194505703320453007143709158297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1749149258482952462406650782584463718730924254164799141487391680722692616461775912624334647601232198705339733066597623879374910115819482238729708557764332009 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (274131419460777998529299243359875020550630430034618776353896647077906455679134659455375570557391710378595695070693109912662493048240081512959903112376805113890314693661799 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G014082P03AtanSeries.hi) = N3.frac (274131419460777998529299243359875020550630430034618776353896647077906455679134659455375570557391710378595695070693109912662493048240081512959903112376805113890314693661799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G014082P03AtanShifted.lo = N3.frac (274131419459130281030888350630965662095393003734619983525855318186873110415342652045830409584955836105225410449018800151930640759575151988748194505703320453007143709158297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_19dc09697da5ed51
  have hBridge21 : q11EdgeS003G014082P03AtanShifted.hi = N3.frac (274131419460777998529299243359875020550630430034618776353896647077906455679134659455375570557391710378595695070693109912662493048240081512959903112376805113890314693661799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7a6ee76588fd933e
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (274131419459130281030888350630965662095393003734619983525855318186873110415342652045830409584955836105225410449018800151930640759575151988748194505703320453007143709158297 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (274131419459130281030888350630965662095393003734619983525855318186873110415342652045830409584955836105225410449018800151930640759575151988748194505703320453007143709158297 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G014082P03AtanSeries.lo) = q11EdgeS003G014082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (274131419460777998529299243359875020550630430034618776353896647077906455679134659455375570557391710378595695070693109912662493048240081512959903112376805113890314693661799 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (274131419460777998529299243359875020550630430034618776353896647077906455679134659455375570557391710378595695070693109912662493048240081512959903112376805113890314693661799 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G014082P03AtanSeries.hi) = q11EdgeS003G014082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G014082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_3883225421347601 : q11EdgeS003G014082P03AtanPositive.lo = N3.frac (2553184617948950630617791653596350377023763224009805852294514281470997005525052553997823397667692194832180284665372941651086190479559246539665069052981464434874934297078681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G014082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a5a46be38a48187c : q11EdgeS003G014082P03AtanPositive.hi = N3.frac (2553184617950598348125202172785994703163006029331630768402072128975556342820233407823133350318536795016482997345446931145635284631415456788889606719781255707701903104169063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G014082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G014082P03AtanPositive_exact : atanP q11EdgeS003G014082P03AtanMagnitude = q11EdgeS003G014082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G014082P03AtanMagnitude q11EdgeS003G014082P03AtanReduced q11EdgeS003G014082P03AtanShifted q11EdgeS003G014082P03AtanPositive
    q11EdgeS003G014082P03AtanReduced_exact q11EdgeS003G014082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082P03AtanMagnitude = N3.frac (88524169702621273791) (13587589622500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13587589622500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13587589622499999999 rfl
  have hInt7 : (1 : Int) * 13587589622500000000 < (88524169702621273791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74936580080121273790 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G014082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G014082P03AtanShifted.lo = N3.frac (274131419459130281030888350630965662095393003734619983525855318186873110415342652045830409584955836105225410449018800151930640759575151988748194505703320453007143709158297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_19dc09697da5ed51
  have hBridge24 : q11EdgeS003G014082P03AtanShifted.hi = N3.frac (274131419460777998529299243359875020550630430034618776353896647077906455679134659455375570557391710378595695070693109912662493048240081512959903112376805113890314693661799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7a6ee76588fd933e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (274131419460777998529299243359875020550630430034618776353896647077906455679134659455375570557391710378595695070693109912662493048240081512959903112376805113890314693661799 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2553184617948950630617791653596350377023763224009805852294514281470997005525052553997823397667692194832180284665372941651086190479559246539665069052981464434874934297078681 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G014082P03AtanShifted.hi) = N3.frac (2553184617948950630617791653596350377023763224009805852294514281470997005525052553997823397667692194832180284665372941651086190479559246539665069052981464434874934297078681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (274131419459130281030888350630965662095393003734619983525855318186873110415342652045830409584955836105225410449018800151930640759575151988748194505703320453007143709158297 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2553184617950598348125202172785994703163006029331630768402072128975556342820233407823133350318536795016482997345446931145635284631415456788889606719781255707701903104169063 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G014082P03AtanShifted.lo) = N3.frac (2553184617950598348125202172785994703163006029331630768402072128975556342820233407823133350318536795016482997345446931145635284631415456788889606719781255707701903104169063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G014082P03AtanPositive.lo = N3.frac (2553184617948950630617791653596350377023763224009805852294514281470997005525052553997823397667692194832180284665372941651086190479559246539665069052981464434874934297078681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3883225421347601
  have hBridge46 : q11EdgeS003G014082P03AtanPositive.hi = N3.frac (2553184617950598348125202172785994703163006029331630768402072128975556342820233407823133350318536795016482997345446931145635284631415456788889606719781255707701903104169063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a5a46be38a48187c
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2553184617948950630617791653596350377023763224009805852294514281470997005525052553997823397667692194832180284665372941651086190479559246539665069052981464434874934297078681 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2553184617948950630617791653596350377023763224009805852294514281470997005525052553997823397667692194832180284665372941651086190479559246539665069052981464434874934297078681 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G014082P03AtanShifted.hi) = q11EdgeS003G014082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2553184617950598348125202172785994703163006029331630768402072128975556342820233407823133350318536795016482997345446931145635284631415456788889606719781255707701903104169063 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2553184617950598348125202172785994703163006029331630768402072128975556342820233407823133350318536795016482997345446931145635284631415456788889606719781255707701903104169063 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G014082P03AtanShifted.lo) = q11EdgeS003G014082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G014082P03AtanValue_exact : atanI q11EdgeS003G014082P03AtanArgument = q11EdgeS003G014082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G014082P03AtanArgument q11EdgeS003G014082P03AtanMagnitude q11EdgeS003G014082P03AtanPositive q11EdgeS003G014082P03AtanValue
    q11EdgeS003G014082P03AtanMagnitude_exact q11EdgeS003G014082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082P03AtanArgument = N3.frac (88524169702621273791) (13587589622500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13587589622500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13587589622499999999 rfl
  have hInt7 : (0 : Int) * 13587589622500000000 ≤ (88524169702621273791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88524169702621273791 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G014082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G014082P03AtanPositive.lo = N3.frac (2553184617948950630617791653596350377023763224009805852294514281470997005525052553997823397667692194832180284665372941651086190479559246539665069052981464434874934297078681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3883225421347601
  have hBridge10 : q11EdgeS003G014082P03AtanPositive.hi = N3.frac (2553184617950598348125202172785994703163006029331630768402072128975556342820233407823133350318536795016482997345446931145635284631415456788889606719781255707701903104169063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a5a46be38a48187c
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1559651496393 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2553184617948950630617791653596350377023763224009805852294514281470997005525052553997823397667692194832180284665372941651086190479559246539665069052981464434874934297078681 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1029212953732412901701171423023040434697134090990794495932559927655519983222248492207189121257240357462380705611888782993005837364387341674587496920822951962030907857043456 rfl
  have hInt13 : (2553184617948950630617791653596350377023763224009805852294514281470997005525052553997823397667692194832180284665372941651086190479559246539665069052981464434874934297078681 : Int) * 1099511627776 < ((1559651496393 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 770712338414580635099904381342184221206169631714403910345209355497438352459496689979296490422695589301067667026367362009559974660873980714172067596553048037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS003G014082P03AtanPositive.lo) = N3.frac (1559651496393) 1099511627776 := root129_rdn_cert (1559651496393 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1559651496395 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2553184617950598348125202172785994703163006029331630768402072128975556342820233407823133350318536795016482997345446931145635284631415456788889606719781255707701903104169063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1040972220273372661771213094499298290290219416581166895475607175506687237316565696884336039439889633099520042243630628044143888358492071029891547486466342237953751030693887 rfl
  have hInt17 : (2553184617950598348125202172785994703163006029331630768402072128975556342820233407823133350318536795016482997345446931145635284631415456788889606719781255707701903104169063 : Int) * 1099511627776 ≤ (1559651496395 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 758953071873620875029862709865926365613084306124031510802162107646271098365179485302149572240046313663928330394625516958421923666769251358868017030909657762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS003G014082P03AtanPositive.hi) = N3.frac (1559651496395) 1099511627776 := root129_rup_cert (1559651496395 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G014082P03AtanValue.lo = N3.frac (1559651496393) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G014082P03AtanValue.hi = N3.frac (1559651496395) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1559651496393 : Int) * 1099511627776 = (1559651496393 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G014082P03AtanPositive.lo) = q11EdgeS003G014082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1559651496395 : Int) * 1099511627776 = (1559651496395 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G014082P03AtanPositive.hi) = q11EdgeS003G014082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G014082P03 : EV := ⟨⟨((-409579800237 : Rat) / 1099511627776), ((-102394950057 : Rat) / 274877906944)⟩, ⟨((625524849865 : Rat) / 1099511627776), ((1251049699739 : Rat) / 2199023255552)⟩, ⟨((1559651496393 : Rat) / 1099511627776), ((1559651496395 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G014082P03AtU_exact : edge q11EdgeS003G014082P03U q11EdgeS003G014082Y = q11EdgeS003G014082P03 := by
  refine q11Edge082_exact q11EdgeS003G014082P03U q11EdgeS003G014082Y q11EdgeS003G014082P03LogArgument q11EdgeS003G014082P03AtanArgument q11EdgeS003G014082P03LogValue q11EdgeS003G014082P03AtanValue q11EdgeS003G014082P03
    q11EdgeS003G014082P03LogArgument_exact q11EdgeS003G014082P03AtanArgument_exact q11EdgeS003G014082P03LogValue_exact q11EdgeS003G014082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G014082P03U = N3.frac (88524169702621273791) (50704115450694951250) := rfl
  have hBridge5 : q11EdgeS003G014082Y = N3.frac (10870071698000000) (40563292360555961) := rfl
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
  have hInt17 : 0 < (50704115450694951250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50704115450694951249 rfl
  have hInt18 : (0 : Int) * 50704115450694951250 ≤ (88524169702621273791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88524169702621273791 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G014082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40563292360555961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40563292360555960 rfl
  have hInt22 : (0 : Int) * 40563292360555961 ≤ (10870071698000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10870071698000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G014082P03LogValue.lo = N3.frac (625524849865) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G014082P03LogValue.hi = N3.frac (1251049699739) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (625524849865 : Int) * (1099511627776 : Int) = (625524849865 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P03LogValue.lo) = N3.frac (625524849865) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1251049699739 : Int) * (2199023255552 : Int) = (1251049699739 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P03LogValue.hi) = N3.frac (1251049699739) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G014082P03AtanValue.lo = N3.frac (1559651496393) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G014082P03AtanValue.hi = N3.frac (1559651496395) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((625524849865 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-473986777911 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P03LogValue.lo) - (1 : Rat)) = N3.frac (-473986777911) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50704115450694951250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (55749764514135837719312465920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (88524169702621273791 : Int) * (-473986777911 : Int) * (55749764514135837719312465920000 : Int) = (-41959285964592024614918642030601 : Int) * 50704115450694951250 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G014082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P03LogValue.lo) - (1 : Rat))) = N3.frac (-41959285964592024614918642030601) (55749764514135837719312465920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (348436028213348985745702912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10870071698000000 : Int) * (1559651496393 : Int) * (348436028213348985745702912 : Int) = (132449403044413268635265625 : Int) * 40563292360555961 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G014082Y * q11EdgeS003G014082P03AtanValue.lo) = N3.frac (132449403044413268635265625) (348436028213348985745702912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (55749764514135837719312465920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (348436028213348985745702912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (55749764514135837719312465920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-41959285964592024614918642030601 : Int) * 348436028213348985745702912 + (132449403044413268635265625 : Int) * 55749764514135837719312465920000) * (55749764514135837719312465920000 : Int) = (-20767381477485901633276142030601 : Int) * 55749764514135837719312465920000 * 348436028213348985745702912 := rfl
  have hBridge57 : ((q11EdgeS003G014082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082P03AtanValue.lo)) = N3.frac (-20767381477485901633276142030601) (55749764514135837719312465920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1251049699739 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-947973555813 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P03LogValue.hi) - (1 : Rat)) = N3.frac (-947973555813) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50704115450694951250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (111499529028271675438624931840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (88524169702621273791 : Int) * (-947973555813 : Int) * (111499529028271675438624931840000 : Int) = (-83918571928387331702513692597083 : Int) * 50704115450694951250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G014082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P03LogValue.hi) - (1 : Rat))) = N3.frac (-83918571928387331702513692597083) (111499529028271675438624931840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40563292360555961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (348436028213348985745702912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10870071698000000 : Int) * (1559651496395 : Int) * (348436028213348985745702912 : Int) = (132449403044583113505546875 : Int) * 40563292360555961 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G014082Y * q11EdgeS003G014082P03AtanValue.hi) = N3.frac (132449403044583113505546875) (348436028213348985745702912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (111499529028271675438624931840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (348436028213348985745702912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (111499529028271675438624931840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-83918571928387331702513692597083 : Int) * 348436028213348985745702912 + (132449403044583113505546875 : Int) * 111499529028271675438624931840000) * (111499529028271675438624931840000 : Int) = (-41534762954120735380738692597083 : Int) * 111499529028271675438624931840000 * 348436028213348985745702912 := rfl
  have hBridge77 : ((q11EdgeS003G014082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082P03AtanValue.hi)) = N3.frac (-41534762954120735380738692597083) (111499529028271675438624931840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (55749764514135837719312465920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-409579800237 : Int) * 55749764514135837719312465920000 ≤ (-20767381477485901633276142030601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3872174864181536725994909466624 rfl
  have hInt80 : (-20767381477485901633276142030601 : Int) * 1099511627776 < ((-409579800237 : Int)+1) * 55749764514135837719312465920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51877589649954300993317556453375 rfl
  have hBridge81 : (rdn ((q11EdgeS003G014082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082P03AtanValue.lo))) = N3.frac (-409579800237) 1099511627776 := root129_rdn_cert (-409579800237 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (111499529028271675438624931840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-409579800228 : Int)-1) * 111499529028271675438624931840000 < (-41534762954120735380738692597083 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51507153980970518761131151982591 rfl
  have hInt84 : (-41534762954120735380738692597083 : Int) * 1099511627776 ≤ (-409579800228 : Int) * 111499529028271675438624931840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59992375047301156677493779857408 rfl
  have hBridge85 : (rup ((q11EdgeS003G014082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082P03AtanValue.hi))) = N3.frac (-409579800228) 1099511627776 := root129_rup_cert (-409579800228 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G014082P03.g.lo = N3.frac (-409579800237) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-409579800237 : Int) * 1099511627776 = (-409579800237 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G014082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082P03AtanValue.lo))) = q11EdgeS003G014082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G014082P03.g.hi = N3.frac (-102394950057) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-409579800228 : Int) * 274877906944 = (-102394950057 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G014082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G014082Y * q11EdgeS003G014082P03AtanValue.hi))) = q11EdgeS003G014082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G014082P03.l.lo = N3.frac (625524849865) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (625524849865 : Int) * 1099511627776 = (625524849865 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P03LogValue.lo) = q11EdgeS003G014082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G014082P03.l.hi = N3.frac (1251049699739) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1251049699739 : Int) * 2199023255552 = (1251049699739 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G014082P03LogValue.hi) = q11EdgeS003G014082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G014082P03.a.lo = N3.frac (1559651496393) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1559651496393 : Int) * 1099511627776 = (1559651496393 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G014082P03AtanValue.lo = q11EdgeS003G014082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G014082P03.a.hi = N3.frac (1559651496395) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1559651496395 : Int) * 1099511627776 = (1559651496395 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G014082P03AtanValue.hi = q11EdgeS003G014082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G014082P03_exact : edge (q11EdgeS003G014082X - pinnedEdge 3) q11EdgeS003G014082Y = q11EdgeS003G014082P03 := by
  rw [q11EdgeS003G014082P03U_exact]
  exact q11EdgeS003G014082P03AtU_exact

end Li2Lean.P0.Q11Data
end
