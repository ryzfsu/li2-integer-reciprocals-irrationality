/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G022.Coordinates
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
def q11EdgeS001G022082P03U : Rat := ((139032492145228476639 : Rat) / 78304802444235711250)
def q11EdgeS001G022082P03LogArgument : Rat := ((19403698090692431598287734827884568736321 : Rat) / 6131642085830783018866212149793376562500)
def q11EdgeS001G022082P03AtanArgument : Rat := ((139032492145228476639 : Rat) / 8582786178125000000)
theorem q11EdgeS001G022082P03U_exact : q11EdgeS001G022082X - pinnedEdge 3 = q11EdgeS001G022082P03U := by
  have hBridge1 : q11EdgeS001G022082X = N3.frac (751891974691503184681) (313219209776942845000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78304802444235711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751891974691503184681 : Int) * 32 - (20 : Int) * 313219209776942845000) * (78304802444235711250 : Int) = (139032492145228476639 : Int) * 313219209776942845000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G022082X - pinnedEdge 3) = N3.frac (139032492145228476639) (78304802444235711250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G022082P03U = N3.frac (139032492145228476639) (78304802444235711250) := rfl
  have hInt9 : (78304802444235711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78304802444235711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (139032492145228476639 : Int) * 78304802444235711250 = (139032492145228476639 : Int) * 78304802444235711250 := rfl
  have hBridge12 : (q11EdgeS001G022082X - pinnedEdge 3) = q11EdgeS001G022082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G022082P03LogArgument_exact : q11EdgeS001G022082P03U ^ 2 + q11EdgeS001G022082Y ^ 2 = q11EdgeS001G022082P03LogArgument := by
  have hBridge1 : q11EdgeS001G022082P03U = N3.frac (139032492145228476639) (78304802444235711250) := rfl
  have hInt2 : (78304802444235711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78304802444235711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6131642085830783018866212149793376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139032492145228476639 : Int) * (139032492145228476639 : Int) * (6131642085830783018866212149793376562500 : Int) = (19330033872113018054059219202884568736321 : Int) * 78304802444235711250 * 78304802444235711250 := rfl
  have hBridge6 : (q11EdgeS001G022082P03U * q11EdgeS001G022082P03U) = N3.frac (19330033872113018054059219202884568736321) (6131642085830783018866212149793376562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P03U ^ 2) = (q11EdgeS001G022082P03U * q11EdgeS001G022082P03U) := pow_two q11EdgeS001G022082P03U
  have hBridge8 : (q11EdgeS001G022082P03U ^ 2) = N3.frac (19330033872113018054059219202884568736321) (6131642085830783018866212149793376562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082Y = N3.frac (6866228942500000) (62643841955388569) := rfl
  have hInt10 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3924250934931701132074375775867761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6866228942500000 : Int) * (6866228942500000 : Int) * (3924250934931701132074375775867761 : Int) = (47145099890824668306250000000000 : Int) * 62643841955388569 * 62643841955388569 := rfl
  have hBridge14 : (q11EdgeS001G022082Y * q11EdgeS001G022082Y) = N3.frac (47145099890824668306250000000000) (3924250934931701132074375775867761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G022082Y ^ 2) = (q11EdgeS001G022082Y * q11EdgeS001G022082Y) := pow_two q11EdgeS001G022082Y
  have hBridge16 : (q11EdgeS001G022082Y ^ 2) = N3.frac (47145099890824668306250000000000) (3924250934931701132074375775867761) := hBridge15.trans hBridge14
  have hInt17 : (6131642085830783018866212149793376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3924250934931701132074375775867761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6131642085830783018866212149793376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((19330033872113018054059219202884568736321 : Int) * 3924250934931701132074375775867761 + (47145099890824668306250000000000 : Int) * 6131642085830783018866212149793376562500) * (6131642085830783018866212149793376562500 : Int) = (19403698090692431598287734827884568736321 : Int) * 6131642085830783018866212149793376562500 * 3924250934931701132074375775867761 := rfl
  have hBridge21 : ((q11EdgeS001G022082P03U ^ 2) + (q11EdgeS001G022082Y ^ 2)) = N3.frac (19403698090692431598287734827884568736321) (6131642085830783018866212149793376562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G022082P03LogArgument = N3.frac (19403698090692431598287734827884568736321) (6131642085830783018866212149793376562500) := rfl
  have hInt23 : (6131642085830783018866212149793376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6131642085830783018866212149793376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19403698090692431598287734827884568736321 : Int) * 6131642085830783018866212149793376562500 = (19403698090692431598287734827884568736321 : Int) * 6131642085830783018866212149793376562500 := rfl
  have hBridge26 : ((q11EdgeS001G022082P03U ^ 2) + (q11EdgeS001G022082Y ^ 2)) = q11EdgeS001G022082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G022082P03AtanArgument_exact : q11EdgeS001G022082P03U / q11EdgeS001G022082Y = q11EdgeS001G022082P03AtanArgument := by
  have hBridge1 : q11EdgeS001G022082P03U = N3.frac (139032492145228476639) (78304802444235711250) := rfl
  have hBridge2 : q11EdgeS001G022082Y = N3.frac (6866228942500000) (62643841955388569) := rfl
  have hInt3 : (78304802444235711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8582786178125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6866228942500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (139032492145228476639 : Int) * 62643841955388569 * (8582786178125000000 : Int) = (139032492145228476639 : Int) * 78304802444235711250 * (6866228942500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G022082P03U / q11EdgeS001G022082Y) = N3.frac (139032492145228476639) (8582786178125000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G022082P03AtanArgument = N3.frac (139032492145228476639) (8582786178125000000) := rfl
  have hInt10 : (8582786178125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8582786178125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (139032492145228476639 : Int) * 8582786178125000000 = (139032492145228476639 : Int) * 8582786178125000000 := rfl
  have hBridge13 : (q11EdgeS001G022082P03U / q11EdgeS001G022082Y) = q11EdgeS001G022082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G022082P03LogK : Int := 2
def q11EdgeS001G022082P03LogDown : Rat := ((108732046071 : Rat) / 137438953472)
def q11EdgeS001G022082P03LogUp : Rat := ((869856368569 : Rat) / 1099511627776)
def q11EdgeS001G022082P03LogY : Rat := ((-28706907401 : Rat) / 246170999543)
theorem q11EdgeS001G022082P03LogK_exact : logRed q11EdgeS001G022082P03LogArgument = q11EdgeS001G022082P03LogK := by
  have hBridge1 : q11EdgeS001G022082P03LogArgument = N3.frac (19403698090692431598287734827884568736321) (6131642085830783018866212149793376562500) := rfl
  have hInt2 : (6131642085830783018866212149793376562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2568339528643485575573635460879498748081 : Int) * 19403698090692431598287734827884568736321 + (-8127559324336730676441329936774601762044 : Int) * 6131642085830783018866212149793376562500 = 1 := rfl
  have hBridge4 : q11EdgeS001G022082P03LogArgument.num = (19403698090692431598287734827884568736321 : Int) ∧ q11EdgeS001G022082P03LogArgument.den = (6131642085830783018866212149793376562500 : Nat) := N3.canonical hInt2 (2568339528643485575573635460879498748081) (-8127559324336730676441329936774601762044) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 19403698090692431598287734827884568736321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (19403698090692431598287734827884568736321 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 19403698090692431598287734827884568736321 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6131642085830783018866212149793376562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6131642085830783018866212149793376562500 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6131642085830783018866212149793376562500 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6131642085830783018866212149793376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12263284171661566037732424299586753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19403698090692431598287734827884568736321 : Int) * 1 * (12263284171661566037732424299586753125000 : Int) = (19403698090692431598287734827884568736321 : Int) * 6131642085830783018866212149793376562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G022082P03LogArgument / pow2z (1 : Int)) = N3.frac (19403698090692431598287734827884568736321) (12263284171661566037732424299586753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (12263284171661566037732424299586753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12263284171661566037732424299586753124999 rfl
  have hInt41 : (4 : Int) * 12263284171661566037732424299586753125000 < (19403698090692431598287734827884568736321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9157957585431030643933507285306693708962 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G022082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (133 : Int) - 132 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G022082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G022082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 19403698090692431598287734827884568736321 : Int) - (Nat.log2 6131642085830783018866212149793376562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G022082P03LogArgument (1) he hBridge42
theorem q11EdgeS001G022082P03LogDown_exact : rdn (q11EdgeS001G022082P03LogArgument / pow2z q11EdgeS001G022082P03LogK) = q11EdgeS001G022082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G022082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G022082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G022082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P03LogArgument = N3.frac (19403698090692431598287734827884568736321) (6131642085830783018866212149793376562500) := rfl
  have hInt10 : (6131642085830783018866212149793376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24526568343323132075464848599173506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19403698090692431598287734827884568736321 : Int) * 1 * (24526568343323132075464848599173506250000 : Int) = (19403698090692431598287734827884568736321 : Int) * 6131642085830783018866212149793376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P03LogArgument / pow2z q11EdgeS001G022082P03LogK) = N3.frac (19403698090692431598287734827884568736321) (24526568343323132075464848599173506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24526568343323132075464848599173506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (869856368568 : Int) * 24526568343323132075464848599173506250000 ≤ (19403698090692431598287734827884568736321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13371205041190522012221413123210493652096 rfl
  have hInt18 : (19403698090692431598287734827884568736321 : Int) * 1099511627776 < ((869856368568 : Int)+1) * 24526568343323132075464848599173506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11155363302132610063243435475963012597903 rfl
  have hBridge19 : (rdn (q11EdgeS001G022082P03LogArgument / pow2z q11EdgeS001G022082P03LogK)) = N3.frac (869856368568) 1099511627776 := root129_rdn_cert (869856368568 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G022082P03LogDown = N3.frac (108732046071) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (869856368568 : Int) * 137438953472 = (108732046071 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G022082P03LogArgument / pow2z q11EdgeS001G022082P03LogK)) = q11EdgeS001G022082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G022082P03LogUp_exact : rup (q11EdgeS001G022082P03LogArgument / pow2z q11EdgeS001G022082P03LogK) = q11EdgeS001G022082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G022082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G022082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G022082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P03LogArgument = N3.frac (19403698090692431598287734827884568736321) (6131642085830783018866212149793376562500) := rfl
  have hInt10 : (6131642085830783018866212149793376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24526568343323132075464848599173506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19403698090692431598287734827884568736321 : Int) * 1 * (24526568343323132075464848599173506250000 : Int) = (19403698090692431598287734827884568736321 : Int) * 6131642085830783018866212149793376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P03LogArgument / pow2z q11EdgeS001G022082P03LogK) = N3.frac (19403698090692431598287734827884568736321) (24526568343323132075464848599173506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24526568343323132075464848599173506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((869856368569 : Int)-1) * 24526568343323132075464848599173506250000 < (19403698090692431598287734827884568736321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13371205041190522012221413123210493652095 rfl
  have hInt18 : (19403698090692431598287734827884568736321 : Int) * 1099511627776 ≤ (869856368569 : Int) * 24526568343323132075464848599173506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11155363302132610063243435475963012597904 rfl
  have hBridge19 : (rup (q11EdgeS001G022082P03LogArgument / pow2z q11EdgeS001G022082P03LogK)) = N3.frac (869856368569) 1099511627776 := root129_rup_cert (869856368569 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G022082P03LogUp = N3.frac (869856368569) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (869856368569 : Int) * 1099511627776 = (869856368569 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G022082P03LogArgument / pow2z q11EdgeS001G022082P03LogK)) = q11EdgeS001G022082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G022082P03LogY_exact : logCoordinate q11EdgeS001G022082P03LogDown = q11EdgeS001G022082P03LogY := by
  have hBridge1 : q11EdgeS001G022082P03LogDown = N3.frac (108732046071) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((108732046071 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-28706907401 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS001G022082P03LogDown - (1 : Rat)) = N3.frac (-28706907401) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((108732046071 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (246170999543 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS001G022082P03LogDown + (1 : Rat)) = N3.frac (246170999543) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (246170999543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (246170999543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-28706907401 : Int) * 137438953472 * (246170999543 : Int) = (-28706907401 : Int) * 137438953472 * (246170999543 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G022082P03LogDown - (1 : Rat)) / (q11EdgeS001G022082P03LogDown + (1 : Rat))) = N3.frac (-28706907401) (246170999543) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G022082P03LogDown = ((q11EdgeS001G022082P03LogDown - (1 : Rat)) / (q11EdgeS001G022082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G022082P03LogDown = N3.frac (-28706907401) (246170999543) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G022082P03LogY = N3.frac (-28706907401) (246170999543) := rfl
  have hInt23 : (246170999543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (246170999543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-28706907401 : Int) * 246170999543 = (-28706907401 : Int) * 246170999543 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G022082P03LogDown = q11EdgeS001G022082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G022082P03LogH0 : Rat := ((406400663811764858270942522825343855858691528984725594871822903039447976953048011890050760598306752415498174590593396 : Rat) / 404551754891386476499303939536452475070635382690794415271169628157408315828346638397559944990634681665630324308028255)
def q11EdgeS001G022082P03LogH1 : Rat := ((2243585894679084884294481147709090977658552532832485403100763425335158657929698871817760158341 : Rat) / 6675753795185071819425266386110031283680004398477057235071448507101446879541254467800050552495)
def q11EdgeS001G022082P03LogH2 : Rat := ((22248427675568134045327534878393830898969873695687262342914486060649376 : Rat) / 110160661015777393848841801436769468190761967272341853688473052303104255)
def q11EdgeS001G022082P03LogH3 : Rat := ((52493388467039231175179988993885308912643971705 : Rat) / 363565572001343963922714976166600642800184575299)
def q11EdgeS001G022082P03LogH4 : Rat := ((674018549968763065470548 : Rat) / 5999415940583970914676051)
def q11EdgeS001G022082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G022082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G022082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G022082P03LogP1 : Rat := ((824086532529588574801 : Rat) / 60600161015999706208849)
def q11EdgeS001G022082P03LogP2 : Rat := ((679118613096640648269621418823754372189601 : Rat) / 3672379515165090544673888648147481240405904801)
def q11EdgeS001G022082P03LogP3 : Rat := ((559652503043113831113425770189340793776261126325715303342844401 : Rat) / 222546789930863421916852124114685794324771651055236068057521317784049)
def q11EdgeS001G022082P03LogP4 : Rat := ((461202090654304695033911710871333002720484958417832807508387238649919689407092539201 : Rat) / 13486371303404185493788416941636426835717180602983954010245350519396862382911625187474849601)
def q11EdgeS001G022082P03LogP5 : Rat := ((380070431682702924886668749224755757753483837538533530191468224803536048492634858519436855468577813274001 : Rat) / 817276272507851467675361494013035303173000773112715990446807329610925890562316441207191808061888245789152170319249)
def q11EdgeS001G022082P03LogP6 : Rat := ((313210924162422535994954820815611718300624281971167824275824541540193365362661422246035091884686362357832197024679289297048801 : Rat) / 49527073708531852956802040681857033991428555385272349708305185282867524128389929488800356982762106103109637234245381758277551759798834401)
theorem q11EdgeS001G022082P03LogH6_exact : hsum (q11EdgeS001G022082P03LogY ^ 2) 6 0 = q11EdgeS001G022082P03LogH6 := by
  have hBridge1 : q11EdgeS001G022082P03LogY = N3.frac (-28706907401) (246170999543) := rfl
  have hInt2 : (246170999543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (246170999543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (60600161015999706208849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28706907401 : Int) * (-28706907401 : Int) * (60600161015999706208849 : Int) = (824086532529588574801 : Int) * 246170999543 * 246170999543 := rfl
  have hBridge6 : (q11EdgeS001G022082P03LogY * q11EdgeS001G022082P03LogY) = N3.frac (824086532529588574801) (60600161015999706208849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P03LogY ^ 2) = (q11EdgeS001G022082P03LogY * q11EdgeS001G022082P03LogY) := pow_two q11EdgeS001G022082P03LogY
  have hBridge8 : (q11EdgeS001G022082P03LogY ^ 2) = N3.frac (824086532529588574801) (60600161015999706208849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G022082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G022082P03LogH5_exact : hsum (q11EdgeS001G022082P03LogY ^ 2) 5 1 = q11EdgeS001G022082P03LogH5 := by
  have hBridge1 : q11EdgeS001G022082P03LogY = N3.frac (-28706907401) (246170999543) := rfl
  have hInt2 : (246170999543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (246170999543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (60600161015999706208849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28706907401 : Int) * (-28706907401 : Int) * (60600161015999706208849 : Int) = (824086532529588574801 : Int) * 246170999543 * 246170999543 := rfl
  have hBridge6 : (q11EdgeS001G022082P03LogY * q11EdgeS001G022082P03LogY) = N3.frac (824086532529588574801) (60600161015999706208849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P03LogY ^ 2) = (q11EdgeS001G022082P03LogY * q11EdgeS001G022082P03LogY) := pow_two q11EdgeS001G022082P03LogY
  have hBridge8 : (q11EdgeS001G022082P03LogY ^ 2) = N3.frac (824086532529588574801) (60600161015999706208849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (60600161015999706208849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (824086532529588574801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 60600161015999706208849 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G022082P03LogY ^ 2) * q11EdgeS001G022082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G022082P03LogY ^ 2) * q11EdgeS001G022082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G022082P03LogY ^ 2) * q11EdgeS001G022082P03LogH6)) = q11EdgeS001G022082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082P03LogY ^ 2) 5 0 q11EdgeS001G022082P03LogH6 q11EdgeS001G022082P03LogH5 q11EdgeS001G022082P03LogH6_exact hBridge32
theorem q11EdgeS001G022082P03LogH4_exact : hsum (q11EdgeS001G022082P03LogY ^ 2) 4 2 = q11EdgeS001G022082P03LogH4 := by
  have hBridge1 : q11EdgeS001G022082P03LogY = N3.frac (-28706907401) (246170999543) := rfl
  have hInt2 : (246170999543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (246170999543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (60600161015999706208849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28706907401 : Int) * (-28706907401 : Int) * (60600161015999706208849 : Int) = (824086532529588574801 : Int) * 246170999543 * 246170999543 := rfl
  have hBridge6 : (q11EdgeS001G022082P03LogY * q11EdgeS001G022082P03LogY) = N3.frac (824086532529588574801) (60600161015999706208849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P03LogY ^ 2) = (q11EdgeS001G022082P03LogY * q11EdgeS001G022082P03LogY) := pow_two q11EdgeS001G022082P03LogY
  have hBridge8 : (q11EdgeS001G022082P03LogY ^ 2) = N3.frac (824086532529588574801) (60600161015999706208849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P03LogH4 = N3.frac (674018549968763065470548) (5999415940583970914676051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (60600161015999706208849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (666601771175996768297339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (824086532529588574801 : Int) * (1 : Int) * (666601771175996768297339 : Int) = (824086532529588574801 : Int) * 60600161015999706208849 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G022082P03LogY ^ 2) * q11EdgeS001G022082P03LogH5) = N3.frac (824086532529588574801) (666601771175996768297339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (666601771175996768297339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5999415940583970914676051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 666601771175996768297339 + (824086532529588574801 : Int) * 9) * (5999415940583970914676051 : Int) = (674018549968763065470548 : Int) * 9 * 666601771175996768297339 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G022082P03LogY ^ 2) * q11EdgeS001G022082P03LogH5)) = N3.frac (674018549968763065470548) (5999415940583970914676051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5999415940583970914676051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5999415940583970914676051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (674018549968763065470548 : Int) * 5999415940583970914676051 = (674018549968763065470548 : Int) * 5999415940583970914676051 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G022082P03LogY ^ 2) * q11EdgeS001G022082P03LogH5)) = q11EdgeS001G022082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082P03LogY ^ 2) 4 1 q11EdgeS001G022082P03LogH5 q11EdgeS001G022082P03LogH4 q11EdgeS001G022082P03LogH5_exact hBridge32
theorem q11EdgeS001G022082P03LogH3_exact : hsum (q11EdgeS001G022082P03LogY ^ 2) 3 3 = q11EdgeS001G022082P03LogH3 := by
  have hBridge1 : q11EdgeS001G022082P03LogY = N3.frac (-28706907401) (246170999543) := rfl
  have hInt2 : (246170999543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (246170999543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (60600161015999706208849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28706907401 : Int) * (-28706907401 : Int) * (60600161015999706208849 : Int) = (824086532529588574801 : Int) * 246170999543 * 246170999543 := rfl
  have hBridge6 : (q11EdgeS001G022082P03LogY * q11EdgeS001G022082P03LogY) = N3.frac (824086532529588574801) (60600161015999706208849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P03LogY ^ 2) = (q11EdgeS001G022082P03LogY * q11EdgeS001G022082P03LogY) := pow_two q11EdgeS001G022082P03LogY
  have hBridge8 : (q11EdgeS001G022082P03LogY ^ 2) = N3.frac (824086532529588574801) (60600161015999706208849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P03LogH3 = N3.frac (52493388467039231175179988993885308912643971705) (363565572001343963922714976166600642800184575299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082P03LogH4 = N3.frac (674018549968763065470548) (5999415940583970914676051) := rfl
  have hInt19 : (60600161015999706208849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5999415940583970914676051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (363565572001343963922714976166600642800184575299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (824086532529588574801 : Int) * (674018549968763065470548 : Int) * (363565572001343963922714976166600642800184575299 : Int) = (555449609704379186220706684370931369760460948 : Int) * 60600161015999706208849 * 5999415940583970914676051 := rfl
  have hBridge23 : ((q11EdgeS001G022082P03LogY ^ 2) * q11EdgeS001G022082P03LogH4) = N3.frac (555449609704379186220706684370931369760460948) (363565572001343963922714976166600642800184575299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (363565572001343963922714976166600642800184575299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (363565572001343963922714976166600642800184575299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 363565572001343963922714976166600642800184575299 + (555449609704379186220706684370931369760460948 : Int) * 7) * (363565572001343963922714976166600642800184575299 : Int) = (52493388467039231175179988993885308912643971705 : Int) * 7 * 363565572001343963922714976166600642800184575299 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G022082P03LogY ^ 2) * q11EdgeS001G022082P03LogH4)) = N3.frac (52493388467039231175179988993885308912643971705) (363565572001343963922714976166600642800184575299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (363565572001343963922714976166600642800184575299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (363565572001343963922714976166600642800184575299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52493388467039231175179988993885308912643971705 : Int) * 363565572001343963922714976166600642800184575299 = (52493388467039231175179988993885308912643971705 : Int) * 363565572001343963922714976166600642800184575299 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G022082P03LogY ^ 2) * q11EdgeS001G022082P03LogH4)) = q11EdgeS001G022082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082P03LogY ^ 2) 3 2 q11EdgeS001G022082P03LogH4 q11EdgeS001G022082P03LogH3 q11EdgeS001G022082P03LogH4_exact hBridge32
theorem q11EdgeS001G022082P03LogH2_exact : hsum (q11EdgeS001G022082P03LogY ^ 2) 2 4 = q11EdgeS001G022082P03LogH2 := by
  have hBridge1 : q11EdgeS001G022082P03LogY = N3.frac (-28706907401) (246170999543) := rfl
  have hInt2 : (246170999543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (246170999543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (60600161015999706208849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28706907401 : Int) * (-28706907401 : Int) * (60600161015999706208849 : Int) = (824086532529588574801 : Int) * 246170999543 * 246170999543 := rfl
  have hBridge6 : (q11EdgeS001G022082P03LogY * q11EdgeS001G022082P03LogY) = N3.frac (824086532529588574801) (60600161015999706208849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P03LogY ^ 2) = (q11EdgeS001G022082P03LogY * q11EdgeS001G022082P03LogY) := pow_two q11EdgeS001G022082P03LogY
  have hBridge8 : (q11EdgeS001G022082P03LogY ^ 2) = N3.frac (824086532529588574801) (60600161015999706208849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P03LogH2 = N3.frac (22248427675568134045327534878393830898969873695687262342914486060649376) (110160661015777393848841801436769468190761967272341853688473052303104255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082P03LogH3 = N3.frac (52493388467039231175179988993885308912643971705) (363565572001343963922714976166600642800184575299) := rfl
  have hInt19 : (60600161015999706208849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (363565572001343963922714976166600642800184575299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22032132203155478769768360287353893638152393454468370737694610460620851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (824086532529588574801 : Int) * (52493388467039231175179988993885308912643971705 : Int) * (22032132203155478769768360287353893638152393454468370737694610460620851 : Int) = (43259094482531055111834918207987452163496048243778321043975120005705 : Int) * 60600161015999706208849 * 363565572001343963922714976166600642800184575299 := rfl
  have hBridge23 : ((q11EdgeS001G022082P03LogY ^ 2) * q11EdgeS001G022082P03LogH3) = N3.frac (43259094482531055111834918207987452163496048243778321043975120005705) (22032132203155478769768360287353893638152393454468370737694610460620851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22032132203155478769768360287353893638152393454468370737694610460620851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (110160661015777393848841801436769468190761967272341853688473052303104255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22032132203155478769768360287353893638152393454468370737694610460620851 + (43259094482531055111834918207987452163496048243778321043975120005705 : Int) * 5) * (110160661015777393848841801436769468190761967272341853688473052303104255 : Int) = (22248427675568134045327534878393830898969873695687262342914486060649376 : Int) * 5 * 22032132203155478769768360287353893638152393454468370737694610460620851 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G022082P03LogY ^ 2) * q11EdgeS001G022082P03LogH3)) = N3.frac (22248427675568134045327534878393830898969873695687262342914486060649376) (110160661015777393848841801436769468190761967272341853688473052303104255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (110160661015777393848841801436769468190761967272341853688473052303104255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (110160661015777393848841801436769468190761967272341853688473052303104255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22248427675568134045327534878393830898969873695687262342914486060649376 : Int) * 110160661015777393848841801436769468190761967272341853688473052303104255 = (22248427675568134045327534878393830898969873695687262342914486060649376 : Int) * 110160661015777393848841801436769468190761967272341853688473052303104255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G022082P03LogY ^ 2) * q11EdgeS001G022082P03LogH3)) = q11EdgeS001G022082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082P03LogY ^ 2) 2 3 q11EdgeS001G022082P03LogH3 q11EdgeS001G022082P03LogH2 q11EdgeS001G022082P03LogH3_exact hBridge32
theorem q11EdgeS001G022082P03LogH1_exact : hsum (q11EdgeS001G022082P03LogY ^ 2) 1 5 = q11EdgeS001G022082P03LogH1 := by
  have hBridge1 : q11EdgeS001G022082P03LogY = N3.frac (-28706907401) (246170999543) := rfl
  have hInt2 : (246170999543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (246170999543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (60600161015999706208849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28706907401 : Int) * (-28706907401 : Int) * (60600161015999706208849 : Int) = (824086532529588574801 : Int) * 246170999543 * 246170999543 := rfl
  have hBridge6 : (q11EdgeS001G022082P03LogY * q11EdgeS001G022082P03LogY) = N3.frac (824086532529588574801) (60600161015999706208849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P03LogY ^ 2) = (q11EdgeS001G022082P03LogY * q11EdgeS001G022082P03LogY) := pow_two q11EdgeS001G022082P03LogY
  have hBridge8 : (q11EdgeS001G022082P03LogY ^ 2) = N3.frac (824086532529588574801) (60600161015999706208849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P03LogH1 = N3.frac (2243585894679084884294481147709090977658552532832485403100763425335158657929698871817760158341) (6675753795185071819425266386110031283680004398477057235071448507101446879541254467800050552495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082P03LogH2 = N3.frac (22248427675568134045327534878393830898969873695687262342914486060649376) (110160661015777393848841801436769468190761967272341853688473052303104255) := rfl
  have hInt19 : (60600161015999706208849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (110160661015777393848841801436769468190761967272341853688473052303104255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6675753795185071819425266386110031283680004398477057235071448507101446879541254467800050552495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (824086532529588574801 : Int) * (22248427675568134045327534878393830898969873695687262342914486060649376 : Int) * (6675753795185071819425266386110031283680004398477057235071448507101446879541254467800050552495 : Int) = (18334629617394277819392352339080549765217733340132991410280589634676364749280715884409974176 : Int) * 60600161015999706208849 * 110160661015777393848841801436769468190761967272341853688473052303104255 := rfl
  have hBridge23 : ((q11EdgeS001G022082P03LogY ^ 2) * q11EdgeS001G022082P03LogH2) = N3.frac (18334629617394277819392352339080549765217733340132991410280589634676364749280715884409974176) (6675753795185071819425266386110031283680004398477057235071448507101446879541254467800050552495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6675753795185071819425266386110031283680004398477057235071448507101446879541254467800050552495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6675753795185071819425266386110031283680004398477057235071448507101446879541254467800050552495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6675753795185071819425266386110031283680004398477057235071448507101446879541254467800050552495 + (18334629617394277819392352339080549765217733340132991410280589634676364749280715884409974176 : Int) * 3) * (6675753795185071819425266386110031283680004398477057235071448507101446879541254467800050552495 : Int) = (2243585894679084884294481147709090977658552532832485403100763425335158657929698871817760158341 : Int) * 3 * 6675753795185071819425266386110031283680004398477057235071448507101446879541254467800050552495 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G022082P03LogY ^ 2) * q11EdgeS001G022082P03LogH2)) = N3.frac (2243585894679084884294481147709090977658552532832485403100763425335158657929698871817760158341) (6675753795185071819425266386110031283680004398477057235071448507101446879541254467800050552495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6675753795185071819425266386110031283680004398477057235071448507101446879541254467800050552495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6675753795185071819425266386110031283680004398477057235071448507101446879541254467800050552495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2243585894679084884294481147709090977658552532832485403100763425335158657929698871817760158341 : Int) * 6675753795185071819425266386110031283680004398477057235071448507101446879541254467800050552495 = (2243585894679084884294481147709090977658552532832485403100763425335158657929698871817760158341 : Int) * 6675753795185071819425266386110031283680004398477057235071448507101446879541254467800050552495 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G022082P03LogY ^ 2) * q11EdgeS001G022082P03LogH2)) = q11EdgeS001G022082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082P03LogY ^ 2) 1 4 q11EdgeS001G022082P03LogH2 q11EdgeS001G022082P03LogH1 q11EdgeS001G022082P03LogH2_exact hBridge32
theorem q11EdgeS001G022082P03LogH0_exact : hsum (q11EdgeS001G022082P03LogY ^ 2) 0 6 = q11EdgeS001G022082P03LogH0 := by
  have hBridge1 : q11EdgeS001G022082P03LogY = N3.frac (-28706907401) (246170999543) := rfl
  have hInt2 : (246170999543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (246170999543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (60600161015999706208849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28706907401 : Int) * (-28706907401 : Int) * (60600161015999706208849 : Int) = (824086532529588574801 : Int) * 246170999543 * 246170999543 := rfl
  have hBridge6 : (q11EdgeS001G022082P03LogY * q11EdgeS001G022082P03LogY) = N3.frac (824086532529588574801) (60600161015999706208849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P03LogY ^ 2) = (q11EdgeS001G022082P03LogY * q11EdgeS001G022082P03LogY) := pow_two q11EdgeS001G022082P03LogY
  have hBridge8 : (q11EdgeS001G022082P03LogY ^ 2) = N3.frac (824086532529588574801) (60600161015999706208849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P03LogH0 = N3.frac (406400663811764858270942522825343855858691528984725594871822903039447976953048011890050760598306752415498174590593396) (404551754891386476499303939536452475070635382690794415271169628157408315828346638397559944990634681665630324308028255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082P03LogH1 = N3.frac (2243585894679084884294481147709090977658552532832485403100763425335158657929698871817760158341) (6675753795185071819425266386110031283680004398477057235071448507101446879541254467800050552495) := rfl
  have hInt19 : (60600161015999706208849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6675753795185071819425266386110031283680004398477057235071448507101446879541254467800050552495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (404551754891386476499303939536452475070635382690794415271169628157408315828346638397559944990634681665630324308028255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (824086532529588574801 : Int) * (2243585894679084884294481147709090977658552532832485403100763425335158657929698871817760158341 : Int) * (404551754891386476499303939536452475070635382690794415271169628157408315828346638397559944990634681665630324308028255 : Int) = (1848908920378381771638583288891380788056146293931179600653274882039661124701373492490815607672070749867850282565141 : Int) * 60600161015999706208849 * 6675753795185071819425266386110031283680004398477057235071448507101446879541254467800050552495 := rfl
  have hBridge23 : ((q11EdgeS001G022082P03LogY ^ 2) * q11EdgeS001G022082P03LogH1) = N3.frac (1848908920378381771638583288891380788056146293931179600653274882039661124701373492490815607672070749867850282565141) (404551754891386476499303939536452475070635382690794415271169628157408315828346638397559944990634681665630324308028255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (404551754891386476499303939536452475070635382690794415271169628157408315828346638397559944990634681665630324308028255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (404551754891386476499303939536452475070635382690794415271169628157408315828346638397559944990634681665630324308028255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 404551754891386476499303939536452475070635382690794415271169628157408315828346638397559944990634681665630324308028255 + (1848908920378381771638583288891380788056146293931179600653274882039661124701373492490815607672070749867850282565141 : Int) * 1) * (404551754891386476499303939536452475070635382690794415271169628157408315828346638397559944990634681665630324308028255 : Int) = (406400663811764858270942522825343855858691528984725594871822903039447976953048011890050760598306752415498174590593396 : Int) * 1 * 404551754891386476499303939536452475070635382690794415271169628157408315828346638397559944990634681665630324308028255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G022082P03LogY ^ 2) * q11EdgeS001G022082P03LogH1)) = N3.frac (406400663811764858270942522825343855858691528984725594871822903039447976953048011890050760598306752415498174590593396) (404551754891386476499303939536452475070635382690794415271169628157408315828346638397559944990634681665630324308028255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (404551754891386476499303939536452475070635382690794415271169628157408315828346638397559944990634681665630324308028255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (404551754891386476499303939536452475070635382690794415271169628157408315828346638397559944990634681665630324308028255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (406400663811764858270942522825343855858691528984725594871822903039447976953048011890050760598306752415498174590593396 : Int) * 404551754891386476499303939536452475070635382690794415271169628157408315828346638397559944990634681665630324308028255 = (406400663811764858270942522825343855858691528984725594871822903039447976953048011890050760598306752415498174590593396 : Int) * 404551754891386476499303939536452475070635382690794415271169628157408315828346638397559944990634681665630324308028255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G022082P03LogY ^ 2) * q11EdgeS001G022082P03LogH1)) = q11EdgeS001G022082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082P03LogY ^ 2) 0 5 q11EdgeS001G022082P03LogH1 q11EdgeS001G022082P03LogH0 q11EdgeS001G022082P03LogH1_exact hBridge32
theorem q11EdgeS001G022082P03LogP0_exact : (q11EdgeS001G022082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G022082P03LogP0 := by
  have hBridge1 : q11EdgeS001G022082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G022082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G022082P03LogP1_exact : (q11EdgeS001G022082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G022082P03LogP1 := by
  have hBridge1 : q11EdgeS001G022082P03LogP1 = N3.frac (824086532529588574801) (60600161015999706208849) := rfl
  have hBridge2 : q11EdgeS001G022082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G022082P03LogY = N3.frac (-28706907401) (246170999543) := rfl
  have hInt4 : (246170999543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (246170999543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (60600161015999706208849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28706907401 : Int) * (-28706907401 : Int) * (60600161015999706208849 : Int) = (824086532529588574801 : Int) * 246170999543 * 246170999543 := rfl
  have hBridge8 : (q11EdgeS001G022082P03LogY * q11EdgeS001G022082P03LogY) = N3.frac (824086532529588574801) (60600161015999706208849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P03LogY ^ 2) = (q11EdgeS001G022082P03LogY * q11EdgeS001G022082P03LogY) := pow_two q11EdgeS001G022082P03LogY
  have hBridge10 : (q11EdgeS001G022082P03LogY ^ 2) = N3.frac (824086532529588574801) (60600161015999706208849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (60600161015999706208849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (60600161015999706208849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (824086532529588574801 : Int) * (60600161015999706208849 : Int) = (824086532529588574801 : Int) * 1 * 60600161015999706208849 := rfl
  have hBridge15 : (q11EdgeS001G022082P03LogP0 * (q11EdgeS001G022082P03LogY ^ 2)) = N3.frac (824086532529588574801) (60600161015999706208849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (60600161015999706208849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (60600161015999706208849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (824086532529588574801 : Int) * 60600161015999706208849 = (824086532529588574801 : Int) * 60600161015999706208849 := rfl
  have hBridge19 : (q11EdgeS001G022082P03LogP0 * (q11EdgeS001G022082P03LogY ^ 2)) = q11EdgeS001G022082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P03LogY ^ 2) 0 q11EdgeS001G022082P03LogP0 q11EdgeS001G022082P03LogP1 q11EdgeS001G022082P03LogP0_exact hBridge19
theorem q11EdgeS001G022082P03LogP2_exact : (q11EdgeS001G022082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G022082P03LogP2 := by
  have hBridge1 : q11EdgeS001G022082P03LogP2 = N3.frac (679118613096640648269621418823754372189601) (3672379515165090544673888648147481240405904801) := rfl
  have hBridge2 : q11EdgeS001G022082P03LogP1 = N3.frac (824086532529588574801) (60600161015999706208849) := rfl
  have hBridge3 : q11EdgeS001G022082P03LogY = N3.frac (-28706907401) (246170999543) := rfl
  have hInt4 : (246170999543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (246170999543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (60600161015999706208849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28706907401 : Int) * (-28706907401 : Int) * (60600161015999706208849 : Int) = (824086532529588574801 : Int) * 246170999543 * 246170999543 := rfl
  have hBridge8 : (q11EdgeS001G022082P03LogY * q11EdgeS001G022082P03LogY) = N3.frac (824086532529588574801) (60600161015999706208849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P03LogY ^ 2) = (q11EdgeS001G022082P03LogY * q11EdgeS001G022082P03LogY) := pow_two q11EdgeS001G022082P03LogY
  have hBridge10 : (q11EdgeS001G022082P03LogY ^ 2) = N3.frac (824086532529588574801) (60600161015999706208849) := hBridge9.trans hBridge8
  have hInt11 : (60600161015999706208849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (60600161015999706208849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3672379515165090544673888648147481240405904801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (824086532529588574801 : Int) * (824086532529588574801 : Int) * (3672379515165090544673888648147481240405904801 : Int) = (679118613096640648269621418823754372189601 : Int) * 60600161015999706208849 * 60600161015999706208849 := rfl
  have hBridge15 : (q11EdgeS001G022082P03LogP1 * (q11EdgeS001G022082P03LogY ^ 2)) = N3.frac (679118613096640648269621418823754372189601) (3672379515165090544673888648147481240405904801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3672379515165090544673888648147481240405904801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3672379515165090544673888648147481240405904801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (679118613096640648269621418823754372189601 : Int) * 3672379515165090544673888648147481240405904801 = (679118613096640648269621418823754372189601 : Int) * 3672379515165090544673888648147481240405904801 := rfl
  have hBridge19 : (q11EdgeS001G022082P03LogP1 * (q11EdgeS001G022082P03LogY ^ 2)) = q11EdgeS001G022082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P03LogY ^ 2) 1 q11EdgeS001G022082P03LogP1 q11EdgeS001G022082P03LogP2 q11EdgeS001G022082P03LogP1_exact hBridge19
theorem q11EdgeS001G022082P03LogP3_exact : (q11EdgeS001G022082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G022082P03LogP3 := by
  have hBridge1 : q11EdgeS001G022082P03LogP3 = N3.frac (559652503043113831113425770189340793776261126325715303342844401) (222546789930863421916852124114685794324771651055236068057521317784049) := rfl
  have hBridge2 : q11EdgeS001G022082P03LogP2 = N3.frac (679118613096640648269621418823754372189601) (3672379515165090544673888648147481240405904801) := rfl
  have hBridge3 : q11EdgeS001G022082P03LogY = N3.frac (-28706907401) (246170999543) := rfl
  have hInt4 : (246170999543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (246170999543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (60600161015999706208849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28706907401 : Int) * (-28706907401 : Int) * (60600161015999706208849 : Int) = (824086532529588574801 : Int) * 246170999543 * 246170999543 := rfl
  have hBridge8 : (q11EdgeS001G022082P03LogY * q11EdgeS001G022082P03LogY) = N3.frac (824086532529588574801) (60600161015999706208849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P03LogY ^ 2) = (q11EdgeS001G022082P03LogY * q11EdgeS001G022082P03LogY) := pow_two q11EdgeS001G022082P03LogY
  have hBridge10 : (q11EdgeS001G022082P03LogY ^ 2) = N3.frac (824086532529588574801) (60600161015999706208849) := hBridge9.trans hBridge8
  have hInt11 : (3672379515165090544673888648147481240405904801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (60600161015999706208849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (222546789930863421916852124114685794324771651055236068057521317784049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (679118613096640648269621418823754372189601 : Int) * (824086532529588574801 : Int) * (222546789930863421916852124114685794324771651055236068057521317784049 : Int) = (559652503043113831113425770189340793776261126325715303342844401 : Int) * 3672379515165090544673888648147481240405904801 * 60600161015999706208849 := rfl
  have hBridge15 : (q11EdgeS001G022082P03LogP2 * (q11EdgeS001G022082P03LogY ^ 2)) = N3.frac (559652503043113831113425770189340793776261126325715303342844401) (222546789930863421916852124114685794324771651055236068057521317784049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (222546789930863421916852124114685794324771651055236068057521317784049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (222546789930863421916852124114685794324771651055236068057521317784049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (559652503043113831113425770189340793776261126325715303342844401 : Int) * 222546789930863421916852124114685794324771651055236068057521317784049 = (559652503043113831113425770189340793776261126325715303342844401 : Int) * 222546789930863421916852124114685794324771651055236068057521317784049 := rfl
  have hBridge19 : (q11EdgeS001G022082P03LogP2 * (q11EdgeS001G022082P03LogY ^ 2)) = q11EdgeS001G022082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P03LogY ^ 2) 2 q11EdgeS001G022082P03LogP2 q11EdgeS001G022082P03LogP3 q11EdgeS001G022082P03LogP2_exact hBridge19
theorem q11EdgeS001G022082P03LogP4_exact : (q11EdgeS001G022082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G022082P03LogP4 := by
  have hBridge1 : q11EdgeS001G022082P03LogP4 = N3.frac (461202090654304695033911710871333002720484958417832807508387238649919689407092539201) (13486371303404185493788416941636426835717180602983954010245350519396862382911625187474849601) := rfl
  have hBridge2 : q11EdgeS001G022082P03LogP3 = N3.frac (559652503043113831113425770189340793776261126325715303342844401) (222546789930863421916852124114685794324771651055236068057521317784049) := rfl
  have hBridge3 : q11EdgeS001G022082P03LogY = N3.frac (-28706907401) (246170999543) := rfl
  have hInt4 : (246170999543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (246170999543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (60600161015999706208849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28706907401 : Int) * (-28706907401 : Int) * (60600161015999706208849 : Int) = (824086532529588574801 : Int) * 246170999543 * 246170999543 := rfl
  have hBridge8 : (q11EdgeS001G022082P03LogY * q11EdgeS001G022082P03LogY) = N3.frac (824086532529588574801) (60600161015999706208849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P03LogY ^ 2) = (q11EdgeS001G022082P03LogY * q11EdgeS001G022082P03LogY) := pow_two q11EdgeS001G022082P03LogY
  have hBridge10 : (q11EdgeS001G022082P03LogY ^ 2) = N3.frac (824086532529588574801) (60600161015999706208849) := hBridge9.trans hBridge8
  have hInt11 : (222546789930863421916852124114685794324771651055236068057521317784049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (60600161015999706208849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13486371303404185493788416941636426835717180602983954010245350519396862382911625187474849601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (559652503043113831113425770189340793776261126325715303342844401 : Int) * (824086532529588574801 : Int) * (13486371303404185493788416941636426835717180602983954010245350519396862382911625187474849601 : Int) = (461202090654304695033911710871333002720484958417832807508387238649919689407092539201 : Int) * 222546789930863421916852124114685794324771651055236068057521317784049 * 60600161015999706208849 := rfl
  have hBridge15 : (q11EdgeS001G022082P03LogP3 * (q11EdgeS001G022082P03LogY ^ 2)) = N3.frac (461202090654304695033911710871333002720484958417832807508387238649919689407092539201) (13486371303404185493788416941636426835717180602983954010245350519396862382911625187474849601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13486371303404185493788416941636426835717180602983954010245350519396862382911625187474849601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13486371303404185493788416941636426835717180602983954010245350519396862382911625187474849601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (461202090654304695033911710871333002720484958417832807508387238649919689407092539201 : Int) * 13486371303404185493788416941636426835717180602983954010245350519396862382911625187474849601 = (461202090654304695033911710871333002720484958417832807508387238649919689407092539201 : Int) * 13486371303404185493788416941636426835717180602983954010245350519396862382911625187474849601 := rfl
  have hBridge19 : (q11EdgeS001G022082P03LogP3 * (q11EdgeS001G022082P03LogY ^ 2)) = q11EdgeS001G022082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P03LogY ^ 2) 3 q11EdgeS001G022082P03LogP3 q11EdgeS001G022082P03LogP4 q11EdgeS001G022082P03LogP3_exact hBridge19
theorem q11EdgeS001G022082P03LogP5_exact : (q11EdgeS001G022082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G022082P03LogP5 := by
  have hBridge1 : q11EdgeS001G022082P03LogP5 = N3.frac (380070431682702924886668749224755757753483837538533530191468224803536048492634858519436855468577813274001) (817276272507851467675361494013035303173000773112715990446807329610925890562316441207191808061888245789152170319249) := rfl
  have hBridge2 : q11EdgeS001G022082P03LogP4 = N3.frac (461202090654304695033911710871333002720484958417832807508387238649919689407092539201) (13486371303404185493788416941636426835717180602983954010245350519396862382911625187474849601) := rfl
  have hBridge3 : q11EdgeS001G022082P03LogY = N3.frac (-28706907401) (246170999543) := rfl
  have hInt4 : (246170999543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (246170999543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (60600161015999706208849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28706907401 : Int) * (-28706907401 : Int) * (60600161015999706208849 : Int) = (824086532529588574801 : Int) * 246170999543 * 246170999543 := rfl
  have hBridge8 : (q11EdgeS001G022082P03LogY * q11EdgeS001G022082P03LogY) = N3.frac (824086532529588574801) (60600161015999706208849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P03LogY ^ 2) = (q11EdgeS001G022082P03LogY * q11EdgeS001G022082P03LogY) := pow_two q11EdgeS001G022082P03LogY
  have hBridge10 : (q11EdgeS001G022082P03LogY ^ 2) = N3.frac (824086532529588574801) (60600161015999706208849) := hBridge9.trans hBridge8
  have hInt11 : (13486371303404185493788416941636426835717180602983954010245350519396862382911625187474849601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (60600161015999706208849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (817276272507851467675361494013035303173000773112715990446807329610925890562316441207191808061888245789152170319249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (461202090654304695033911710871333002720484958417832807508387238649919689407092539201 : Int) * (824086532529588574801 : Int) * (817276272507851467675361494013035303173000773112715990446807329610925890562316441207191808061888245789152170319249 : Int) = (380070431682702924886668749224755757753483837538533530191468224803536048492634858519436855468577813274001 : Int) * 13486371303404185493788416941636426835717180602983954010245350519396862382911625187474849601 * 60600161015999706208849 := rfl
  have hBridge15 : (q11EdgeS001G022082P03LogP4 * (q11EdgeS001G022082P03LogY ^ 2)) = N3.frac (380070431682702924886668749224755757753483837538533530191468224803536048492634858519436855468577813274001) (817276272507851467675361494013035303173000773112715990446807329610925890562316441207191808061888245789152170319249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (817276272507851467675361494013035303173000773112715990446807329610925890562316441207191808061888245789152170319249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (817276272507851467675361494013035303173000773112715990446807329610925890562316441207191808061888245789152170319249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (380070431682702924886668749224755757753483837538533530191468224803536048492634858519436855468577813274001 : Int) * 817276272507851467675361494013035303173000773112715990446807329610925890562316441207191808061888245789152170319249 = (380070431682702924886668749224755757753483837538533530191468224803536048492634858519436855468577813274001 : Int) * 817276272507851467675361494013035303173000773112715990446807329610925890562316441207191808061888245789152170319249 := rfl
  have hBridge19 : (q11EdgeS001G022082P03LogP4 * (q11EdgeS001G022082P03LogY ^ 2)) = q11EdgeS001G022082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P03LogY ^ 2) 4 q11EdgeS001G022082P03LogP4 q11EdgeS001G022082P03LogP5 q11EdgeS001G022082P03LogP4_exact hBridge19
theorem q11EdgeS001G022082P03LogP6_exact : (q11EdgeS001G022082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G022082P03LogP6 := by
  have hBridge1 : q11EdgeS001G022082P03LogP6 = N3.frac (313210924162422535994954820815611718300624281971167824275824541540193365362661422246035091884686362357832197024679289297048801) (49527073708531852956802040681857033991428555385272349708305185282867524128389929488800356982762106103109637234245381758277551759798834401) := rfl
  have hBridge2 : q11EdgeS001G022082P03LogP5 = N3.frac (380070431682702924886668749224755757753483837538533530191468224803536048492634858519436855468577813274001) (817276272507851467675361494013035303173000773112715990446807329610925890562316441207191808061888245789152170319249) := rfl
  have hBridge3 : q11EdgeS001G022082P03LogY = N3.frac (-28706907401) (246170999543) := rfl
  have hInt4 : (246170999543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (246170999543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (60600161015999706208849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28706907401 : Int) * (-28706907401 : Int) * (60600161015999706208849 : Int) = (824086532529588574801 : Int) * 246170999543 * 246170999543 := rfl
  have hBridge8 : (q11EdgeS001G022082P03LogY * q11EdgeS001G022082P03LogY) = N3.frac (824086532529588574801) (60600161015999706208849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P03LogY ^ 2) = (q11EdgeS001G022082P03LogY * q11EdgeS001G022082P03LogY) := pow_two q11EdgeS001G022082P03LogY
  have hBridge10 : (q11EdgeS001G022082P03LogY ^ 2) = N3.frac (824086532529588574801) (60600161015999706208849) := hBridge9.trans hBridge8
  have hInt11 : (817276272507851467675361494013035303173000773112715990446807329610925890562316441207191808061888245789152170319249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (60600161015999706208849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49527073708531852956802040681857033991428555385272349708305185282867524128389929488800356982762106103109637234245381758277551759798834401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (380070431682702924886668749224755757753483837538533530191468224803536048492634858519436855468577813274001 : Int) * (824086532529588574801 : Int) * (49527073708531852956802040681857033991428555385272349708305185282867524128389929488800356982762106103109637234245381758277551759798834401 : Int) = (313210924162422535994954820815611718300624281971167824275824541540193365362661422246035091884686362357832197024679289297048801 : Int) * 817276272507851467675361494013035303173000773112715990446807329610925890562316441207191808061888245789152170319249 * 60600161015999706208849 := rfl
  have hBridge15 : (q11EdgeS001G022082P03LogP5 * (q11EdgeS001G022082P03LogY ^ 2)) = N3.frac (313210924162422535994954820815611718300624281971167824275824541540193365362661422246035091884686362357832197024679289297048801) (49527073708531852956802040681857033991428555385272349708305185282867524128389929488800356982762106103109637234245381758277551759798834401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49527073708531852956802040681857033991428555385272349708305185282867524128389929488800356982762106103109637234245381758277551759798834401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49527073708531852956802040681857033991428555385272349708305185282867524128389929488800356982762106103109637234245381758277551759798834401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (313210924162422535994954820815611718300624281971167824275824541540193365362661422246035091884686362357832197024679289297048801 : Int) * 49527073708531852956802040681857033991428555385272349708305185282867524128389929488800356982762106103109637234245381758277551759798834401 = (313210924162422535994954820815611718300624281971167824275824541540193365362661422246035091884686362357832197024679289297048801 : Int) * 49527073708531852956802040681857033991428555385272349708305185282867524128389929488800356982762106103109637234245381758277551759798834401 := rfl
  have hBridge19 : (q11EdgeS001G022082P03LogP5 * (q11EdgeS001G022082P03LogY ^ 2)) = q11EdgeS001G022082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P03LogY ^ 2) 5 q11EdgeS001G022082P03LogP5 q11EdgeS001G022082P03LogP6 q11EdgeS001G022082P03LogP5_exact hBridge19
def q11EdgeS001G022082P03LogPositive : QI := ⟨((1266638582765 : Rat) / 1099511627776), ((633319291385 : Rat) / 549755813888)⟩
theorem q11EdgeS001G022082P03LogPositive_exact : logPos q11EdgeS001G022082P03LogArgument q11EdgeS001G022082P03LogK = q11EdgeS001G022082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G022082P03LogArgument q11EdgeS001G022082P03LogK q11EdgeS001G022082P03LogDown q11EdgeS001G022082P03LogUp q11EdgeS001G022082P03LogY q11EdgeS001G022082P03LogH0 q11EdgeS001G022082P03LogP6 q11EdgeS001G022082P03LogPositive
    q11EdgeS001G022082P03LogDown_exact q11EdgeS001G022082P03LogUp_exact q11EdgeS001G022082P03LogY_exact q11EdgeS001G022082P03LogH0_exact q11EdgeS001G022082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P03LogDown = N3.frac (108732046071) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G022082P03LogUp = N3.frac (869856368569) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G022082P03LogY = N3.frac (-28706907401) (246170999543) := rfl
  have hBridge7 : q11EdgeS001G022082P03LogH0 = N3.frac (406400663811764858270942522825343855858691528984725594871822903039447976953048011890050760598306752415498174590593396) (404551754891386476499303939536452475070635382690794415271169628157408315828346638397559944990634681665630324308028255) := rfl
  have hBridge8 : q11EdgeS001G022082P03LogP6 = N3.frac (313210924162422535994954820815611718300624281971167824275824541540193365362661422246035091884686362357832197024679289297048801) (49527073708531852956802040681857033991428555385272349708305185282867524128389929488800356982762106103109637234245381758277551759798834401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (108732046071 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108732046070 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G022082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (246170999543 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 246170999542 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-28706907401 : Int) * 1 < (0 : Int) * 246170999543 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28706907400 rfl
  have hBridge16 : q11EdgeS001G022082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G022082P03LogY) = N3.frac (28706907401) (246170999543) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-28706907401) (246170999543))
  have hInt18 : (246170999543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (404551754891386476499303939536452475070635382690794415271169628157408315828346638397559944990634681665630324308028255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (99588909868487348320946530339446141872454601685095182112026050754212842447844319987411315470604635359589833044038565352836087465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-28706907401 : Int) * (406400663811764858270942522825343855858691528984725594871822903039447976953048011890050760598306752415498174590593396 : Int) * (99588909868487348320946530339446141872454601685095182112026050754212842447844319987411315470604635359589833044038565352836087465 : Int) = (-11666506223749265480769835971740474966119749063587625195380060541624434524547931402034834177685211298984739175256695704614123796 : Int) * 246170999543 * 404551754891386476499303939536452475070635382690794415271169628157408315828346638397559944990634681665630324308028255 := rfl
  have hBridge22 : (q11EdgeS001G022082P03LogY * q11EdgeS001G022082P03LogH0) = N3.frac (-11666506223749265480769835971740474966119749063587625195380060541624434524547931402034834177685211298984739175256695704614123796) (99588909868487348320946530339446141872454601685095182112026050754212842447844319987411315470604635359589833044038565352836087465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99588909868487348320946530339446141872454601685095182112026050754212842447844319987411315470604635359589833044038565352836087465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (99588909868487348320946530339446141872454601685095182112026050754212842447844319987411315470604635359589833044038565352836087465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-11666506223749265480769835971740474966119749063587625195380060541624434524547931402034834177685211298984739175256695704614123796 : Int) * (99588909868487348320946530339446141872454601685095182112026050754212842447844319987411315470604635359589833044038565352836087465 : Int) = (-23333012447498530961539671943480949932239498127175250390760121083248869049095862804069668355370422597969478350513391409228247592 : Int) * 1 * 99588909868487348320946530339446141872454601685095182112026050754212842447844319987411315470604635359589833044038565352836087465 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G022082P03LogY * q11EdgeS001G022082P03LogH0)) = N3.frac (-23333012447498530961539671943480949932239498127175250390760121083248869049095862804069668355370422597969478350513391409228247592) (99588909868487348320946530339446141872454601685095182112026050754212842447844319987411315470604635359589833044038565352836087465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (246170999543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (49527073708531852956802040681857033991428555385272349708305185282867524128389929488800356982762106103109637234245381758277551759798834401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12192129239269122089429858355434895323095294373665029788973731949573311607939418805513274902421767280386320018470315656766803730728597709100503678743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28706907401 : Int) * (313210924162422535994954820815611718300624281971167824275824541540193365362661422246035091884686362357832197024679289297048801 : Int) * (12192129239269122089429858355434895323095294373665029788973731949573311607939418805513274902421767280386320018470315656766803730728597709100503678743 : Int) = (8991316996912297224642757444332312892426518343038428483316734996917608859100482231331890822130217974133820907083856069572870312885076201 : Int) * 246170999543 * 49527073708531852956802040681857033991428555385272349708305185282867524128389929488800356982762106103109637234245381758277551759798834401 := rfl
  have hBridge32 : ((-q11EdgeS001G022082P03LogY) * q11EdgeS001G022082P03LogP6) = N3.frac (8991316996912297224642757444332312892426518343038428483316734996917608859100482231331890822130217974133820907083856069572870312885076201) (12192129239269122089429858355434895323095294373665029788973731949573311607939418805513274902421767280386320018470315656766803730728597709100503678743) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (246170999543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (246170999543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (60600161015999706208849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-28706907401 : Int) * (-28706907401 : Int) * (60600161015999706208849 : Int) = (824086532529588574801 : Int) * 246170999543 * 246170999543 := rfl
  have hBridge37 : (q11EdgeS001G022082P03LogY * q11EdgeS001G022082P03LogY) = N3.frac (824086532529588574801) (60600161015999706208849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G022082P03LogY ^ 2) = (q11EdgeS001G022082P03LogY * q11EdgeS001G022082P03LogY) := pow_two q11EdgeS001G022082P03LogY
  have hBridge39 : (q11EdgeS001G022082P03LogY ^ 2) = N3.frac (824086532529588574801) (60600161015999706208849) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (60600161015999706208849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (60600161015999706208849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 60600161015999706208849 - (824086532529588574801 : Int) * 1) * (60600161015999706208849 : Int) = (59776074483470117634048 : Int) * 1 * 60600161015999706208849 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G022082P03LogY ^ 2)) = N3.frac (59776074483470117634048) (60600161015999706208849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (12192129239269122089429858355434895323095294373665029788973731949573311607939418805513274902421767280386320018470315656766803730728597709100503678743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (60600161015999706208849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (12026331503083418122143146621528114136844295811935650543029102304808797120941005700638751459551899242572043109570214213482771474207446835072321191936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (59776074483470117634048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (8991316996912297224642757444332312892426518343038428483316734996917608859100482231331890822130217974133820907083856069572870312885076201 : Int) * 60600161015999706208849 * (12026331503083418122143146621528114136844295811935650543029102304808797120941005700638751459551899242572043109570214213482771474207446835072321191936 : Int) = (8991316996912297224642757444332312892426518343038428483316734996917608859100482231331890822130217974133820907083856069572870312885076201 : Int) * 12192129239269122089429858355434895323095294373665029788973731949573311607939418805513274902421767280386320018470315656766803730728597709100503678743 * (59776074483470117634048 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G022082P03LogY) * q11EdgeS001G022082P03LogP6) / ((1 : Rat) - (q11EdgeS001G022082P03LogY ^ 2))) = N3.frac (8991316996912297224642757444332312892426518343038428483316734996917608859100482231331890822130217974133820907083856069572870312885076201) (12026331503083418122143146621528114136844295811935650543029102304808797120941005700638751459551899242572043109570214213482771474207446835072321191936) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (12026331503083418122143146621528114136844295811935650543029102304808797120941005700638751459551899242572043109570214213482771474207446835072321191936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (6013165751541709061071573310764057068422147905967825271514551152404398560470502850319375729775949621286021554785107106741385737103723417536160595968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (8991316996912297224642757444332312892426518343038428483316734996917608859100482231331890822130217974133820907083856069572870312885076201 : Int) * (6013165751541709061071573310764057068422147905967825271514551152404398560470502850319375729775949621286021554785107106741385737103723417536160595968 : Int) = (8991316996912297224642757444332312892426518343038428483316734996917608859100482231331890822130217974133820907083856069572870312885076201 : Int) * 1 * 12026331503083418122143146621528114136844295811935650543029102304808797120941005700638751459551899242572043109570214213482771474207446835072321191936 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G022082P03LogY) * q11EdgeS001G022082P03LogP6) / ((1 : Rat) - (q11EdgeS001G022082P03LogY ^ 2)))) = N3.frac (8991316996912297224642757444332312892426518343038428483316734996917608859100482231331890822130217974133820907083856069572870312885076201) (6013165751541709061071573310764057068422147905967825271514551152404398560470502850319375729775949621286021554785107106741385737103723417536160595968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G022082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G022082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G022082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G022082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((869856368569 : Int) * 137438953472 - (108732046071 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS001G022082P03LogUp - q11EdgeS001G022082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (869856368568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (108732046071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (869856368568 : Int) = (1 : Int) * 1099511627776 * (108732046071 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G022082P03LogUp - q11EdgeS001G022082P03LogDown) / q11EdgeS001G022082P03LogDown) = N3.frac (1) (869856368568) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (99588909868487348320946530339446141872454601685095182112026050754212842447844319987411315470604635359589833044038565352836087465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6013165751541709061071573310764057068422147905967825271514551152404398560470502850319375729775949621286021554785107106741385737103723417536160595968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (90197486273125635916073599661460856026332218589517379072718267286065978407057542754790635946639244319290323321776606601120786056555851263042408939520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-23333012447498530961539671943480949932239498127175250390760121083248869049095862804069668355370422597969478350513391409228247592 : Int) * 6013165751541709061071573310764057068422147905967825271514551152404398560470502850319375729775949621286021554785107106741385737103723417536160595968 - (8991316996912297224642757444332312892426518343038428483316734996917608859100482231331890822130217974133820907083856069572870312885076201 : Int) * 99588909868487348320946530339446141872454601685095182112026050754212842447844319987411315470604635359589833044038565352836087465) * (90197486273125635916073599661460856026332218589517379072718267286065978407057542754790635946639244319290323321776606601120786056555851263042408939520 : Int) = (-21132664999913772397334102362074146429824096711629894025598522011879283987199743526003938350238537964519781463359579901758078671686083164504794221991 : Int) * 99588909868487348320946530339446141872454601685095182112026050754212842447844319987411315470604635359589833044038565352836087465 * 6013165751541709061071573310764057068422147905967825271514551152404398560470502850319375729775949621286021554785107106741385737103723417536160595968 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G022082P03LogY * q11EdgeS001G022082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G022082P03LogY) * q11EdgeS001G022082P03LogP6) / ((1 : Rat) - (q11EdgeS001G022082P03LogY ^ 2))))) = N3.frac (-21132664999913772397334102362074146429824096711629894025598522011879283987199743526003938350238537964519781463359579901758078671686083164504794221991) (90197486273125635916073599661460856026332218589517379072718267286065978407057542754790635946639244319290323321776606601120786056555851263042408939520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G022082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (90197486273125635916073599661460856026332218589517379072718267286065978407057542754790635946639244319290323321776606601120786056555851263042408939520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (8601902606308520881278381315370641329415532931281793505927874306303594437318567538718284220374988967827827770402584705459669690757355810455552000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-21132664999913772397334102362074146429824096711629894025598522011879283987199743526003938350238537964519781463359579901758078671686083164504794221991 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 90197486273125635916073599661460856026332218589517379072718267286065978407057542754790635946639244319290323321776606601120786056555851263042408939520) * (8601902606308520881278381315370641329415532931281793505927874306303594437318567538718284220374988967827827770402584705459669690757355810455552000000000000000000000 : Int) = (9909401093264487739964871496485556378614009891615082757986032301989623060599761815457776675425587253414598625514598300728491133891836258059179737599504563147081993 : Int) * 90197486273125635916073599661460856026332218589517379072718267286065978407057542754790635946639244319290323321776606601120786056555851263042408939520 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G022082P03LogY * q11EdgeS001G022082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G022082P03LogY) * q11EdgeS001G022082P03LogP6) / ((1 : Rat) - (q11EdgeS001G022082P03LogY ^ 2))))) + ((q11EdgeS001G022082P03LogK : Rat) * L2.lo)) = N3.frac (9909401093264487739964871496485556378614009891615082757986032301989623060599761815457776675425587253414598625514598300728491133891836258059179737599504563147081993) (8601902606308520881278381315370641329415532931281793505927874306303594437318567538718284220374988967827827770402584705459669690757355810455552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (99588909868487348320946530339446141872454601685095182112026050754212842447844319987411315470604635359589833044038565352836087465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6013165751541709061071573310764057068422147905967825271514551152404398560470502850319375729775949621286021554785107106741385737103723417536160595968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (90197486273125635916073599661460856026332218589517379072718267286065978407057542754790635946639244319290323321776606601120786056555851263042408939520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-23333012447498530961539671943480949932239498127175250390760121083248869049095862804069668355370422597969478350513391409228247592 : Int) * 6013165751541709061071573310764057068422147905967825271514551152404398560470502850319375729775949621286021554785107106741385737103723417536160595968 + (8991316996912297224642757444332312892426518343038428483316734996917608859100482231331890822130217974133820907083856069572870312885076201 : Int) * 99588909868487348320946530339446141872454601685095182112026050754212842447844319987411315470604635359589833044038565352836087465) * (90197486273125635916073599661460856026332218589517379072718267286065978407057542754790635946639244319290323321776606601120786056555851263042408939520 : Int) = (-21132664999644032887426733445334863706494127324857098475307369157379781937292215260230923883298581239855874924135565274545562989598897055118241935961 : Int) * 99588909868487348320946530339446141872454601685095182112026050754212842447844319987411315470604635359589833044038565352836087465 * 6013165751541709061071573310764057068422147905967825271514551152404398560470502850319375729775949621286021554785107106741385737103723417536160595968 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G022082P03LogY * q11EdgeS001G022082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G022082P03LogY) * q11EdgeS001G022082P03LogP6) / ((1 : Rat) - (q11EdgeS001G022082P03LogY ^ 2))))) = N3.frac (-21132664999644032887426733445334863706494127324857098475307369157379781937292215260230923883298581239855874924135565274545562989598897055118241935961) (90197486273125635916073599661460856026332218589517379072718267286065978407057542754790635946639244319290323321776606601120786056555851263042408939520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (90197486273125635916073599661460856026332218589517379072718267286065978407057542754790635946639244319290323321776606601120786056555851263042408939520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (869856368568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (90197486273125635916073599661460856026332218589517379072718267286065978407057542754790635946639244319290323321776606601120786056555851263042408939520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-21132664999644032887426733445334863706494127324857098475307369157379781937292215260230923883298581239855874924135565274545562989598897055118241935961 : Int) * 869856368568 + (1 : Int) * 90197486273125635916073599661460856026332218589517379072718267286065978407057542754790635946639244319290323321776606601120786056555851263042408939520) * (90197486273125635916073599661460856026332218589517379072718267286065978407057542754790635946639244319290323321776606601120786056555851263042408939520 : Int) = (-21132664999540340496898383185449233195082589638046051513493504842757159853343274583252331897833056214002157164568185024145988258458729855964115743321 : Int) * 90197486273125635916073599661460856026332218589517379072718267286065978407057542754790635946639244319290323321776606601120786056555851263042408939520 * 869856368568 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G022082P03LogY * q11EdgeS001G022082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G022082P03LogY) * q11EdgeS001G022082P03LogP6) / ((1 : Rat) - (q11EdgeS001G022082P03LogY ^ 2))))) + ((q11EdgeS001G022082P03LogUp - q11EdgeS001G022082P03LogDown) / q11EdgeS001G022082P03LogDown)) = N3.frac (-21132664999540340496898383185449233195082589638046051513493504842757159853343274583252331897833056214002157164568185024145988258458729855964115743321) (90197486273125635916073599661460856026332218589517379072718267286065978407057542754790635946639244319290323321776606601120786056555851263042408939520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G022082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (90197486273125635916073599661460856026332218589517379072718267286065978407057542754790635946639244319290323321776606601120786056555851263042408939520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (8601902606308520881278381315370641329415532931281793505927874306303594437318567538718284220374988967827827770402584705459669690757355810455552000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-21132664999540340496898383185449233195082589638046051513493504842757159853343274583252331897833056214002157164568185024145988258458729855964115743321 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 90197486273125635916073599661460856026332218589517379072718267286065978407057542754790635946639244319290323321776606601120786056555851263042408939520) * (8601902606308520881278381315370641329415532931281793505927874306303594437318567538718284220374988967827827770402584705459669690757355810455552000000000000000000000 : Int) = (9909401093300100981219307431426959243697099173928121033147554366799532775489469903123691059239406836928545689979613079461808610152107952408747155772637621935961847 : Int) * 90197486273125635916073599661460856026332218589517379072718267286065978407057542754790635946639244319290323321776606601120786056555851263042408939520 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G022082P03LogY * q11EdgeS001G022082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G022082P03LogY) * q11EdgeS001G022082P03LogP6) / ((1 : Rat) - (q11EdgeS001G022082P03LogY ^ 2))))) + ((q11EdgeS001G022082P03LogUp - q11EdgeS001G022082P03LogDown) / q11EdgeS001G022082P03LogDown)) + ((q11EdgeS001G022082P03LogK : Rat) * L2.hi)) = N3.frac (9909401093300100981219307431426959243697099173928121033147554366799532775489469903123691059239406836928545689979613079461808610152107952408747155772637621935961847) (8601902606308520881278381315370641329415532931281793505927874306303594437318567538718284220374988967827827770402584705459669690757355810455552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (8601902606308520881278381315370641329415532931281793505927874306303594437318567538718284220374988967827827770402584705459669690757355810455552000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1266638582765 : Int) * 8601902606308520881278381315370641329415532931281793505927874306303594437318567538718284220374988967827827770402584705459669690757355810455552000000000000000000000 ≤ (9909401093264487739964871496485556378614009891615082757986032301989623060599761815457776675425587253414598625514598300728491133891836258059179737599504563147081993 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3326267257713537425173512942883632872307915670310502186884490910183190489807161506834095500652401310008518468445878279873862762047157521626532996987903427968237568 rfl
  have hInt115 : (9909401093264487739964871496485556378614009891615082757986032301989623060599761815457776675425587253414598625514598300728491133891836258059179737599504563147081993 : Int) * 1099511627776 < ((1266638582765 : Int)+1) * 8601902606308520881278381315370641329415532931281793505927874306303594437318567538718284220374988967827827770402584705459669690757355810455552000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5275635348594983456104868372487008457107617260971291319043383396120403947511406031884188719722587657819309301956706425585806928710198288829019003012096572031762431 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G022082P03LogY * q11EdgeS001G022082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G022082P03LogY) * q11EdgeS001G022082P03LogP6) / ((1 : Rat) - (q11EdgeS001G022082P03LogY ^ 2))))) + ((q11EdgeS001G022082P03LogK : Rat) * L2.lo))) = N3.frac (1266638582765) 1099511627776 := root129_rdn_cert (1266638582765 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (8601902606308520881278381315370641329415532931281793505927874306303594437318567538718284220374988967827827770402584705459669690757355810455552000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1266638582770 : Int)-1) * 8601902606308520881278381315370641329415532931281793505927874306303594437318567538718284220374988967827827770402584705459669690757355810455552000000000000000000000 < (9909401093300100981219307431426959243697099173928121033147554366799532775489469903123691059239406836928545689979613079461808610152107952408747155772637621935961847 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8075829694523704908190287045898677841394104256219842964057392318947816519554523970545755812558756287322413355801905185554751693328147796799538655787094827201462271 rfl
  have hInt119 : (9909401093300100981219307431426959243697099173928121033147554366799532775489469903123691059239406836928545689979613079461808610152107952408747155772637621935961847 : Int) * 1099511627776 ≤ (1266638582770 : Int) * 8601902606308520881278381315370641329415532931281793505927874306303594437318567538718284220374988967827827770402584705459669690757355810455552000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 526072911784815973088094269471963488021428675061950541870481987355777917764043568172528407816232680505414414600679519904917997429208013656013344212905172798537728 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G022082P03LogY * q11EdgeS001G022082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G022082P03LogY) * q11EdgeS001G022082P03LogP6) / ((1 : Rat) - (q11EdgeS001G022082P03LogY ^ 2))))) + ((q11EdgeS001G022082P03LogUp - q11EdgeS001G022082P03LogDown) / q11EdgeS001G022082P03LogDown)) + ((q11EdgeS001G022082P03LogK : Rat) * L2.hi))) = N3.frac (1266638582770) 1099511627776 := root129_rup_cert (1266638582770 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G022082P03LogPositive.lo = N3.frac (1266638582765) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G022082P03LogPositive.hi = N3.frac (633319291385) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1266638582765 : Int) * 1099511627776 = (1266638582765 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G022082P03LogY * q11EdgeS001G022082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G022082P03LogY) * q11EdgeS001G022082P03LogP6) / ((1 : Rat) - (q11EdgeS001G022082P03LogY ^ 2))))) + ((q11EdgeS001G022082P03LogK : Rat) * L2.lo))) = q11EdgeS001G022082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1266638582770 : Int) * 549755813888 = (633319291385 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G022082P03LogY * q11EdgeS001G022082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G022082P03LogY) * q11EdgeS001G022082P03LogP6) / ((1 : Rat) - (q11EdgeS001G022082P03LogY ^ 2))))) + ((q11EdgeS001G022082P03LogUp - q11EdgeS001G022082P03LogDown) / q11EdgeS001G022082P03LogDown)) + ((q11EdgeS001G022082P03LogK : Rat) * L2.hi))) = q11EdgeS001G022082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G022082P03LogValue : QI := ⟨((1266638582765 : Rat) / 1099511627776), ((633319291385 : Rat) / 549755813888)⟩
theorem q11EdgeS001G022082P03LogValue_exact : logI q11EdgeS001G022082P03LogArgument = q11EdgeS001G022082P03LogValue := by
  refine q11LogI082_exact q11EdgeS001G022082P03LogArgument q11EdgeS001G022082P03LogK q11EdgeS001G022082P03LogPositive q11EdgeS001G022082P03LogValue q11EdgeS001G022082P03LogK_exact q11EdgeS001G022082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P03LogArgument = N3.frac (19403698090692431598287734827884568736321) (6131642085830783018866212149793376562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6131642085830783018866212149793376562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6131642085830783018866212149793376562499 rfl
  have hInt7 : (0 : Int) * 6131642085830783018866212149793376562500 < (19403698090692431598287734827884568736321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19403698090692431598287734827884568736320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G022082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G022082P03LogPositive.lo = N3.frac (1266638582765) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G022082P03LogPositive.hi = N3.frac (633319291385) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G022082P03LogValue.lo = N3.frac (1266638582765) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G022082P03LogValue.hi = N3.frac (633319291385) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1266638582765 : Int) * 1099511627776 = (1266638582765 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G022082P03LogPositive.lo = q11EdgeS001G022082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (633319291385 : Int) * 549755813888 = (633319291385 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G022082P03LogPositive.hi = q11EdgeS001G022082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G022082P03AtanMagnitude : Rat := ((139032492145228476639 : Rat) / 8582786178125000000)
def q11EdgeS001G022082P03AtanReduced : Rat := ((8582786178125000000 : Rat) / 139032492145228476639)
def q11EdgeS001G022082P03AtanRatio : Rat := ((8582786178125000000 : Rat) / 139032492145228476639)
def q11EdgeS001G022082P03AtanDown : Rat := ((67875307821 : Rat) / 1099511627776)
def q11EdgeS001G022082P03AtanUp : Rat := ((33937653911 : Rat) / 549755813888)
def q11EdgeS001G022082P03AtanIndex : Nat := 0
theorem q11EdgeS001G022082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G022082P03AtanArgument = q11EdgeS001G022082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G022082P03AtanArgument = N3.frac (139032492145228476639) (8582786178125000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (8582786178125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8582786178124999999 rfl
  have hInt5 : (0 : Int) * 8582786178125000000 ≤ (139032492145228476639 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139032492145228476639 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G022082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G022082P03AtanMagnitude = N3.frac (139032492145228476639) (8582786178125000000) := rfl
  have hInt8 : (8582786178125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8582786178125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (139032492145228476639 : Int) * 8582786178125000000 = (139032492145228476639 : Int) * 8582786178125000000 := rfl
  have hBridge11 : q11EdgeS001G022082P03AtanArgument = q11EdgeS001G022082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G022082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G022082P03AtanMagnitude = q11EdgeS001G022082P03AtanReduced := by
  have hBridge1 : q11EdgeS001G022082P03AtanMagnitude = N3.frac (139032492145228476639) (8582786178125000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (8582786178125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8582786178124999999 rfl
  have hInt5 : (1 : Int) * 8582786178125000000 < (139032492145228476639 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130449705967103476638 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G022082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (8582786178125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (139032492145228476639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (139032492145228476639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 8582786178125000000 * (139032492145228476639 : Int) = (8582786178125000000 : Int) * 1 * (139032492145228476639 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G022082P03AtanMagnitude) = N3.frac (8582786178125000000) (139032492145228476639) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G022082P03AtanReduced = N3.frac (8582786178125000000) (139032492145228476639) := rfl
  have hInt14 : (139032492145228476639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (139032492145228476639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (8582786178125000000 : Int) * 139032492145228476639 = (8582786178125000000 : Int) * 139032492145228476639 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G022082P03AtanMagnitude) = q11EdgeS001G022082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G022082P03AtanIndex_exact : atIdx q11EdgeS001G022082P03AtanReduced = q11EdgeS001G022082P03AtanIndex := by
  have hBridge1 : q11EdgeS001G022082P03AtanReduced = N3.frac (8582786178125000000) (139032492145228476639) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (139032492145228476639 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139032492145228476638 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (8582786178125000000 : Int) * 8 < (1 : Int) * 139032492145228476639 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70370202720228476638 rfl
  have hBridge13 : q11EdgeS001G022082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G022082P03AtanIndex]
theorem q11EdgeS001G022082P03AtanRatio_exact : (q11EdgeS001G022082P03AtanReduced - (q11EdgeS001G022082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G022082P03AtanReduced * ((q11EdgeS001G022082P03AtanIndex : Rat) / 4)) = q11EdgeS001G022082P03AtanRatio := by
  have hBridge1 : q11EdgeS001G022082P03AtanReduced = N3.frac (8582786178125000000) (139032492145228476639) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G022082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G022082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G022082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G022082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (139032492145228476639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (139032492145228476639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((8582786178125000000 : Int) * 1 - (0 : Int) * 139032492145228476639) * (139032492145228476639 : Int) = (8582786178125000000 : Int) * 139032492145228476639 * 1 := rfl
  have hBridge16 : (q11EdgeS001G022082P03AtanReduced - ((q11EdgeS001G022082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (8582786178125000000) (139032492145228476639) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (139032492145228476639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8582786178125000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 139032492145228476639 * 1 := rfl
  have hBridge22 : (q11EdgeS001G022082P03AtanReduced * ((q11EdgeS001G022082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G022082P03AtanReduced * ((q11EdgeS001G022082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (139032492145228476639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (139032492145228476639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (8582786178125000000 : Int) * 1 * (139032492145228476639 : Int) = (8582786178125000000 : Int) * 139032492145228476639 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G022082P03AtanReduced - ((q11EdgeS001G022082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G022082P03AtanReduced * ((q11EdgeS001G022082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (8582786178125000000) (139032492145228476639) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G022082P03AtanRatio = N3.frac (8582786178125000000) (139032492145228476639) := rfl
  have hInt35 : (139032492145228476639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (139032492145228476639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (8582786178125000000 : Int) * 139032492145228476639 = (8582786178125000000 : Int) * 139032492145228476639 := rfl
  have hBridge38 : ((q11EdgeS001G022082P03AtanReduced - ((q11EdgeS001G022082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G022082P03AtanReduced * ((q11EdgeS001G022082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G022082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G022082P03AtanDown_exact : rdn q11EdgeS001G022082P03AtanRatio = q11EdgeS001G022082P03AtanDown := by
  have hBridge1 : q11EdgeS001G022082P03AtanRatio = N3.frac (8582786178125000000) (139032492145228476639) := rfl
  have hInt2 : 0 < (139032492145228476639 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (67875307821 : Int) * 139032492145228476639 ≤ (8582786178125000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85425145352967506381 rfl
  have hInt4 : (8582786178125000000 : Int) * 1099511627776 < ((67875307821 : Int)+1) * 139032492145228476639 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53607346792260970257 rfl
  have hBridge5 : (rdn q11EdgeS001G022082P03AtanRatio) = N3.frac (67875307821) 1099511627776 := root129_rdn_cert (67875307821 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G022082P03AtanDown = N3.frac (67875307821) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (67875307821 : Int) * 1099511627776 = (67875307821 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G022082P03AtanRatio) = q11EdgeS001G022082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G022082P03AtanUp_exact : rup q11EdgeS001G022082P03AtanRatio = q11EdgeS001G022082P03AtanUp := by
  have hBridge1 : q11EdgeS001G022082P03AtanRatio = N3.frac (8582786178125000000) (139032492145228476639) := rfl
  have hInt2 : 0 < (139032492145228476639 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((67875307822 : Int)-1) * 139032492145228476639 < (8582786178125000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85425145352967506380 rfl
  have hInt4 : (8582786178125000000 : Int) * 1099511627776 ≤ (67875307822 : Int) * 139032492145228476639 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53607346792260970258 rfl
  have hBridge5 : (rup q11EdgeS001G022082P03AtanRatio) = N3.frac (67875307822) 1099511627776 := root129_rup_cert (67875307822 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G022082P03AtanUp = N3.frac (33937653911) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (67875307822 : Int) * 549755813888 = (33937653911 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G022082P03AtanRatio) = q11EdgeS001G022082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G022082P03AtanH0 : Rat := ((992906203912981727798102202675193294065036474741939973362492810422004768058141219585367188454202956876447886733664033415877 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G022082P03AtanH1 : Rat := ((820479779947231680315294930033422935335536040882392994942129426054215985081738228473801901971006089 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G022082P03AtanH2 : Rat := ((135677991011321792528248034249789927566943655128803362817835459239211183477 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G022082P03AtanH3 : Rat := ((16029015643193387500641716776761936764389008001655 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G022082P03AtanH4 : Rat := ((13256720499054761387855567 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G022082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G022082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G022082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G022082P03AtanP1 : Rat := ((4607057411795503768041 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G022082P03AtanP2 : Rat := ((21224977995579885981696254248669429132977681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G022082P03AtanP3 : Rat := ((97784692189732788926579849228541254987776216034532055889854092921 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G022082P03AtanP4 : Rat := ((450499690912850354427560206155635611270841365796022905255169591934957025711361644137761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G022082P03AtanP5 : Rat := ((2075477940031630782121946214312695353896039734149247875064686951128220946248788887666810826373200813993096201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G022082P03AtanP6 : Rat := ((9561846026640788690971773534296789512598102059809975801195950710670335997901499273573521400749366147215540621286471998255702312241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G022082P03AtanH6_exact : hsum (-q11EdgeS001G022082P03AtanDown ^ 2) 6 0 = q11EdgeS001G022082P03AtanH6 := by
  have hBridge1 : q11EdgeS001G022082P03AtanDown = N3.frac (67875307821) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67875307821 : Int) * (67875307821 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4607057411795503768041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G022082P03AtanDown * q11EdgeS001G022082P03AtanDown) = N3.frac (4607057411795503768041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P03AtanDown ^ 2) = (q11EdgeS001G022082P03AtanDown * q11EdgeS001G022082P03AtanDown) := pow_two q11EdgeS001G022082P03AtanDown
  have hBridge8 : (q11EdgeS001G022082P03AtanDown ^ 2) = N3.frac (4607057411795503768041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P03AtanDown ^ 2)) = N3.frac (-4607057411795503768041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4607057411795503768041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G022082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G022082P03AtanH5_exact : hsum (-q11EdgeS001G022082P03AtanDown ^ 2) 5 1 = q11EdgeS001G022082P03AtanH5 := by
  have hBridge1 : q11EdgeS001G022082P03AtanDown = N3.frac (67875307821) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67875307821 : Int) * (67875307821 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4607057411795503768041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G022082P03AtanDown * q11EdgeS001G022082P03AtanDown) = N3.frac (4607057411795503768041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P03AtanDown ^ 2) = (q11EdgeS001G022082P03AtanDown * q11EdgeS001G022082P03AtanDown) := pow_two q11EdgeS001G022082P03AtanDown
  have hBridge8 : (q11EdgeS001G022082P03AtanDown ^ 2) = N3.frac (4607057411795503768041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P03AtanDown ^ 2)) = N3.frac (-4607057411795503768041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4607057411795503768041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4607057411795503768041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G022082P03AtanDown ^ 2)) * q11EdgeS001G022082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G022082P03AtanDown ^ 2)) * q11EdgeS001G022082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G022082P03AtanDown ^ 2)) * q11EdgeS001G022082P03AtanH6)) = q11EdgeS001G022082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082P03AtanDown ^ 2) 5 0 q11EdgeS001G022082P03AtanH6 q11EdgeS001G022082P03AtanH5 q11EdgeS001G022082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ca18f1ef19982bc4 : q11EdgeS001G022082P03AtanH4 = N3.frac (13256720499054761387855567) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G022082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P03AtanH4_exact : hsum (-q11EdgeS001G022082P03AtanDown ^ 2) 4 2 = q11EdgeS001G022082P03AtanH4 := by
  have hBridge1 : q11EdgeS001G022082P03AtanDown = N3.frac (67875307821) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67875307821 : Int) * (67875307821 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4607057411795503768041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G022082P03AtanDown * q11EdgeS001G022082P03AtanDown) = N3.frac (4607057411795503768041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P03AtanDown ^ 2) = (q11EdgeS001G022082P03AtanDown * q11EdgeS001G022082P03AtanDown) := pow_two q11EdgeS001G022082P03AtanDown
  have hBridge8 : (q11EdgeS001G022082P03AtanDown ^ 2) = N3.frac (4607057411795503768041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P03AtanDown ^ 2)) = N3.frac (-4607057411795503768041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4607057411795503768041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P03AtanH4 = N3.frac (13256720499054761387855567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ca18f1ef19982bc4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4607057411795503768041 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4607057411795503768041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G022082P03AtanDown ^ 2)) * q11EdgeS001G022082P03AtanH5) = N3.frac (-4607057411795503768041) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4607057411795503768041 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13256720499054761387855567 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G022082P03AtanDown ^ 2)) * q11EdgeS001G022082P03AtanH5)) = N3.frac (13256720499054761387855567) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13256720499054761387855567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13256720499054761387855567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G022082P03AtanDown ^ 2)) * q11EdgeS001G022082P03AtanH5)) = q11EdgeS001G022082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082P03AtanDown ^ 2) 4 1 q11EdgeS001G022082P03AtanH5 q11EdgeS001G022082P03AtanH4 q11EdgeS001G022082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_894d7afc41597838 : q11EdgeS001G022082P03AtanH3 = N3.frac (16029015643193387500641716776761936764389008001655) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G022082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P03AtanH3_exact : hsum (-q11EdgeS001G022082P03AtanDown ^ 2) 3 3 = q11EdgeS001G022082P03AtanH3 := by
  have hBridge1 : q11EdgeS001G022082P03AtanDown = N3.frac (67875307821) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67875307821 : Int) * (67875307821 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4607057411795503768041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G022082P03AtanDown * q11EdgeS001G022082P03AtanDown) = N3.frac (4607057411795503768041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P03AtanDown ^ 2) = (q11EdgeS001G022082P03AtanDown * q11EdgeS001G022082P03AtanDown) := pow_two q11EdgeS001G022082P03AtanDown
  have hBridge8 : (q11EdgeS001G022082P03AtanDown ^ 2) = N3.frac (4607057411795503768041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P03AtanDown ^ 2)) = N3.frac (-4607057411795503768041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4607057411795503768041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P03AtanH3 = N3.frac (16029015643193387500641716776761936764389008001655) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_894d7afc41597838
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082P03AtanH4 = N3.frac (13256720499054761387855567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ca18f1ef19982bc4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4607057411795503768041 : Int) * (13256720499054761387855567 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-6786052492363514228402340445310921689464281583 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082P03AtanDown ^ 2)) * q11EdgeS001G022082P03AtanH4) = N3.frac (-6786052492363514228402340445310921689464281583) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-6786052492363514228402340445310921689464281583 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16029015643193387500641716776761936764389008001655 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G022082P03AtanDown ^ 2)) * q11EdgeS001G022082P03AtanH4)) = N3.frac (16029015643193387500641716776761936764389008001655) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16029015643193387500641716776761936764389008001655 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16029015643193387500641716776761936764389008001655 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G022082P03AtanDown ^ 2)) * q11EdgeS001G022082P03AtanH4)) = q11EdgeS001G022082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082P03AtanDown ^ 2) 3 2 q11EdgeS001G022082P03AtanH4 q11EdgeS001G022082P03AtanH3 q11EdgeS001G022082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b03573f42d4c7551 : q11EdgeS001G022082P03AtanH2 = N3.frac (135677991011321792528248034249789927566943655128803362817835459239211183477) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G022082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P03AtanH2_exact : hsum (-q11EdgeS001G022082P03AtanDown ^ 2) 2 4 = q11EdgeS001G022082P03AtanH2 := by
  have hBridge1 : q11EdgeS001G022082P03AtanDown = N3.frac (67875307821) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67875307821 : Int) * (67875307821 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4607057411795503768041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G022082P03AtanDown * q11EdgeS001G022082P03AtanDown) = N3.frac (4607057411795503768041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P03AtanDown ^ 2) = (q11EdgeS001G022082P03AtanDown * q11EdgeS001G022082P03AtanDown) := pow_two q11EdgeS001G022082P03AtanDown
  have hBridge8 : (q11EdgeS001G022082P03AtanDown ^ 2) = N3.frac (4607057411795503768041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P03AtanDown ^ 2)) = N3.frac (-4607057411795503768041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4607057411795503768041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P03AtanH2 = N3.frac (135677991011321792528248034249789927566943655128803362817835459239211183477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b03573f42d4c7551
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082P03AtanH3 = N3.frac (16029015643193387500641716776761936764389008001655) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_894d7afc41597838
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4607057411795503768041 : Int) * (16029015643193387500641716776761936764389008001655 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-73846595322760169933174661482959630354520986123859391505643652064107855 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082P03AtanDown ^ 2)) * q11EdgeS001G022082P03AtanH3) = N3.frac (-73846595322760169933174661482959630354520986123859391505643652064107855) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-73846595322760169933174661482959630354520986123859391505643652064107855 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135677991011321792528248034249789927566943655128803362817835459239211183477 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G022082P03AtanDown ^ 2)) * q11EdgeS001G022082P03AtanH3)) = N3.frac (135677991011321792528248034249789927566943655128803362817835459239211183477) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135677991011321792528248034249789927566943655128803362817835459239211183477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135677991011321792528248034249789927566943655128803362817835459239211183477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G022082P03AtanDown ^ 2)) * q11EdgeS001G022082P03AtanH3)) = q11EdgeS001G022082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082P03AtanDown ^ 2) 2 3 q11EdgeS001G022082P03AtanH3 q11EdgeS001G022082P03AtanH2 q11EdgeS001G022082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_57b28937cb2d2a0b : q11EdgeS001G022082P03AtanH1 = N3.frac (820479779947231680315294930033422935335536040882392994942129426054215985081738228473801901971006089) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G022082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P03AtanH1_exact : hsum (-q11EdgeS001G022082P03AtanDown ^ 2) 1 5 = q11EdgeS001G022082P03AtanH1 := by
  have hBridge1 : q11EdgeS001G022082P03AtanDown = N3.frac (67875307821) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67875307821 : Int) * (67875307821 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4607057411795503768041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G022082P03AtanDown * q11EdgeS001G022082P03AtanDown) = N3.frac (4607057411795503768041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P03AtanDown ^ 2) = (q11EdgeS001G022082P03AtanDown * q11EdgeS001G022082P03AtanDown) := pow_two q11EdgeS001G022082P03AtanDown
  have hBridge8 : (q11EdgeS001G022082P03AtanDown ^ 2) = N3.frac (4607057411795503768041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P03AtanDown ^ 2)) = N3.frac (-4607057411795503768041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4607057411795503768041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P03AtanH1 = N3.frac (820479779947231680315294930033422935335536040882392994942129426054215985081738228473801901971006089) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_57b28937cb2d2a0b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082P03AtanH2 = N3.frac (135677991011321792528248034249789927566943655128803362817835459239211183477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b03573f42d4c7551
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4607057411795503768041 : Int) * (135677991011321792528248034249789927566943655128803362817835459239211183477 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-625076294106233802262808947284876262168400074972773829160530985779536447936127761679500499858557 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082P03AtanDown ^ 2)) * q11EdgeS001G022082P03AtanH2) = N3.frac (-625076294106233802262808947284876262168400074972773829160530985779536447936127761679500499858557) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-625076294106233802262808947284876262168400074972773829160530985779536447936127761679500499858557 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (820479779947231680315294930033422935335536040882392994942129426054215985081738228473801901971006089 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G022082P03AtanDown ^ 2)) * q11EdgeS001G022082P03AtanH2)) = N3.frac (820479779947231680315294930033422935335536040882392994942129426054215985081738228473801901971006089) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (820479779947231680315294930033422935335536040882392994942129426054215985081738228473801901971006089 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (820479779947231680315294930033422935335536040882392994942129426054215985081738228473801901971006089 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G022082P03AtanDown ^ 2)) * q11EdgeS001G022082P03AtanH2)) = q11EdgeS001G022082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082P03AtanDown ^ 2) 1 4 q11EdgeS001G022082P03AtanH2 q11EdgeS001G022082P03AtanH1 q11EdgeS001G022082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_69c0103136a06e0c : q11EdgeS001G022082P03AtanH0 = N3.frac (992906203912981727798102202675193294065036474741939973362492810422004768058141219585367188454202956876447886733664033415877) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G022082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P03AtanH0_exact : hsum (-q11EdgeS001G022082P03AtanDown ^ 2) 0 6 = q11EdgeS001G022082P03AtanH0 := by
  have hBridge1 : q11EdgeS001G022082P03AtanDown = N3.frac (67875307821) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67875307821 : Int) * (67875307821 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4607057411795503768041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G022082P03AtanDown * q11EdgeS001G022082P03AtanDown) = N3.frac (4607057411795503768041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P03AtanDown ^ 2) = (q11EdgeS001G022082P03AtanDown * q11EdgeS001G022082P03AtanDown) := pow_two q11EdgeS001G022082P03AtanDown
  have hBridge8 : (q11EdgeS001G022082P03AtanDown ^ 2) = N3.frac (4607057411795503768041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P03AtanDown ^ 2)) = N3.frac (-4607057411795503768041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4607057411795503768041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P03AtanH0 = N3.frac (992906203912981727798102202675193294065036474741939973362492810422004768058141219585367188454202956876447886733664033415877) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_69c0103136a06e0c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082P03AtanH1 = N3.frac (820479779947231680315294930033422935335536040882392994942129426054215985081738228473801901971006089) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_57b28937cb2d2a0b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4607057411795503768041 : Int) * (820479779947231680315294930033422935335536040882392994942129426054215985081738228473801901971006089 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1259999150478079219426678545966277551900255497311079077311041846144566418342640347046272558650108226374834475843751533883 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082P03AtanDown ^ 2)) * q11EdgeS001G022082P03AtanH1) = N3.frac (-1259999150478079219426678545966277551900255497311079077311041846144566418342640347046272558650108226374834475843751533883) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1259999150478079219426678545966277551900255497311079077311041846144566418342640347046272558650108226374834475843751533883 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992906203912981727798102202675193294065036474741939973362492810422004768058141219585367188454202956876447886733664033415877 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G022082P03AtanDown ^ 2)) * q11EdgeS001G022082P03AtanH1)) = N3.frac (992906203912981727798102202675193294065036474741939973362492810422004768058141219585367188454202956876447886733664033415877) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992906203912981727798102202675193294065036474741939973362492810422004768058141219585367188454202956876447886733664033415877 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992906203912981727798102202675193294065036474741939973362492810422004768058141219585367188454202956876447886733664033415877 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G022082P03AtanDown ^ 2)) * q11EdgeS001G022082P03AtanH1)) = q11EdgeS001G022082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082P03AtanDown ^ 2) 0 5 q11EdgeS001G022082P03AtanH1 q11EdgeS001G022082P03AtanH0 q11EdgeS001G022082P03AtanH1_exact hBridge33
theorem q11EdgeS001G022082P03AtanP0_exact : (q11EdgeS001G022082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G022082P03AtanP0 := by
  have hBridge1 : q11EdgeS001G022082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G022082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1ed27669041f8a19 : q11EdgeS001G022082P03AtanP1 = N3.frac (4607057411795503768041) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G022082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P03AtanP1_exact : (q11EdgeS001G022082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G022082P03AtanP1 := by
  have hBridge1 : q11EdgeS001G022082P03AtanP1 = N3.frac (4607057411795503768041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1ed27669041f8a19
  have hBridge2 : q11EdgeS001G022082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G022082P03AtanDown = N3.frac (67875307821) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67875307821 : Int) * (67875307821 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4607057411795503768041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G022082P03AtanDown * q11EdgeS001G022082P03AtanDown) = N3.frac (4607057411795503768041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P03AtanDown ^ 2) = (q11EdgeS001G022082P03AtanDown * q11EdgeS001G022082P03AtanDown) := pow_two q11EdgeS001G022082P03AtanDown
  have hBridge10 : (q11EdgeS001G022082P03AtanDown ^ 2) = N3.frac (4607057411795503768041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4607057411795503768041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4607057411795503768041 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P03AtanP0 * (q11EdgeS001G022082P03AtanDown ^ 2)) = N3.frac (4607057411795503768041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4607057411795503768041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4607057411795503768041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082P03AtanP0 * (q11EdgeS001G022082P03AtanDown ^ 2)) = q11EdgeS001G022082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P03AtanDown ^ 2) 0 q11EdgeS001G022082P03AtanP0 q11EdgeS001G022082P03AtanP1 q11EdgeS001G022082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_82d3378a15bca773 : q11EdgeS001G022082P03AtanP2 = N3.frac (21224977995579885981696254248669429132977681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G022082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P03AtanP2_exact : (q11EdgeS001G022082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G022082P03AtanP2 := by
  have hBridge1 : q11EdgeS001G022082P03AtanP2 = N3.frac (21224977995579885981696254248669429132977681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_82d3378a15bca773
  have hBridge2 : q11EdgeS001G022082P03AtanP1 = N3.frac (4607057411795503768041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1ed27669041f8a19
  have hBridge3 : q11EdgeS001G022082P03AtanDown = N3.frac (67875307821) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67875307821 : Int) * (67875307821 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4607057411795503768041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G022082P03AtanDown * q11EdgeS001G022082P03AtanDown) = N3.frac (4607057411795503768041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P03AtanDown ^ 2) = (q11EdgeS001G022082P03AtanDown * q11EdgeS001G022082P03AtanDown) := pow_two q11EdgeS001G022082P03AtanDown
  have hBridge10 : (q11EdgeS001G022082P03AtanDown ^ 2) = N3.frac (4607057411795503768041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4607057411795503768041 : Int) * (4607057411795503768041 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (21224977995579885981696254248669429132977681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P03AtanP1 * (q11EdgeS001G022082P03AtanDown ^ 2)) = N3.frac (21224977995579885981696254248669429132977681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21224977995579885981696254248669429132977681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (21224977995579885981696254248669429132977681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082P03AtanP1 * (q11EdgeS001G022082P03AtanDown ^ 2)) = q11EdgeS001G022082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P03AtanDown ^ 2) 1 q11EdgeS001G022082P03AtanP1 q11EdgeS001G022082P03AtanP2 q11EdgeS001G022082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_829e83e5346bdf9a : q11EdgeS001G022082P03AtanP3 = N3.frac (97784692189732788926579849228541254987776216034532055889854092921) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G022082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P03AtanP3_exact : (q11EdgeS001G022082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G022082P03AtanP3 := by
  have hBridge1 : q11EdgeS001G022082P03AtanP3 = N3.frac (97784692189732788926579849228541254987776216034532055889854092921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_829e83e5346bdf9a
  have hBridge2 : q11EdgeS001G022082P03AtanP2 = N3.frac (21224977995579885981696254248669429132977681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_82d3378a15bca773
  have hBridge3 : q11EdgeS001G022082P03AtanDown = N3.frac (67875307821) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67875307821 : Int) * (67875307821 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4607057411795503768041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G022082P03AtanDown * q11EdgeS001G022082P03AtanDown) = N3.frac (4607057411795503768041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P03AtanDown ^ 2) = (q11EdgeS001G022082P03AtanDown * q11EdgeS001G022082P03AtanDown) := pow_two q11EdgeS001G022082P03AtanDown
  have hBridge10 : (q11EdgeS001G022082P03AtanDown ^ 2) = N3.frac (4607057411795503768041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21224977995579885981696254248669429132977681 : Int) * (4607057411795503768041 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (97784692189732788926579849228541254987776216034532055889854092921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P03AtanP2 * (q11EdgeS001G022082P03AtanDown ^ 2)) = N3.frac (97784692189732788926579849228541254987776216034532055889854092921) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (97784692189732788926579849228541254987776216034532055889854092921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (97784692189732788926579849228541254987776216034532055889854092921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082P03AtanP2 * (q11EdgeS001G022082P03AtanDown ^ 2)) = q11EdgeS001G022082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P03AtanDown ^ 2) 2 q11EdgeS001G022082P03AtanP2 q11EdgeS001G022082P03AtanP3 q11EdgeS001G022082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1d97724787bd85d4 : q11EdgeS001G022082P03AtanP4 = N3.frac (450499690912850354427560206155635611270841365796022905255169591934957025711361644137761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G022082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P03AtanP4_exact : (q11EdgeS001G022082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G022082P03AtanP4 := by
  have hBridge1 : q11EdgeS001G022082P03AtanP4 = N3.frac (450499690912850354427560206155635611270841365796022905255169591934957025711361644137761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1d97724787bd85d4
  have hBridge2 : q11EdgeS001G022082P03AtanP3 = N3.frac (97784692189732788926579849228541254987776216034532055889854092921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_829e83e5346bdf9a
  have hBridge3 : q11EdgeS001G022082P03AtanDown = N3.frac (67875307821) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67875307821 : Int) * (67875307821 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4607057411795503768041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G022082P03AtanDown * q11EdgeS001G022082P03AtanDown) = N3.frac (4607057411795503768041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P03AtanDown ^ 2) = (q11EdgeS001G022082P03AtanDown * q11EdgeS001G022082P03AtanDown) := pow_two q11EdgeS001G022082P03AtanDown
  have hBridge10 : (q11EdgeS001G022082P03AtanDown ^ 2) = N3.frac (4607057411795503768041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (97784692189732788926579849228541254987776216034532055889854092921 : Int) * (4607057411795503768041 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (450499690912850354427560206155635611270841365796022905255169591934957025711361644137761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P03AtanP3 * (q11EdgeS001G022082P03AtanDown ^ 2)) = N3.frac (450499690912850354427560206155635611270841365796022905255169591934957025711361644137761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (450499690912850354427560206155635611270841365796022905255169591934957025711361644137761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (450499690912850354427560206155635611270841365796022905255169591934957025711361644137761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082P03AtanP3 * (q11EdgeS001G022082P03AtanDown ^ 2)) = q11EdgeS001G022082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P03AtanDown ^ 2) 3 q11EdgeS001G022082P03AtanP3 q11EdgeS001G022082P03AtanP4 q11EdgeS001G022082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cd78a11e26f7d28f : q11EdgeS001G022082P03AtanP5 = N3.frac (2075477940031630782121946214312695353896039734149247875064686951128220946248788887666810826373200813993096201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G022082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P03AtanP5_exact : (q11EdgeS001G022082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G022082P03AtanP5 := by
  have hBridge1 : q11EdgeS001G022082P03AtanP5 = N3.frac (2075477940031630782121946214312695353896039734149247875064686951128220946248788887666810826373200813993096201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cd78a11e26f7d28f
  have hBridge2 : q11EdgeS001G022082P03AtanP4 = N3.frac (450499690912850354427560206155635611270841365796022905255169591934957025711361644137761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1d97724787bd85d4
  have hBridge3 : q11EdgeS001G022082P03AtanDown = N3.frac (67875307821) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67875307821 : Int) * (67875307821 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4607057411795503768041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G022082P03AtanDown * q11EdgeS001G022082P03AtanDown) = N3.frac (4607057411795503768041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P03AtanDown ^ 2) = (q11EdgeS001G022082P03AtanDown * q11EdgeS001G022082P03AtanDown) := pow_two q11EdgeS001G022082P03AtanDown
  have hBridge10 : (q11EdgeS001G022082P03AtanDown ^ 2) = N3.frac (4607057411795503768041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (450499690912850354427560206155635611270841365796022905255169591934957025711361644137761 : Int) * (4607057411795503768041 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2075477940031630782121946214312695353896039734149247875064686951128220946248788887666810826373200813993096201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P03AtanP4 * (q11EdgeS001G022082P03AtanDown ^ 2)) = N3.frac (2075477940031630782121946214312695353896039734149247875064686951128220946248788887666810826373200813993096201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2075477940031630782121946214312695353896039734149247875064686951128220946248788887666810826373200813993096201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2075477940031630782121946214312695353896039734149247875064686951128220946248788887666810826373200813993096201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082P03AtanP4 * (q11EdgeS001G022082P03AtanDown ^ 2)) = q11EdgeS001G022082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P03AtanDown ^ 2) 4 q11EdgeS001G022082P03AtanP4 q11EdgeS001G022082P03AtanP5 q11EdgeS001G022082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ef0bdd296dfc88fc : q11EdgeS001G022082P03AtanP6 = N3.frac (9561846026640788690971773534296789512598102059809975801195950710670335997901499273573521400749366147215540621286471998255702312241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G022082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P03AtanP6_exact : (q11EdgeS001G022082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G022082P03AtanP6 := by
  have hBridge1 : q11EdgeS001G022082P03AtanP6 = N3.frac (9561846026640788690971773534296789512598102059809975801195950710670335997901499273573521400749366147215540621286471998255702312241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ef0bdd296dfc88fc
  have hBridge2 : q11EdgeS001G022082P03AtanP5 = N3.frac (2075477940031630782121946214312695353896039734149247875064686951128220946248788887666810826373200813993096201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cd78a11e26f7d28f
  have hBridge3 : q11EdgeS001G022082P03AtanDown = N3.frac (67875307821) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67875307821 : Int) * (67875307821 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4607057411795503768041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G022082P03AtanDown * q11EdgeS001G022082P03AtanDown) = N3.frac (4607057411795503768041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P03AtanDown ^ 2) = (q11EdgeS001G022082P03AtanDown * q11EdgeS001G022082P03AtanDown) := pow_two q11EdgeS001G022082P03AtanDown
  have hBridge10 : (q11EdgeS001G022082P03AtanDown ^ 2) = N3.frac (4607057411795503768041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2075477940031630782121946214312695353896039734149247875064686951128220946248788887666810826373200813993096201 : Int) * (4607057411795503768041 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (9561846026640788690971773534296789512598102059809975801195950710670335997901499273573521400749366147215540621286471998255702312241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P03AtanP5 * (q11EdgeS001G022082P03AtanDown ^ 2)) = N3.frac (9561846026640788690971773534296789512598102059809975801195950710670335997901499273573521400749366147215540621286471998255702312241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9561846026640788690971773534296789512598102059809975801195950710670335997901499273573521400749366147215540621286471998255702312241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (9561846026640788690971773534296789512598102059809975801195950710670335997901499273573521400749366147215540621286471998255702312241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082P03AtanP5 * (q11EdgeS001G022082P03AtanDown ^ 2)) = q11EdgeS001G022082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P03AtanDown ^ 2) 5 q11EdgeS001G022082P03AtanP5 q11EdgeS001G022082P03AtanP6 q11EdgeS001G022082P03AtanP5_exact hBridge19
def q11EdgeS001G022082P03AtanSeries : QI := ⟨((1059163587332627182563190968351862177324417060871294617918067811696556505819755059996657975389467802961954276172079370299334431502848924841234881275987663485411 : Rat) / (5005 * 2 ^ 520)), ((1059163587348252033797719153811887296781606500507246835145471765188326996409595953178880037835504323039991981599366335016145784307072008580642243306430775199261 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G022082P03AtanShifted : QI := ⟨((1059163587332627182563190968351862177324417060871294617918067811696556505819755059996657975389467802961954276172079370299334431502848924841234881275987663485411 : Rat) / (5005 * 2 ^ 520)), ((1059163587348252033797719153811887296781606500507246835145471765188326996409595953178880037835504323039991981599366335016145784307072008580642243306430775199261 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G022082P03AtanPositive : QI := ⟨((494495235096587439609641781139413822709608948852644214009874442467235393700021984571345213914731411165375197856862706180355693053214586765522876863065517128644814876833062423 : Rat) / (95462799072265625 * 2 ^ 520)), ((494495235096885459997680873511972595245236322994040891978061541212291805434124026144207479912204168341397178770617425243846842438676565448529103419944361699177705817098576361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G022082P03AtanValue : QI := ⟨((1659319543037 : Rat) / 1099511627776), ((1659319543039 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0fe220332221b291 : q11EdgeS001G022082P03AtanSeries.lo = N3.frac (1059163587332627182563190968351862177324417060871294617918067811696556505819755059996657975389467802961954276172079370299334431502848924841234881275987663485411) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G022082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_afadc1b1e35c0a87 : q11EdgeS001G022082P03AtanSeries.hi = N3.frac (1059163587348252033797719153811887296781606500507246835145471765188326996409595953178880037835504323039991981599366335016145784307072008580642243306430775199261) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G022082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P03AtanSeries_exact : atser q11EdgeS001G022082P03AtanRatio = q11EdgeS001G022082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G022082P03AtanRatio q11EdgeS001G022082P03AtanDown q11EdgeS001G022082P03AtanUp q11EdgeS001G022082P03AtanH0 q11EdgeS001G022082P03AtanP6 q11EdgeS001G022082P03AtanSeries
    q11EdgeS001G022082P03AtanDown_exact q11EdgeS001G022082P03AtanUp_exact q11EdgeS001G022082P03AtanH0_exact q11EdgeS001G022082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P03AtanDown = N3.frac (67875307821) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G022082P03AtanUp = N3.frac (33937653911) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G022082P03AtanH0 = N3.frac (992906203912981727798102202675193294065036474741939973362492810422004768058141219585367188454202956876447886733664033415877) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_69c0103136a06e0c
  have hBridge7 : q11EdgeS001G022082P03AtanP6 = N3.frac (9561846026640788690971773534296789512598102059809975801195950710670335997901499273573521400749366147215540621286471998255702312241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ef0bdd296dfc88fc
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (67875307821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67875307821 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G022082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (67875307821 : Int) * (992906203912981727798102202675193294065036474741939973362492810422004768058141219585367188454202956876447886733664033415877 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (67393814227974229472244619546196874515339323116701867230683739923292970543876043704445151903642342859197288977112388511299081483674017 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G022082P03AtanDown * q11EdgeS001G022082P03AtanH0) = N3.frac (67393814227974229472244619546196874515339323116701867230683739923292970543876043704445151903642342859197288977112388511299081483674017) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (67875307821 : Int) * (9561846026640788690971773534296789512598102059809975801195950710670335997901499273573521400749366147215540621286471998255702312241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (649013242395249298993924772262695688939640734769976260272736254425492765111061473231210655750794327312891621704748871904702769511899331336861 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G022082P03AtanDown * q11EdgeS001G022082P03AtanP6) = N3.frac (649013242395249298993924772262695688939640734769976260272736254425492765111061473231210655750794327312891621704748871904702769511899331336861) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (649013242395249298993924772262695688939640734769976260272736254425492765111061473231210655750794327312891621704748871904702769511899331336861 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (649013242395249298993924772262695688939640734769976260272736254425492765111061473231210655750794327312891621704748871904702769511899331336861 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G022082P03AtanDown * q11EdgeS001G022082P03AtanP6) / (13 : Rat)) = N3.frac (649013242395249298993924772262695688939640734769976260272736254425492765111061473231210655750794327312891621704748871904702769511899331336861) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((67393814227974229472244619546196874515339323116701867230683739923292970543876043704445151903642342859197288977112388511299081483674017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (649013242395249298993924772262695688939640734769976260272736254425492765111061473231210655750794327312891621704748871904702769511899331336861 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1059163587332627182563190968351862177324417060871294617918067811696556505819755059996657975389467802961954276172079370299334431502848924841234881275987663485411 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G022082P03AtanDown * q11EdgeS001G022082P03AtanH0) - ((q11EdgeS001G022082P03AtanDown * q11EdgeS001G022082P03AtanP6) / (13 : Rat))) = N3.frac (1059163587332627182563190968351862177324417060871294617918067811696556505819755059996657975389467802961954276172079370299334431502848924841234881275987663485411) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((67393814227974229472244619546196874515339323116701867230683739923292970543876043704445151903642342859197288977112388511299081483674017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (649013242395249298993924772262695688939640734769976260272736254425492765111061473231210655750794327312891621704748871904702769511899331336861 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1059163587332627682303387612693822402646491703146975101441433584578276915826670967626087110906802190994159204283711401225883144159480291462367405438472792868381 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G022082P03AtanDown * q11EdgeS001G022082P03AtanH0) + ((q11EdgeS001G022082P03AtanDown * q11EdgeS001G022082P03AtanP6) / (13 : Rat))) = N3.frac (1059163587332627682303387612693822402646491703146975101441433584578276915826670967626087110906802190994159204283711401225883144159480291462367405438472792868381) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((33937653911 : Int) * 1099511627776 - (67875307821 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G022082P03AtanUp - q11EdgeS001G022082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1059163587332627682303387612693822402646491703146975101441433584578276915826670967626087110906802190994159204283711401225883144159480291462367405438472792868381 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1059163587348252033797719153811887296781606500507246835145471765188326996409595953178880037835504323039991981599366335016145784307072008580642243306430775199261 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G022082P03AtanDown * q11EdgeS001G022082P03AtanH0) + ((q11EdgeS001G022082P03AtanDown * q11EdgeS001G022082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G022082P03AtanUp - q11EdgeS001G022082P03AtanDown)) = N3.frac (1059163587348252033797719153811887296781606500507246835145471765188326996409595953178880037835504323039991981599366335016145784307072008580642243306430775199261) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G022082P03AtanSeries.lo = N3.frac (1059163587332627182563190968351862177324417060871294617918067811696556505819755059996657975389467802961954276172079370299334431502848924841234881275987663485411) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0fe220332221b291
  have hBridge52 : q11EdgeS001G022082P03AtanSeries.hi = N3.frac (1059163587348252033797719153811887296781606500507246835145471765188326996409595953178880037835504323039991981599366335016145784307072008580642243306430775199261) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_afadc1b1e35c0a87
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1059163587332627182563190968351862177324417060871294617918067811696556505819755059996657975389467802961954276172079370299334431502848924841234881275987663485411 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1059163587332627182563190968351862177324417060871294617918067811696556505819755059996657975389467802961954276172079370299334431502848924841234881275987663485411 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G022082P03AtanDown * q11EdgeS001G022082P03AtanH0) - ((q11EdgeS001G022082P03AtanDown * q11EdgeS001G022082P03AtanP6) / (13 : Rat))) = q11EdgeS001G022082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1059163587348252033797719153811887296781606500507246835145471765188326996409595953178880037835504323039991981599366335016145784307072008580642243306430775199261 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1059163587348252033797719153811887296781606500507246835145471765188326996409595953178880037835504323039991981599366335016145784307072008580642243306430775199261 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G022082P03AtanDown * q11EdgeS001G022082P03AtanH0) + ((q11EdgeS001G022082P03AtanDown * q11EdgeS001G022082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G022082P03AtanUp - q11EdgeS001G022082P03AtanDown)) = q11EdgeS001G022082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_625ff013c8a39cd4 : q11EdgeS001G022082P03AtanShifted.lo = N3.frac (1059163587332627182563190968351862177324417060871294617918067811696556505819755059996657975389467802961954276172079370299334431502848924841234881275987663485411) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G022082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6436d3fbd0603020 : q11EdgeS001G022082P03AtanShifted.hi = N3.frac (1059163587348252033797719153811887296781606500507246835145471765188326996409595953178880037835504323039991981599366335016145784307072008580642243306430775199261) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G022082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P03AtanShifted_exact : atanS q11EdgeS001G022082P03AtanReduced = q11EdgeS001G022082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G022082P03AtanReduced q11EdgeS001G022082P03AtanRatio q11EdgeS001G022082P03AtanIndex q11EdgeS001G022082P03AtanSeries q11EdgeS001G022082P03AtanShifted
    q11EdgeS001G022082P03AtanIndex_exact q11EdgeS001G022082P03AtanRatio_exact q11EdgeS001G022082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P03AtanSeries.lo = N3.frac (1059163587332627182563190968351862177324417060871294617918067811696556505819755059996657975389467802961954276172079370299334431502848924841234881275987663485411) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0fe220332221b291
  have hBridge5 : q11EdgeS001G022082P03AtanSeries.hi = N3.frac (1059163587348252033797719153811887296781606500507246835145471765188326996409595953178880037835504323039991981599366335016145784307072008580642243306430775199261) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_afadc1b1e35c0a87
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1059163587332627182563190968351862177324417060871294617918067811696556505819755059996657975389467802961954276172079370299334431502848924841234881275987663485411 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1059163587332627182563190968351862177324417060871294617918067811696556505819755059996657975389467802961954276172079370299334431502848924841234881275987663485411 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G022082P03AtanSeries.lo) = N3.frac (1059163587332627182563190968351862177324417060871294617918067811696556505819755059996657975389467802961954276172079370299334431502848924841234881275987663485411) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1059163587348252033797719153811887296781606500507246835145471765188326996409595953178880037835504323039991981599366335016145784307072008580642243306430775199261 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1059163587348252033797719153811887296781606500507246835145471765188326996409595953178880037835504323039991981599366335016145784307072008580642243306430775199261 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G022082P03AtanSeries.hi) = N3.frac (1059163587348252033797719153811887296781606500507246835145471765188326996409595953178880037835504323039991981599366335016145784307072008580642243306430775199261) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G022082P03AtanShifted.lo = N3.frac (1059163587332627182563190968351862177324417060871294617918067811696556505819755059996657975389467802961954276172079370299334431502848924841234881275987663485411) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_625ff013c8a39cd4
  have hBridge17 : q11EdgeS001G022082P03AtanShifted.hi = N3.frac (1059163587348252033797719153811887296781606500507246835145471765188326996409595953178880037835504323039991981599366335016145784307072008580642243306430775199261) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6436d3fbd0603020
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1059163587332627182563190968351862177324417060871294617918067811696556505819755059996657975389467802961954276172079370299334431502848924841234881275987663485411 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1059163587332627182563190968351862177324417060871294617918067811696556505819755059996657975389467802961954276172079370299334431502848924841234881275987663485411 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G022082P03AtanSeries.lo) = q11EdgeS001G022082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1059163587348252033797719153811887296781606500507246835145471765188326996409595953178880037835504323039991981599366335016145784307072008580642243306430775199261 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1059163587348252033797719153811887296781606500507246835145471765188326996409595953178880037835504323039991981599366335016145784307072008580642243306430775199261 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G022082P03AtanSeries.hi) = q11EdgeS001G022082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G022082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_1039e2573ae42a7d : q11EdgeS001G022082P03AtanPositive.lo = N3.frac (494495235096587439609641781139413822709608948852644214009874442467235393700021984571345213914731411165375197856862706180355693053214586765522876863065517128644814876833062423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G022082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_800767561f760592 : q11EdgeS001G022082P03AtanPositive.hi = N3.frac (494495235096885459997680873511972595245236322994040891978061541212291805434124026144207479912204168341397178770617425243846842438676565448529103419944361699177705817098576361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G022082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P03AtanPositive_exact : atanP q11EdgeS001G022082P03AtanMagnitude = q11EdgeS001G022082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G022082P03AtanMagnitude q11EdgeS001G022082P03AtanReduced q11EdgeS001G022082P03AtanShifted q11EdgeS001G022082P03AtanPositive
    q11EdgeS001G022082P03AtanReduced_exact q11EdgeS001G022082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P03AtanMagnitude = N3.frac (139032492145228476639) (8582786178125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8582786178125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8582786178124999999 rfl
  have hInt7 : (1 : Int) * 8582786178125000000 < (139032492145228476639 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130449705967103476638 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G022082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G022082P03AtanShifted.lo = N3.frac (1059163587332627182563190968351862177324417060871294617918067811696556505819755059996657975389467802961954276172079370299334431502848924841234881275987663485411) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_625ff013c8a39cd4
  have hBridge24 : q11EdgeS001G022082P03AtanShifted.hi = N3.frac (1059163587348252033797719153811887296781606500507246835145471765188326996409595953178880037835504323039991981599366335016145784307072008580642243306430775199261) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6436d3fbd0603020
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1059163587348252033797719153811887296781606500507246835145471765188326996409595953178880037835504323039991981599366335016145784307072008580642243306430775199261 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (494495235096587439609641781139413822709608948852644214009874442467235393700021984571345213914731411165375197856862706180355693053214586765522876863065517128644814876833062423 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G022082P03AtanShifted.hi) = N3.frac (494495235096587439609641781139413822709608948852644214009874442467235393700021984571345213914731411165375197856862706180355693053214586765522876863065517128644814876833062423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1059163587332627182563190968351862177324417060871294617918067811696556505819755059996657975389467802961954276172079370299334431502848924841234881275987663485411 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (494495235096885459997680873511972595245236322994040891978061541212291805434124026144207479912204168341397178770617425243846842438676565448529103419944361699177705817098576361 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G022082P03AtanShifted.lo) = N3.frac (494495235096885459997680873511972595245236322994040891978061541212291805434124026144207479912204168341397178770617425243846842438676565448529103419944361699177705817098576361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G022082P03AtanPositive.lo = N3.frac (494495235096587439609641781139413822709608948852644214009874442467235393700021984571345213914731411165375197856862706180355693053214586765522876863065517128644814876833062423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1039e2573ae42a7d
  have hBridge46 : q11EdgeS001G022082P03AtanPositive.hi = N3.frac (494495235096885459997680873511972595245236322994040891978061541212291805434124026144207479912204168341397178770617425243846842438676565448529103419944361699177705817098576361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_800767561f760592
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (494495235096587439609641781139413822709608948852644214009874442467235393700021984571345213914731411165375197856862706180355693053214586765522876863065517128644814876833062423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (494495235096587439609641781139413822709608948852644214009874442467235393700021984571345213914731411165375197856862706180355693053214586765522876863065517128644814876833062423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G022082P03AtanShifted.hi) = q11EdgeS001G022082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (494495235096885459997680873511972595245236322994040891978061541212291805434124026144207479912204168341397178770617425243846842438676565448529103419944361699177705817098576361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (494495235096885459997680873511972595245236322994040891978061541212291805434124026144207479912204168341397178770617425243846842438676565448529103419944361699177705817098576361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G022082P03AtanShifted.lo) = q11EdgeS001G022082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G022082P03AtanValue_exact : atanI q11EdgeS001G022082P03AtanArgument = q11EdgeS001G022082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G022082P03AtanArgument q11EdgeS001G022082P03AtanMagnitude q11EdgeS001G022082P03AtanPositive q11EdgeS001G022082P03AtanValue
    q11EdgeS001G022082P03AtanMagnitude_exact q11EdgeS001G022082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P03AtanArgument = N3.frac (139032492145228476639) (8582786178125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8582786178125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8582786178124999999 rfl
  have hInt7 : (0 : Int) * 8582786178125000000 ≤ (139032492145228476639 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139032492145228476639 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G022082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G022082P03AtanPositive.lo = N3.frac (494495235096587439609641781139413822709608948852644214009874442467235393700021984571345213914731411165375197856862706180355693053214586765522876863065517128644814876833062423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1039e2573ae42a7d
  have hBridge10 : q11EdgeS001G022082P03AtanPositive.hi = N3.frac (494495235096885459997680873511972595245236322994040891978061541212291805434124026144207479912204168341397178770617425243846842438676565448529103419944361699177705817098576361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_800767561f760592
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1659319543037 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (494495235096587439609641781139413822709608948852644214009874442467235393700021984571345213914731411165375197856862706180355693053214586765522876863065517128644814876833062423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 173699760181913856489711975941509054162591358894348785304519770836068451470862199319003695480285275929475806628660383976573606862640295674488298704381310968901416527748661248 rfl
  have hInt13 : (494495235096587439609641781139413822709608948852644214009874442467235393700021984571345213914731411165375197856862706180355693053214586765522876863065517128644814876833062423 : Int) * 1099511627776 < ((1659319543037 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 153966639668489944698608312710933620974294509914562000122757695110354541549245723624811640761537730201327950452508379131449040517602832170149886907315226631098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G022082P03AtanPositive.lo) = N3.frac (1659319543037) 1099511627776 := root129_rdn_cert (1659319543037 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1659319543039 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (494495235096885459997680873511972595245236322994040891978061541212291805434124026144207479912204168341397178770617425243846842438676565448529103419944361699177705817098576361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 173710242294807670575113512165243474617337269005711284777064403597848077913367670704355904061175460637127075048223575047033210992386038527148356857403334847319828135344603135 rfl
  have hInt17 : (494495235096885459997680873511972595245236322994040891978061541212291805434124026144207479912204168341397178770617425243846842438676565448529103419944361699177705817098576361 : Int) * 1099511627776 ≤ (1659319543039 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 153956157555596130613206776487199200519548599803199500650213062348574915106740252239459432180647545493676682032945188060989436387857089317489828754293202752680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G022082P03AtanPositive.hi) = N3.frac (1659319543039) 1099511627776 := root129_rup_cert (1659319543039 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G022082P03AtanValue.lo = N3.frac (1659319543037) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G022082P03AtanValue.hi = N3.frac (1659319543039) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1659319543037 : Int) * 1099511627776 = (1659319543037 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G022082P03AtanPositive.lo) = q11EdgeS001G022082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1659319543039 : Int) * 1099511627776 = (1659319543039 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G022082P03AtanPositive.hi) = q11EdgeS001G022082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G022082P03 : EV := ⟨⟨((-645864569351 : Rat) / 1099511627776), ((-645864569345 : Rat) / 1099511627776)⟩, ⟨((1266638582765 : Rat) / 2199023255552), ((633319291385 : Rat) / 1099511627776)⟩, ⟨((1659319543037 : Rat) / 1099511627776), ((1659319543039 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G022082P03AtU_exact : edge q11EdgeS001G022082P03U q11EdgeS001G022082Y = q11EdgeS001G022082P03 := by
  refine q11Edge082_exact q11EdgeS001G022082P03U q11EdgeS001G022082Y q11EdgeS001G022082P03LogArgument q11EdgeS001G022082P03AtanArgument q11EdgeS001G022082P03LogValue q11EdgeS001G022082P03AtanValue q11EdgeS001G022082P03
    q11EdgeS001G022082P03LogArgument_exact q11EdgeS001G022082P03AtanArgument_exact q11EdgeS001G022082P03LogValue_exact q11EdgeS001G022082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P03U = N3.frac (139032492145228476639) (78304802444235711250) := rfl
  have hBridge5 : q11EdgeS001G022082Y = N3.frac (6866228942500000) (62643841955388569) := rfl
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
  have hInt17 : 0 < (78304802444235711250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78304802444235711249 rfl
  have hInt18 : (0 : Int) * 78304802444235711250 ≤ (139032492145228476639 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139032492145228476639 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G022082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62643841955388569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62643841955388568 rfl
  have hInt22 : (0 : Int) * 62643841955388569 ≤ (6866228942500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6866228942500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G022082P03LogValue.lo = N3.frac (1266638582765) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G022082P03LogValue.hi = N3.frac (633319291385) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1266638582765 : Int) * (2199023255552 : Int) = (1266638582765 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P03LogValue.lo) = N3.frac (1266638582765) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (633319291385 : Int) * (1099511627776 : Int) = (633319291385 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P03LogValue.hi) = N3.frac (633319291385) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G022082P03AtanValue.lo = N3.frac (1659319543037) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G022082P03AtanValue.hi = N3.frac (1659319543039) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1266638582765 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-932384672787 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P03LogValue.lo) - (1 : Rat)) = N3.frac (-932384672787) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78304802444235711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172194081596279420689433231360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (139032492145228476639 : Int) * (-932384672787 : Int) * (172194081596279420689433231360000 : Int) = (-129631764695590000874408488522893 : Int) * 78304802444235711250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G022082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P03LogValue.lo) - (1 : Rat))) = N3.frac (-129631764695590000874408488522893) (172194081596279420689433231360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2152426019953492758617915392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6866228942500000 : Int) * (1659319543037 : Int) * (2152426019953492758617915392 : Int) = (356039620976766367136640625 : Int) * 62643841955388569 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G022082Y * q11EdgeS001G022082P03AtanValue.lo) = N3.frac (356039620976766367136640625) (2152426019953492758617915392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172194081596279420689433231360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2152426019953492758617915392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172194081596279420689433231360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-129631764695590000874408488522893 : Int) * 2152426019953492758617915392 + (356039620976766367136640625 : Int) * 172194081596279420689433231360000) * (172194081596279420689433231360000 : Int) = (-101148595017448691503477238522893 : Int) * 172194081596279420689433231360000 * 2152426019953492758617915392 := rfl
  have hBridge57 : ((q11EdgeS001G022082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082P03AtanValue.lo)) = N3.frac (-101148595017448691503477238522893) (172194081596279420689433231360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((633319291385 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-466192336391 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P03LogValue.hi) - (1 : Rat)) = N3.frac (-466192336391) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78304802444235711250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (86097040798139710344716615680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (139032492145228476639 : Int) * (-466192336391 : Int) * (86097040798139710344716615680000 : Int) = (-64815882347447419206841173069849 : Int) * 78304802444235711250 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G022082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P03LogValue.hi) - (1 : Rat))) = N3.frac (-64815882347447419206841173069849) (86097040798139710344716615680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2152426019953492758617915392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6866228942500000 : Int) * (1659319543039 : Int) * (2152426019953492758617915392 : Int) = (356039620977195506445546875 : Int) * 62643841955388569 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G022082Y * q11EdgeS001G022082P03AtanValue.hi) = N3.frac (356039620977195506445546875) (2152426019953492758617915392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (86097040798139710344716615680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2152426019953492758617915392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (86097040798139710344716615680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-64815882347447419206841173069849 : Int) * 2152426019953492758617915392 + (356039620977195506445546875 : Int) * 86097040798139710344716615680000) * (86097040798139710344716615680000 : Int) = (-50574297508359598949019298069849 : Int) * 86097040798139710344716615680000 * 2152426019953492758617915392 := rfl
  have hBridge77 : ((q11EdgeS001G022082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082P03AtanValue.hi)) = N3.frac (-50574297508359598949019298069849) (86097040798139710344716615680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172194081596279420689433231360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-645864569351 : Int) * 172194081596279420689433231360000 ≤ (-101148595017448691503477238522893 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81548769895034196123251776684032 rfl
  have hInt80 : (-101148595017448691503477238522893 : Int) * 1099511627776 < ((-645864569351 : Int)+1) * 172194081596279420689433231360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90645311701245224566181454675967 rfl
  have hBridge81 : (rdn ((q11EdgeS001G022082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082P03AtanValue.lo))) = N3.frac (-645864569351) 1099511627776 := root129_rdn_cert (-645864569351 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (86097040798139710344716615680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-645864569345 : Int)-1) * 86097040798139710344716615680000 < (-50574297508359598949019298069849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11332531740830932957182008754175 rfl
  have hInt84 : (-50574297508359598949019298069849 : Int) * 1099511627776 ≤ (-645864569345 : Int) * 86097040798139710344716615680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74764509057308777387534606925824 rfl
  have hBridge85 : (rup ((q11EdgeS001G022082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082P03AtanValue.hi))) = N3.frac (-645864569345) 1099511627776 := root129_rup_cert (-645864569345 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G022082P03.g.lo = N3.frac (-645864569351) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-645864569351 : Int) * 1099511627776 = (-645864569351 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G022082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082P03AtanValue.lo))) = q11EdgeS001G022082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G022082P03.g.hi = N3.frac (-645864569345) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-645864569345 : Int) * 1099511627776 = (-645864569345 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G022082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082P03AtanValue.hi))) = q11EdgeS001G022082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G022082P03.l.lo = N3.frac (1266638582765) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1266638582765 : Int) * 2199023255552 = (1266638582765 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P03LogValue.lo) = q11EdgeS001G022082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G022082P03.l.hi = N3.frac (633319291385) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (633319291385 : Int) * 1099511627776 = (633319291385 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P03LogValue.hi) = q11EdgeS001G022082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G022082P03.a.lo = N3.frac (1659319543037) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1659319543037 : Int) * 1099511627776 = (1659319543037 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G022082P03AtanValue.lo = q11EdgeS001G022082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G022082P03.a.hi = N3.frac (1659319543039) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1659319543039 : Int) * 1099511627776 = (1659319543039 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G022082P03AtanValue.hi = q11EdgeS001G022082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G022082P03_exact : edge (q11EdgeS001G022082X - pinnedEdge 3) q11EdgeS001G022082Y = q11EdgeS001G022082P03 := by
  rw [q11EdgeS001G022082P03U_exact]
  exact q11EdgeS001G022082P03AtU_exact

end Li2Lean.P0.Q11Data
end
