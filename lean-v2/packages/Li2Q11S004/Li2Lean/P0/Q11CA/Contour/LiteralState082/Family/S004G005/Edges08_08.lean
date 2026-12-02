/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G005.Coordinates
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
def q11EdgeS004G005082P08U : Rat := ((208266142223918181959 : Rat) / 216436121822655205000)
def q11EdgeS004G005082P08LogArgument : Rat := ((60613319286870547918749216567823833077681 : Rat) / 46844594829631244658081196313592025000000)
def q11EdgeS004G005082P08AtanArgument : Rat := ((208266142223918181959 : Rat) / 131295595090000000000)
theorem q11EdgeS004G005082P08U_exact : q11EdgeS004G005082X - pinnedEdge 8 = q11EdgeS004G005082P08U := by
  have hBridge1 : q11EdgeS004G005082X = N3.frac (478811294502237188209) (216436121822655205000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((478811294502237188209 : Int) * 32 - (40 : Int) * 216436121822655205000) * (216436121822655205000 : Int) = (208266142223918181959 : Int) * 216436121822655205000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G005082X - pinnedEdge 8) = N3.frac (208266142223918181959) (216436121822655205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G005082P08U = N3.frac (208266142223918181959) (216436121822655205000) := rfl
  have hInt9 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (208266142223918181959 : Int) * 216436121822655205000 = (208266142223918181959 : Int) * 216436121822655205000 := rfl
  have hBridge12 : (q11EdgeS004G005082X - pinnedEdge 8) = q11EdgeS004G005082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G005082P08LogArgument_exact : q11EdgeS004G005082P08U ^ 2 + q11EdgeS004G005082Y ^ 2 = q11EdgeS004G005082P08LogArgument := by
  have hBridge1 : q11EdgeS004G005082P08U = N3.frac (208266142223918181959) (216436121822655205000) := rfl
  have hInt2 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (208266142223918181959 : Int) * (208266142223918181959 : Int) * (46844594829631244658081196313592025000000 : Int) = (43374785996833315810649216567823833077681 : Int) * 216436121822655205000 * 216436121822655205000 := rfl
  have hBridge6 : (q11EdgeS004G005082P08U * q11EdgeS004G005082P08U) = N3.frac (43374785996833315810649216567823833077681) (46844594829631244658081196313592025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P08U ^ 2) = (q11EdgeS004G005082P08U * q11EdgeS004G005082P08U) := pow_two q11EdgeS004G005082P08U
  have hBridge8 : (q11EdgeS004G005082P08U ^ 2) = N3.frac (43374785996833315810649216567823833077681) (46844594829631244658081196313592025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082Y = N3.frac (26259119018000000) (43287224364531041) := rfl
  have hInt10 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1873783793185249786323247852543681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26259119018000000 : Int) * (26259119018000000 : Int) * (1873783793185249786323247852543681 : Int) = (689541331601489284324000000000000 : Int) * 43287224364531041 * 43287224364531041 := rfl
  have hBridge14 : (q11EdgeS004G005082Y * q11EdgeS004G005082Y) = N3.frac (689541331601489284324000000000000) (1873783793185249786323247852543681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G005082Y ^ 2) = (q11EdgeS004G005082Y * q11EdgeS004G005082Y) := pow_two q11EdgeS004G005082Y
  have hBridge16 : (q11EdgeS004G005082Y ^ 2) = N3.frac (689541331601489284324000000000000) (1873783793185249786323247852543681) := hBridge15.trans hBridge14
  have hInt17 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1873783793185249786323247852543681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((43374785996833315810649216567823833077681 : Int) * 1873783793185249786323247852543681 + (689541331601489284324000000000000 : Int) * 46844594829631244658081196313592025000000) * (46844594829631244658081196313592025000000 : Int) = (60613319286870547918749216567823833077681 : Int) * 46844594829631244658081196313592025000000 * 1873783793185249786323247852543681 := rfl
  have hBridge21 : ((q11EdgeS004G005082P08U ^ 2) + (q11EdgeS004G005082Y ^ 2)) = N3.frac (60613319286870547918749216567823833077681) (46844594829631244658081196313592025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G005082P08LogArgument = N3.frac (60613319286870547918749216567823833077681) (46844594829631244658081196313592025000000) := rfl
  have hInt23 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60613319286870547918749216567823833077681 : Int) * 46844594829631244658081196313592025000000 = (60613319286870547918749216567823833077681 : Int) * 46844594829631244658081196313592025000000 := rfl
  have hBridge26 : ((q11EdgeS004G005082P08U ^ 2) + (q11EdgeS004G005082Y ^ 2)) = q11EdgeS004G005082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G005082P08AtanArgument_exact : q11EdgeS004G005082P08U / q11EdgeS004G005082Y = q11EdgeS004G005082P08AtanArgument := by
  have hBridge1 : q11EdgeS004G005082P08U = N3.frac (208266142223918181959) (216436121822655205000) := rfl
  have hBridge2 : q11EdgeS004G005082Y = N3.frac (26259119018000000) (43287224364531041) := rfl
  have hInt3 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (26259119018000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (208266142223918181959 : Int) * 43287224364531041 * (131295595090000000000 : Int) = (208266142223918181959 : Int) * 216436121822655205000 * (26259119018000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G005082P08U / q11EdgeS004G005082Y) = N3.frac (208266142223918181959) (131295595090000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G005082P08AtanArgument = N3.frac (208266142223918181959) (131295595090000000000) := rfl
  have hInt10 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (208266142223918181959 : Int) * 131295595090000000000 = (208266142223918181959 : Int) * 131295595090000000000 := rfl
  have hBridge13 : (q11EdgeS004G005082P08U / q11EdgeS004G005082Y) = q11EdgeS004G005082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G005082P08LogK : Int := 0
def q11EdgeS004G005082P08LogDown : Rat := ((177835483465 : Rat) / 137438953472)
def q11EdgeS004G005082P08LogUp : Rat := ((1422683867721 : Rat) / 1099511627776)
def q11EdgeS004G005082P08LogY : Rat := ((40396529993 : Rat) / 315274436937)
theorem q11EdgeS004G005082P08LogK_exact : logRed q11EdgeS004G005082P08LogArgument = q11EdgeS004G005082P08LogK := by
  have hBridge1 : q11EdgeS004G005082P08LogArgument = N3.frac (60613319286870547918749216567823833077681) (46844594829631244658081196313592025000000) := rfl
  have hInt2 : (46844594829631244658081196313592025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9674311241221118694950125796671940767279 : Int) * 60613319286870547918749216567823833077681 + (12517818080769866182359389202262515212766 : Int) * 46844594829631244658081196313592025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G005082P08LogArgument.num = (60613319286870547918749216567823833077681 : Int) ∧ q11EdgeS004G005082P08LogArgument.den = (46844594829631244658081196313592025000000 : Nat) := N3.canonical hInt2 (-9674311241221118694950125796671940767279) (12517818080769866182359389202262515212766) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 60613319286870547918749216567823833077681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (60613319286870547918749216567823833077681 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 60613319286870547918749216567823833077681 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 46844594829631244658081196313592025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (46844594829631244658081196313592025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 46844594829631244658081196313592025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60613319286870547918749216567823833077681 : Int) * 1 * (46844594829631244658081196313592025000000 : Int) = (60613319286870547918749216567823833077681 : Int) * 46844594829631244658081196313592025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G005082P08LogArgument / pow2z (0 : Int)) = N3.frac (60613319286870547918749216567823833077681) (46844594829631244658081196313592025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (46844594829631244658081196313592025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46844594829631244658081196313592024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (60613319286870547918749216567823833077681 : Int) * 3 ≤ (4 : Int) * 46844594829631244658081196313592025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5538421457913334876077135550896600766957 rfl
  have hBridge42 : (q11EdgeS004G005082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (46844594829631244658081196313592025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46844594829631244658081196313592024999999 rfl
  have hInt45 : (2 : Int) * 46844594829631244658081196313592025000000 ≤ (60613319286870547918749216567823833077681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88150768201349154440085257076287449233043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G005082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 135 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G005082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G005082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 60613319286870547918749216567823833077681 : Int) - (Nat.log2 46844594829631244658081196313592025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G005082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS004G005082P08LogDown_exact : rdn (q11EdgeS004G005082P08LogArgument / pow2z q11EdgeS004G005082P08LogK) = q11EdgeS004G005082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G005082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G005082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G005082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P08LogArgument = N3.frac (60613319286870547918749216567823833077681) (46844594829631244658081196313592025000000) := rfl
  have hInt10 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (60613319286870547918749216567823833077681 : Int) * 1 * (46844594829631244658081196313592025000000 : Int) = (60613319286870547918749216567823833077681 : Int) * 46844594829631244658081196313592025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P08LogArgument / pow2z q11EdgeS004G005082P08LogK) = N3.frac (60613319286870547918749216567823833077681) (46844594829631244658081196313592025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (46844594829631244658081196313592025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1422683867720 : Int) * 46844594829631244658081196313592025000000 ≤ (60613319286870547918749216567823833077681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17358035620414773187022480101815165267456 rfl
  have hInt18 : (60613319286870547918749216567823833077681 : Int) * 1099511627776 < ((1422683867720 : Int)+1) * 46844594829631244658081196313592025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29486559209216471471058716211776859732543 rfl
  have hBridge19 : (rdn (q11EdgeS004G005082P08LogArgument / pow2z q11EdgeS004G005082P08LogK)) = N3.frac (1422683867720) 1099511627776 := root129_rdn_cert (1422683867720 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G005082P08LogDown = N3.frac (177835483465) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1422683867720 : Int) * 137438953472 = (177835483465 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G005082P08LogArgument / pow2z q11EdgeS004G005082P08LogK)) = q11EdgeS004G005082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G005082P08LogUp_exact : rup (q11EdgeS004G005082P08LogArgument / pow2z q11EdgeS004G005082P08LogK) = q11EdgeS004G005082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G005082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G005082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G005082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P08LogArgument = N3.frac (60613319286870547918749216567823833077681) (46844594829631244658081196313592025000000) := rfl
  have hInt10 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (60613319286870547918749216567823833077681 : Int) * 1 * (46844594829631244658081196313592025000000 : Int) = (60613319286870547918749216567823833077681 : Int) * 46844594829631244658081196313592025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P08LogArgument / pow2z q11EdgeS004G005082P08LogK) = N3.frac (60613319286870547918749216567823833077681) (46844594829631244658081196313592025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (46844594829631244658081196313592025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1422683867721 : Int)-1) * 46844594829631244658081196313592025000000 < (60613319286870547918749216567823833077681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17358035620414773187022480101815165267455 rfl
  have hInt18 : (60613319286870547918749216567823833077681 : Int) * 1099511627776 ≤ (1422683867721 : Int) * 46844594829631244658081196313592025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29486559209216471471058716211776859732544 rfl
  have hBridge19 : (rup (q11EdgeS004G005082P08LogArgument / pow2z q11EdgeS004G005082P08LogK)) = N3.frac (1422683867721) 1099511627776 := root129_rup_cert (1422683867721 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G005082P08LogUp = N3.frac (1422683867721) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1422683867721 : Int) * 1099511627776 = (1422683867721 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G005082P08LogArgument / pow2z q11EdgeS004G005082P08LogK)) = q11EdgeS004G005082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G005082P08LogY_exact : logCoordinate q11EdgeS004G005082P08LogDown = q11EdgeS004G005082P08LogY := by
  have hBridge1 : q11EdgeS004G005082P08LogDown = N3.frac (177835483465) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((177835483465 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (40396529993 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS004G005082P08LogDown - (1 : Rat)) = N3.frac (40396529993) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((177835483465 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (315274436937 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS004G005082P08LogDown + (1 : Rat)) = N3.frac (315274436937) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (315274436937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (315274436937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40396529993 : Int) * 137438953472 * (315274436937 : Int) = (40396529993 : Int) * 137438953472 * (315274436937 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G005082P08LogDown - (1 : Rat)) / (q11EdgeS004G005082P08LogDown + (1 : Rat))) = N3.frac (40396529993) (315274436937) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G005082P08LogDown = ((q11EdgeS004G005082P08LogDown - (1 : Rat)) / (q11EdgeS004G005082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G005082P08LogDown = N3.frac (40396529993) (315274436937) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G005082P08LogY = N3.frac (40396529993) (315274436937) := rfl
  have hInt23 : (315274436937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (315274436937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40396529993 : Int) * 315274436937 = (40396529993 : Int) * 315274436937 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G005082P08LogDown = q11EdgeS004G005082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G005082P08LogH0 : Rat := ((3756142790691977924981549543170924331257040800526632787782033201170047543216830753038856764825226950663956146981532108 : Rat) / 3735496354131192996070405657589396284946109448532310304775935193070067528270788460444831759235421791232226261208126865)
def q11EdgeS004G005082P08LogH1 : Rat := ((12651935909948927784418799997522198471070846001912510878664005948869393414595272853834707660107 : Rat) / 37581213500746211824283523280045377536288505348061183295931917324639337620631831628563927675585)
def q11EdgeS004G005082P08LogH2 : Rat := ((76515902471662450398730779501559698304656867246335218980153539907579488 : Rat) / 378088338013424493875584859502682591159221073173169337261525060041140465)
def q11EdgeS004G005082P08LogH3 : Rat := ((110085921712713289760024414917192662293423973271 : Rat) / 760756654858497877402034299531016983809444965997)
def q11EdgeS004G005082P08LogH4 : Rat := ((123118288129404936286900 : Rat) / 1093377676445366289361659)
def q11EdgeS004G005082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G005082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G005082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G005082P08LogP1 : Rat := ((1631879635475348580049 : Rat) / 99397970585942389941969)
def q11EdgeS004G005082P08LogP2 : Rat := ((2663031144679156559842217076784600560842401 : Rat) / 9879956556603868537688757136766454335187596961)
def q11EdgeS004G005082P08LogP3 : Rat := ((4345746293638522272232673013261982519781872115629719346621857649 : Rat) / 982047631203699984092428206500474262751223566683556720159805350756209)
def q11EdgeS004G005082P08LogP4 : Rat := ((7091734877531178877484701235748776331555827284083476165893210174153162193398759444801 : Rat) / 97613541560379770972164995532585396198151961943016060508914070973089188625017744489776435521)
def q11EdgeS004G005082P08LogP5 : Rat := ((11572857726833395991827858764815136540770138836967546125589583801816620974313392621909949150959282945375249 : Rat) / 9702587932808293496286767941790639701158725840343663129288143358623552021482567429726835738273822834369418860280849)
def q11EdgeS004G005082P08LogP6 : Rat := ((18885510848672953444513861853865976532522130980807062971325905534205339855634305334281202908884722008014974570453462043619807201 : Rat) / 964417549952798334666907293981994604601754872012481193162871371005153668283554527415508682659513602983066686070853237479274988408152051681)
theorem q11EdgeS004G005082P08LogH6_exact : hsum (q11EdgeS004G005082P08LogY ^ 2) 6 0 = q11EdgeS004G005082P08LogH6 := by
  have hBridge1 : q11EdgeS004G005082P08LogY = N3.frac (40396529993) (315274436937) := rfl
  have hInt2 : (315274436937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (315274436937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99397970585942389941969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (40396529993 : Int) * (40396529993 : Int) * (99397970585942389941969 : Int) = (1631879635475348580049 : Int) * 315274436937 * 315274436937 := rfl
  have hBridge6 : (q11EdgeS004G005082P08LogY * q11EdgeS004G005082P08LogY) = N3.frac (1631879635475348580049) (99397970585942389941969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P08LogY ^ 2) = (q11EdgeS004G005082P08LogY * q11EdgeS004G005082P08LogY) := pow_two q11EdgeS004G005082P08LogY
  have hBridge8 : (q11EdgeS004G005082P08LogY ^ 2) = N3.frac (1631879635475348580049) (99397970585942389941969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G005082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G005082P08LogH5_exact : hsum (q11EdgeS004G005082P08LogY ^ 2) 5 1 = q11EdgeS004G005082P08LogH5 := by
  have hBridge1 : q11EdgeS004G005082P08LogY = N3.frac (40396529993) (315274436937) := rfl
  have hInt2 : (315274436937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (315274436937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99397970585942389941969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (40396529993 : Int) * (40396529993 : Int) * (99397970585942389941969 : Int) = (1631879635475348580049 : Int) * 315274436937 * 315274436937 := rfl
  have hBridge6 : (q11EdgeS004G005082P08LogY * q11EdgeS004G005082P08LogY) = N3.frac (1631879635475348580049) (99397970585942389941969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P08LogY ^ 2) = (q11EdgeS004G005082P08LogY * q11EdgeS004G005082P08LogY) := pow_two q11EdgeS004G005082P08LogY
  have hBridge8 : (q11EdgeS004G005082P08LogY ^ 2) = N3.frac (1631879635475348580049) (99397970585942389941969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (99397970585942389941969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1631879635475348580049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 99397970585942389941969 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G005082P08LogY ^ 2) * q11EdgeS004G005082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G005082P08LogY ^ 2) * q11EdgeS004G005082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G005082P08LogY ^ 2) * q11EdgeS004G005082P08LogH6)) = q11EdgeS004G005082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082P08LogY ^ 2) 5 0 q11EdgeS004G005082P08LogH6 q11EdgeS004G005082P08LogH5 q11EdgeS004G005082P08LogH6_exact hBridge32
theorem q11EdgeS004G005082P08LogH4_exact : hsum (q11EdgeS004G005082P08LogY ^ 2) 4 2 = q11EdgeS004G005082P08LogH4 := by
  have hBridge1 : q11EdgeS004G005082P08LogY = N3.frac (40396529993) (315274436937) := rfl
  have hInt2 : (315274436937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (315274436937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99397970585942389941969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (40396529993 : Int) * (40396529993 : Int) * (99397970585942389941969 : Int) = (1631879635475348580049 : Int) * 315274436937 * 315274436937 := rfl
  have hBridge6 : (q11EdgeS004G005082P08LogY * q11EdgeS004G005082P08LogY) = N3.frac (1631879635475348580049) (99397970585942389941969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P08LogY ^ 2) = (q11EdgeS004G005082P08LogY * q11EdgeS004G005082P08LogY) := pow_two q11EdgeS004G005082P08LogY
  have hBridge8 : (q11EdgeS004G005082P08LogY ^ 2) = N3.frac (1631879635475348580049) (99397970585942389941969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P08LogH4 = N3.frac (123118288129404936286900) (1093377676445366289361659) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (99397970585942389941969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1093377676445366289361659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1631879635475348580049 : Int) * (1 : Int) * (1093377676445366289361659 : Int) = (1631879635475348580049 : Int) * 99397970585942389941969 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G005082P08LogY ^ 2) * q11EdgeS004G005082P08LogH5) = N3.frac (1631879635475348580049) (1093377676445366289361659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1093377676445366289361659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1093377676445366289361659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1093377676445366289361659 + (1631879635475348580049 : Int) * 9) * (1093377676445366289361659 : Int) = (123118288129404936286900 : Int) * 9 * 1093377676445366289361659 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G005082P08LogY ^ 2) * q11EdgeS004G005082P08LogH5)) = N3.frac (123118288129404936286900) (1093377676445366289361659) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1093377676445366289361659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1093377676445366289361659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (123118288129404936286900 : Int) * 1093377676445366289361659 = (123118288129404936286900 : Int) * 1093377676445366289361659 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G005082P08LogY ^ 2) * q11EdgeS004G005082P08LogH5)) = q11EdgeS004G005082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082P08LogY ^ 2) 4 1 q11EdgeS004G005082P08LogH5 q11EdgeS004G005082P08LogH4 q11EdgeS004G005082P08LogH5_exact hBridge32
theorem q11EdgeS004G005082P08LogH3_exact : hsum (q11EdgeS004G005082P08LogY ^ 2) 3 3 = q11EdgeS004G005082P08LogH3 := by
  have hBridge1 : q11EdgeS004G005082P08LogY = N3.frac (40396529993) (315274436937) := rfl
  have hInt2 : (315274436937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (315274436937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99397970585942389941969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (40396529993 : Int) * (40396529993 : Int) * (99397970585942389941969 : Int) = (1631879635475348580049 : Int) * 315274436937 * 315274436937 := rfl
  have hBridge6 : (q11EdgeS004G005082P08LogY * q11EdgeS004G005082P08LogY) = N3.frac (1631879635475348580049) (99397970585942389941969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P08LogY ^ 2) = (q11EdgeS004G005082P08LogY * q11EdgeS004G005082P08LogY) := pow_two q11EdgeS004G005082P08LogY
  have hBridge8 : (q11EdgeS004G005082P08LogY ^ 2) = N3.frac (1631879635475348580049) (99397970585942389941969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P08LogH3 = N3.frac (110085921712713289760024414917192662293423973271) (760756654858497877402034299531016983809444965997) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082P08LogH4 = N3.frac (123118288129404936286900) (1093377676445366289361659) := rfl
  have hInt19 : (99397970585942389941969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1093377676445366289361659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (108679522122642553914576328504430997687063566571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1631879635475348580049 : Int) * (123118288129404936286900 : Int) * (108679522122642553914576328504430997687063566571 : Int) = (200914227152962263635440916108809229480058100 : Int) * 99397970585942389941969 * 1093377676445366289361659 := rfl
  have hBridge23 : ((q11EdgeS004G005082P08LogY ^ 2) * q11EdgeS004G005082P08LogH4) = N3.frac (200914227152962263635440916108809229480058100) (108679522122642553914576328504430997687063566571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (108679522122642553914576328504430997687063566571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (760756654858497877402034299531016983809444965997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 108679522122642553914576328504430997687063566571 + (200914227152962263635440916108809229480058100 : Int) * 7) * (760756654858497877402034299531016983809444965997 : Int) = (110085921712713289760024414917192662293423973271 : Int) * 7 * 108679522122642553914576328504430997687063566571 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G005082P08LogY ^ 2) * q11EdgeS004G005082P08LogH4)) = N3.frac (110085921712713289760024414917192662293423973271) (760756654858497877402034299531016983809444965997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (760756654858497877402034299531016983809444965997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (760756654858497877402034299531016983809444965997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (110085921712713289760024414917192662293423973271 : Int) * 760756654858497877402034299531016983809444965997 = (110085921712713289760024414917192662293423973271 : Int) * 760756654858497877402034299531016983809444965997 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G005082P08LogY ^ 2) * q11EdgeS004G005082P08LogH4)) = q11EdgeS004G005082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082P08LogY ^ 2) 3 2 q11EdgeS004G005082P08LogH4 q11EdgeS004G005082P08LogH3 q11EdgeS004G005082P08LogH4_exact hBridge32
theorem q11EdgeS004G005082P08LogH2_exact : hsum (q11EdgeS004G005082P08LogY ^ 2) 2 4 = q11EdgeS004G005082P08LogH2 := by
  have hBridge1 : q11EdgeS004G005082P08LogY = N3.frac (40396529993) (315274436937) := rfl
  have hInt2 : (315274436937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (315274436937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99397970585942389941969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (40396529993 : Int) * (40396529993 : Int) * (99397970585942389941969 : Int) = (1631879635475348580049 : Int) * 315274436937 * 315274436937 := rfl
  have hBridge6 : (q11EdgeS004G005082P08LogY * q11EdgeS004G005082P08LogY) = N3.frac (1631879635475348580049) (99397970585942389941969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P08LogY ^ 2) = (q11EdgeS004G005082P08LogY * q11EdgeS004G005082P08LogY) := pow_two q11EdgeS004G005082P08LogY
  have hBridge8 : (q11EdgeS004G005082P08LogY ^ 2) = N3.frac (1631879635475348580049) (99397970585942389941969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P08LogH2 = N3.frac (76515902471662450398730779501559698304656867246335218980153539907579488) (378088338013424493875584859502682591159221073173169337261525060041140465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082P08LogH3 = N3.frac (110085921712713289760024414917192662293423973271) (760756654858497877402034299531016983809444965997) := rfl
  have hInt19 : (99397970585942389941969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (760756654858497877402034299531016983809444965997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (75617667602684898775116971900536518231844214634633867452305012008228093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1631879635475348580049 : Int) * (110085921712713289760024414917192662293423973271 : Int) * (75617667602684898775116971900536518231844214634633867452305012008228093 : Int) = (179646973795510324722761520204636014562530522340270305569705579870279 : Int) * 99397970585942389941969 * 760756654858497877402034299531016983809444965997 := rfl
  have hBridge23 : ((q11EdgeS004G005082P08LogY ^ 2) * q11EdgeS004G005082P08LogH3) = N3.frac (179646973795510324722761520204636014562530522340270305569705579870279) (75617667602684898775116971900536518231844214634633867452305012008228093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (75617667602684898775116971900536518231844214634633867452305012008228093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (378088338013424493875584859502682591159221073173169337261525060041140465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 75617667602684898775116971900536518231844214634633867452305012008228093 + (179646973795510324722761520204636014562530522340270305569705579870279 : Int) * 5) * (378088338013424493875584859502682591159221073173169337261525060041140465 : Int) = (76515902471662450398730779501559698304656867246335218980153539907579488 : Int) * 5 * 75617667602684898775116971900536518231844214634633867452305012008228093 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G005082P08LogY ^ 2) * q11EdgeS004G005082P08LogH3)) = N3.frac (76515902471662450398730779501559698304656867246335218980153539907579488) (378088338013424493875584859502682591159221073173169337261525060041140465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (378088338013424493875584859502682591159221073173169337261525060041140465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (378088338013424493875584859502682591159221073173169337261525060041140465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (76515902471662450398730779501559698304656867246335218980153539907579488 : Int) * 378088338013424493875584859502682591159221073173169337261525060041140465 = (76515902471662450398730779501559698304656867246335218980153539907579488 : Int) * 378088338013424493875584859502682591159221073173169337261525060041140465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G005082P08LogY ^ 2) * q11EdgeS004G005082P08LogH3)) = q11EdgeS004G005082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082P08LogY ^ 2) 2 3 q11EdgeS004G005082P08LogH3 q11EdgeS004G005082P08LogH2 q11EdgeS004G005082P08LogH3_exact hBridge32
theorem q11EdgeS004G005082P08LogH1_exact : hsum (q11EdgeS004G005082P08LogY ^ 2) 1 5 = q11EdgeS004G005082P08LogH1 := by
  have hBridge1 : q11EdgeS004G005082P08LogY = N3.frac (40396529993) (315274436937) := rfl
  have hInt2 : (315274436937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (315274436937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99397970585942389941969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (40396529993 : Int) * (40396529993 : Int) * (99397970585942389941969 : Int) = (1631879635475348580049 : Int) * 315274436937 * 315274436937 := rfl
  have hBridge6 : (q11EdgeS004G005082P08LogY * q11EdgeS004G005082P08LogY) = N3.frac (1631879635475348580049) (99397970585942389941969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P08LogY ^ 2) = (q11EdgeS004G005082P08LogY * q11EdgeS004G005082P08LogY) := pow_two q11EdgeS004G005082P08LogY
  have hBridge8 : (q11EdgeS004G005082P08LogY ^ 2) = N3.frac (1631879635475348580049) (99397970585942389941969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P08LogH1 = N3.frac (12651935909948927784418799997522198471070846001912510878664005948869393414595272853834707660107) (37581213500746211824283523280045377536288505348061183295931917324639337620631831628563927675585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082P08LogH2 = N3.frac (76515902471662450398730779501559698304656867246335218980153539907579488) (378088338013424493875584859502682591159221073173169337261525060041140465) := rfl
  have hInt19 : (99397970585942389941969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (378088338013424493875584859502682591159221073173169337261525060041140465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37581213500746211824283523280045377536288505348061183295931917324639337620631831628563927675585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1631879635475348580049 : Int) * (76515902471662450398730779501559698304656867246335218980153539907579488 : Int) * (37581213500746211824283523280045377536288505348061183295931917324639337620631831628563927675585 : Int) = (124864743033523842990958904173739292308010885892116446686700173989614207717995644313398434912 : Int) * 99397970585942389941969 * 378088338013424493875584859502682591159221073173169337261525060041140465 := rfl
  have hBridge23 : ((q11EdgeS004G005082P08LogY ^ 2) * q11EdgeS004G005082P08LogH2) = N3.frac (124864743033523842990958904173739292308010885892116446686700173989614207717995644313398434912) (37581213500746211824283523280045377536288505348061183295931917324639337620631831628563927675585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37581213500746211824283523280045377536288505348061183295931917324639337620631831628563927675585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37581213500746211824283523280045377536288505348061183295931917324639337620631831628563927675585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37581213500746211824283523280045377536288505348061183295931917324639337620631831628563927675585 + (124864743033523842990958904173739292308010885892116446686700173989614207717995644313398434912 : Int) * 3) * (37581213500746211824283523280045377536288505348061183295931917324639337620631831628563927675585 : Int) = (12651935909948927784418799997522198471070846001912510878664005948869393414595272853834707660107 : Int) * 3 * 37581213500746211824283523280045377536288505348061183295931917324639337620631831628563927675585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G005082P08LogY ^ 2) * q11EdgeS004G005082P08LogH2)) = N3.frac (12651935909948927784418799997522198471070846001912510878664005948869393414595272853834707660107) (37581213500746211824283523280045377536288505348061183295931917324639337620631831628563927675585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37581213500746211824283523280045377536288505348061183295931917324639337620631831628563927675585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37581213500746211824283523280045377536288505348061183295931917324639337620631831628563927675585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12651935909948927784418799997522198471070846001912510878664005948869393414595272853834707660107 : Int) * 37581213500746211824283523280045377536288505348061183295931917324639337620631831628563927675585 = (12651935909948927784418799997522198471070846001912510878664005948869393414595272853834707660107 : Int) * 37581213500746211824283523280045377536288505348061183295931917324639337620631831628563927675585 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G005082P08LogY ^ 2) * q11EdgeS004G005082P08LogH2)) = q11EdgeS004G005082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082P08LogY ^ 2) 1 4 q11EdgeS004G005082P08LogH2 q11EdgeS004G005082P08LogH1 q11EdgeS004G005082P08LogH2_exact hBridge32
theorem q11EdgeS004G005082P08LogH0_exact : hsum (q11EdgeS004G005082P08LogY ^ 2) 0 6 = q11EdgeS004G005082P08LogH0 := by
  have hBridge1 : q11EdgeS004G005082P08LogY = N3.frac (40396529993) (315274436937) := rfl
  have hInt2 : (315274436937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (315274436937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99397970585942389941969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (40396529993 : Int) * (40396529993 : Int) * (99397970585942389941969 : Int) = (1631879635475348580049 : Int) * 315274436937 * 315274436937 := rfl
  have hBridge6 : (q11EdgeS004G005082P08LogY * q11EdgeS004G005082P08LogY) = N3.frac (1631879635475348580049) (99397970585942389941969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P08LogY ^ 2) = (q11EdgeS004G005082P08LogY * q11EdgeS004G005082P08LogY) := pow_two q11EdgeS004G005082P08LogY
  have hBridge8 : (q11EdgeS004G005082P08LogY ^ 2) = N3.frac (1631879635475348580049) (99397970585942389941969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082P08LogH0 = N3.frac (3756142790691977924981549543170924331257040800526632787782033201170047543216830753038856764825226950663956146981532108) (3735496354131192996070405657589396284946109448532310304775935193070067528270788460444831759235421791232226261208126865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082P08LogH1 = N3.frac (12651935909948927784418799997522198471070846001912510878664005948869393414595272853834707660107) (37581213500746211824283523280045377536288505348061183295931917324639337620631831628563927675585) := rfl
  have hInt19 : (99397970585942389941969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37581213500746211824283523280045377536288505348061183295931917324639337620631831628563927675585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3735496354131192996070405657589396284946109448532310304775935193070067528270788460444831759235421791232226261208126865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1631879635475348580049 : Int) * (12651935909948927784418799997522198471070846001912510878664005948869393414595272853834707660107 : Int) * (3735496354131192996070405657589396284946109448532310304775935193070067528270788460444831759235421791232226261208126865 : Int) = (20646436560784928911143885581528046310931351994322483006098008099980014946042292594025005589805159431729885773405243 : Int) * 99397970585942389941969 * 37581213500746211824283523280045377536288505348061183295931917324639337620631831628563927675585 := rfl
  have hBridge23 : ((q11EdgeS004G005082P08LogY ^ 2) * q11EdgeS004G005082P08LogH1) = N3.frac (20646436560784928911143885581528046310931351994322483006098008099980014946042292594025005589805159431729885773405243) (3735496354131192996070405657589396284946109448532310304775935193070067528270788460444831759235421791232226261208126865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3735496354131192996070405657589396284946109448532310304775935193070067528270788460444831759235421791232226261208126865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3735496354131192996070405657589396284946109448532310304775935193070067528270788460444831759235421791232226261208126865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3735496354131192996070405657589396284946109448532310304775935193070067528270788460444831759235421791232226261208126865 + (20646436560784928911143885581528046310931351994322483006098008099980014946042292594025005589805159431729885773405243 : Int) * 1) * (3735496354131192996070405657589396284946109448532310304775935193070067528270788460444831759235421791232226261208126865 : Int) = (3756142790691977924981549543170924331257040800526632787782033201170047543216830753038856764825226950663956146981532108 : Int) * 1 * 3735496354131192996070405657589396284946109448532310304775935193070067528270788460444831759235421791232226261208126865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G005082P08LogY ^ 2) * q11EdgeS004G005082P08LogH1)) = N3.frac (3756142790691977924981549543170924331257040800526632787782033201170047543216830753038856764825226950663956146981532108) (3735496354131192996070405657589396284946109448532310304775935193070067528270788460444831759235421791232226261208126865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3735496354131192996070405657589396284946109448532310304775935193070067528270788460444831759235421791232226261208126865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3735496354131192996070405657589396284946109448532310304775935193070067528270788460444831759235421791232226261208126865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3756142790691977924981549543170924331257040800526632787782033201170047543216830753038856764825226950663956146981532108 : Int) * 3735496354131192996070405657589396284946109448532310304775935193070067528270788460444831759235421791232226261208126865 = (3756142790691977924981549543170924331257040800526632787782033201170047543216830753038856764825226950663956146981532108 : Int) * 3735496354131192996070405657589396284946109448532310304775935193070067528270788460444831759235421791232226261208126865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G005082P08LogY ^ 2) * q11EdgeS004G005082P08LogH1)) = q11EdgeS004G005082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082P08LogY ^ 2) 0 5 q11EdgeS004G005082P08LogH1 q11EdgeS004G005082P08LogH0 q11EdgeS004G005082P08LogH1_exact hBridge32
theorem q11EdgeS004G005082P08LogP0_exact : (q11EdgeS004G005082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G005082P08LogP0 := by
  have hBridge1 : q11EdgeS004G005082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G005082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G005082P08LogP1_exact : (q11EdgeS004G005082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G005082P08LogP1 := by
  have hBridge1 : q11EdgeS004G005082P08LogP1 = N3.frac (1631879635475348580049) (99397970585942389941969) := rfl
  have hBridge2 : q11EdgeS004G005082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G005082P08LogY = N3.frac (40396529993) (315274436937) := rfl
  have hInt4 : (315274436937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (315274436937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (99397970585942389941969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (40396529993 : Int) * (40396529993 : Int) * (99397970585942389941969 : Int) = (1631879635475348580049 : Int) * 315274436937 * 315274436937 := rfl
  have hBridge8 : (q11EdgeS004G005082P08LogY * q11EdgeS004G005082P08LogY) = N3.frac (1631879635475348580049) (99397970585942389941969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P08LogY ^ 2) = (q11EdgeS004G005082P08LogY * q11EdgeS004G005082P08LogY) := pow_two q11EdgeS004G005082P08LogY
  have hBridge10 : (q11EdgeS004G005082P08LogY ^ 2) = N3.frac (1631879635475348580049) (99397970585942389941969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (99397970585942389941969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (99397970585942389941969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1631879635475348580049 : Int) * (99397970585942389941969 : Int) = (1631879635475348580049 : Int) * 1 * 99397970585942389941969 := rfl
  have hBridge15 : (q11EdgeS004G005082P08LogP0 * (q11EdgeS004G005082P08LogY ^ 2)) = N3.frac (1631879635475348580049) (99397970585942389941969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (99397970585942389941969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (99397970585942389941969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1631879635475348580049 : Int) * 99397970585942389941969 = (1631879635475348580049 : Int) * 99397970585942389941969 := rfl
  have hBridge19 : (q11EdgeS004G005082P08LogP0 * (q11EdgeS004G005082P08LogY ^ 2)) = q11EdgeS004G005082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P08LogY ^ 2) 0 q11EdgeS004G005082P08LogP0 q11EdgeS004G005082P08LogP1 q11EdgeS004G005082P08LogP0_exact hBridge19
theorem q11EdgeS004G005082P08LogP2_exact : (q11EdgeS004G005082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G005082P08LogP2 := by
  have hBridge1 : q11EdgeS004G005082P08LogP2 = N3.frac (2663031144679156559842217076784600560842401) (9879956556603868537688757136766454335187596961) := rfl
  have hBridge2 : q11EdgeS004G005082P08LogP1 = N3.frac (1631879635475348580049) (99397970585942389941969) := rfl
  have hBridge3 : q11EdgeS004G005082P08LogY = N3.frac (40396529993) (315274436937) := rfl
  have hInt4 : (315274436937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (315274436937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (99397970585942389941969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (40396529993 : Int) * (40396529993 : Int) * (99397970585942389941969 : Int) = (1631879635475348580049 : Int) * 315274436937 * 315274436937 := rfl
  have hBridge8 : (q11EdgeS004G005082P08LogY * q11EdgeS004G005082P08LogY) = N3.frac (1631879635475348580049) (99397970585942389941969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P08LogY ^ 2) = (q11EdgeS004G005082P08LogY * q11EdgeS004G005082P08LogY) := pow_two q11EdgeS004G005082P08LogY
  have hBridge10 : (q11EdgeS004G005082P08LogY ^ 2) = N3.frac (1631879635475348580049) (99397970585942389941969) := hBridge9.trans hBridge8
  have hInt11 : (99397970585942389941969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (99397970585942389941969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9879956556603868537688757136766454335187596961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1631879635475348580049 : Int) * (1631879635475348580049 : Int) * (9879956556603868537688757136766454335187596961 : Int) = (2663031144679156559842217076784600560842401 : Int) * 99397970585942389941969 * 99397970585942389941969 := rfl
  have hBridge15 : (q11EdgeS004G005082P08LogP1 * (q11EdgeS004G005082P08LogY ^ 2)) = N3.frac (2663031144679156559842217076784600560842401) (9879956556603868537688757136766454335187596961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9879956556603868537688757136766454335187596961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9879956556603868537688757136766454335187596961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2663031144679156559842217076784600560842401 : Int) * 9879956556603868537688757136766454335187596961 = (2663031144679156559842217076784600560842401 : Int) * 9879956556603868537688757136766454335187596961 := rfl
  have hBridge19 : (q11EdgeS004G005082P08LogP1 * (q11EdgeS004G005082P08LogY ^ 2)) = q11EdgeS004G005082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P08LogY ^ 2) 1 q11EdgeS004G005082P08LogP1 q11EdgeS004G005082P08LogP2 q11EdgeS004G005082P08LogP1_exact hBridge19
theorem q11EdgeS004G005082P08LogP3_exact : (q11EdgeS004G005082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G005082P08LogP3 := by
  have hBridge1 : q11EdgeS004G005082P08LogP3 = N3.frac (4345746293638522272232673013261982519781872115629719346621857649) (982047631203699984092428206500474262751223566683556720159805350756209) := rfl
  have hBridge2 : q11EdgeS004G005082P08LogP2 = N3.frac (2663031144679156559842217076784600560842401) (9879956556603868537688757136766454335187596961) := rfl
  have hBridge3 : q11EdgeS004G005082P08LogY = N3.frac (40396529993) (315274436937) := rfl
  have hInt4 : (315274436937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (315274436937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (99397970585942389941969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (40396529993 : Int) * (40396529993 : Int) * (99397970585942389941969 : Int) = (1631879635475348580049 : Int) * 315274436937 * 315274436937 := rfl
  have hBridge8 : (q11EdgeS004G005082P08LogY * q11EdgeS004G005082P08LogY) = N3.frac (1631879635475348580049) (99397970585942389941969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P08LogY ^ 2) = (q11EdgeS004G005082P08LogY * q11EdgeS004G005082P08LogY) := pow_two q11EdgeS004G005082P08LogY
  have hBridge10 : (q11EdgeS004G005082P08LogY ^ 2) = N3.frac (1631879635475348580049) (99397970585942389941969) := hBridge9.trans hBridge8
  have hInt11 : (9879956556603868537688757136766454335187596961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (99397970585942389941969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (982047631203699984092428206500474262751223566683556720159805350756209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2663031144679156559842217076784600560842401 : Int) * (1631879635475348580049 : Int) * (982047631203699984092428206500474262751223566683556720159805350756209 : Int) = (4345746293638522272232673013261982519781872115629719346621857649 : Int) * 9879956556603868537688757136766454335187596961 * 99397970585942389941969 := rfl
  have hBridge15 : (q11EdgeS004G005082P08LogP2 * (q11EdgeS004G005082P08LogY ^ 2)) = N3.frac (4345746293638522272232673013261982519781872115629719346621857649) (982047631203699984092428206500474262751223566683556720159805350756209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (982047631203699984092428206500474262751223566683556720159805350756209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (982047631203699984092428206500474262751223566683556720159805350756209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4345746293638522272232673013261982519781872115629719346621857649 : Int) * 982047631203699984092428206500474262751223566683556720159805350756209 = (4345746293638522272232673013261982519781872115629719346621857649 : Int) * 982047631203699984092428206500474262751223566683556720159805350756209 := rfl
  have hBridge19 : (q11EdgeS004G005082P08LogP2 * (q11EdgeS004G005082P08LogY ^ 2)) = q11EdgeS004G005082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P08LogY ^ 2) 2 q11EdgeS004G005082P08LogP2 q11EdgeS004G005082P08LogP3 q11EdgeS004G005082P08LogP2_exact hBridge19
theorem q11EdgeS004G005082P08LogP4_exact : (q11EdgeS004G005082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G005082P08LogP4 := by
  have hBridge1 : q11EdgeS004G005082P08LogP4 = N3.frac (7091734877531178877484701235748776331555827284083476165893210174153162193398759444801) (97613541560379770972164995532585396198151961943016060508914070973089188625017744489776435521) := rfl
  have hBridge2 : q11EdgeS004G005082P08LogP3 = N3.frac (4345746293638522272232673013261982519781872115629719346621857649) (982047631203699984092428206500474262751223566683556720159805350756209) := rfl
  have hBridge3 : q11EdgeS004G005082P08LogY = N3.frac (40396529993) (315274436937) := rfl
  have hInt4 : (315274436937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (315274436937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (99397970585942389941969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (40396529993 : Int) * (40396529993 : Int) * (99397970585942389941969 : Int) = (1631879635475348580049 : Int) * 315274436937 * 315274436937 := rfl
  have hBridge8 : (q11EdgeS004G005082P08LogY * q11EdgeS004G005082P08LogY) = N3.frac (1631879635475348580049) (99397970585942389941969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P08LogY ^ 2) = (q11EdgeS004G005082P08LogY * q11EdgeS004G005082P08LogY) := pow_two q11EdgeS004G005082P08LogY
  have hBridge10 : (q11EdgeS004G005082P08LogY ^ 2) = N3.frac (1631879635475348580049) (99397970585942389941969) := hBridge9.trans hBridge8
  have hInt11 : (982047631203699984092428206500474262751223566683556720159805350756209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (99397970585942389941969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (97613541560379770972164995532585396198151961943016060508914070973089188625017744489776435521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4345746293638522272232673013261982519781872115629719346621857649 : Int) * (1631879635475348580049 : Int) * (97613541560379770972164995532585396198151961943016060508914070973089188625017744489776435521 : Int) = (7091734877531178877484701235748776331555827284083476165893210174153162193398759444801 : Int) * 982047631203699984092428206500474262751223566683556720159805350756209 * 99397970585942389941969 := rfl
  have hBridge15 : (q11EdgeS004G005082P08LogP3 * (q11EdgeS004G005082P08LogY ^ 2)) = N3.frac (7091734877531178877484701235748776331555827284083476165893210174153162193398759444801) (97613541560379770972164995532585396198151961943016060508914070973089188625017744489776435521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (97613541560379770972164995532585396198151961943016060508914070973089188625017744489776435521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (97613541560379770972164995532585396198151961943016060508914070973089188625017744489776435521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7091734877531178877484701235748776331555827284083476165893210174153162193398759444801 : Int) * 97613541560379770972164995532585396198151961943016060508914070973089188625017744489776435521 = (7091734877531178877484701235748776331555827284083476165893210174153162193398759444801 : Int) * 97613541560379770972164995532585396198151961943016060508914070973089188625017744489776435521 := rfl
  have hBridge19 : (q11EdgeS004G005082P08LogP3 * (q11EdgeS004G005082P08LogY ^ 2)) = q11EdgeS004G005082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P08LogY ^ 2) 3 q11EdgeS004G005082P08LogP3 q11EdgeS004G005082P08LogP4 q11EdgeS004G005082P08LogP3_exact hBridge19
theorem q11EdgeS004G005082P08LogP5_exact : (q11EdgeS004G005082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G005082P08LogP5 := by
  have hBridge1 : q11EdgeS004G005082P08LogP5 = N3.frac (11572857726833395991827858764815136540770138836967546125589583801816620974313392621909949150959282945375249) (9702587932808293496286767941790639701158725840343663129288143358623552021482567429726835738273822834369418860280849) := rfl
  have hBridge2 : q11EdgeS004G005082P08LogP4 = N3.frac (7091734877531178877484701235748776331555827284083476165893210174153162193398759444801) (97613541560379770972164995532585396198151961943016060508914070973089188625017744489776435521) := rfl
  have hBridge3 : q11EdgeS004G005082P08LogY = N3.frac (40396529993) (315274436937) := rfl
  have hInt4 : (315274436937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (315274436937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (99397970585942389941969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (40396529993 : Int) * (40396529993 : Int) * (99397970585942389941969 : Int) = (1631879635475348580049 : Int) * 315274436937 * 315274436937 := rfl
  have hBridge8 : (q11EdgeS004G005082P08LogY * q11EdgeS004G005082P08LogY) = N3.frac (1631879635475348580049) (99397970585942389941969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P08LogY ^ 2) = (q11EdgeS004G005082P08LogY * q11EdgeS004G005082P08LogY) := pow_two q11EdgeS004G005082P08LogY
  have hBridge10 : (q11EdgeS004G005082P08LogY ^ 2) = N3.frac (1631879635475348580049) (99397970585942389941969) := hBridge9.trans hBridge8
  have hInt11 : (97613541560379770972164995532585396198151961943016060508914070973089188625017744489776435521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (99397970585942389941969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9702587932808293496286767941790639701158725840343663129288143358623552021482567429726835738273822834369418860280849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7091734877531178877484701235748776331555827284083476165893210174153162193398759444801 : Int) * (1631879635475348580049 : Int) * (9702587932808293496286767941790639701158725840343663129288143358623552021482567429726835738273822834369418860280849 : Int) = (11572857726833395991827858764815136540770138836967546125589583801816620974313392621909949150959282945375249 : Int) * 97613541560379770972164995532585396198151961943016060508914070973089188625017744489776435521 * 99397970585942389941969 := rfl
  have hBridge15 : (q11EdgeS004G005082P08LogP4 * (q11EdgeS004G005082P08LogY ^ 2)) = N3.frac (11572857726833395991827858764815136540770138836967546125589583801816620974313392621909949150959282945375249) (9702587932808293496286767941790639701158725840343663129288143358623552021482567429726835738273822834369418860280849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9702587932808293496286767941790639701158725840343663129288143358623552021482567429726835738273822834369418860280849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9702587932808293496286767941790639701158725840343663129288143358623552021482567429726835738273822834369418860280849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11572857726833395991827858764815136540770138836967546125589583801816620974313392621909949150959282945375249 : Int) * 9702587932808293496286767941790639701158725840343663129288143358623552021482567429726835738273822834369418860280849 = (11572857726833395991827858764815136540770138836967546125589583801816620974313392621909949150959282945375249 : Int) * 9702587932808293496286767941790639701158725840343663129288143358623552021482567429726835738273822834369418860280849 := rfl
  have hBridge19 : (q11EdgeS004G005082P08LogP4 * (q11EdgeS004G005082P08LogY ^ 2)) = q11EdgeS004G005082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P08LogY ^ 2) 4 q11EdgeS004G005082P08LogP4 q11EdgeS004G005082P08LogP5 q11EdgeS004G005082P08LogP4_exact hBridge19
theorem q11EdgeS004G005082P08LogP6_exact : (q11EdgeS004G005082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G005082P08LogP6 := by
  have hBridge1 : q11EdgeS004G005082P08LogP6 = N3.frac (18885510848672953444513861853865976532522130980807062971325905534205339855634305334281202908884722008014974570453462043619807201) (964417549952798334666907293981994604601754872012481193162871371005153668283554527415508682659513602983066686070853237479274988408152051681) := rfl
  have hBridge2 : q11EdgeS004G005082P08LogP5 = N3.frac (11572857726833395991827858764815136540770138836967546125589583801816620974313392621909949150959282945375249) (9702587932808293496286767941790639701158725840343663129288143358623552021482567429726835738273822834369418860280849) := rfl
  have hBridge3 : q11EdgeS004G005082P08LogY = N3.frac (40396529993) (315274436937) := rfl
  have hInt4 : (315274436937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (315274436937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (99397970585942389941969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (40396529993 : Int) * (40396529993 : Int) * (99397970585942389941969 : Int) = (1631879635475348580049 : Int) * 315274436937 * 315274436937 := rfl
  have hBridge8 : (q11EdgeS004G005082P08LogY * q11EdgeS004G005082P08LogY) = N3.frac (1631879635475348580049) (99397970585942389941969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P08LogY ^ 2) = (q11EdgeS004G005082P08LogY * q11EdgeS004G005082P08LogY) := pow_two q11EdgeS004G005082P08LogY
  have hBridge10 : (q11EdgeS004G005082P08LogY ^ 2) = N3.frac (1631879635475348580049) (99397970585942389941969) := hBridge9.trans hBridge8
  have hInt11 : (9702587932808293496286767941790639701158725840343663129288143358623552021482567429726835738273822834369418860280849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (99397970585942389941969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (964417549952798334666907293981994604601754872012481193162871371005153668283554527415508682659513602983066686070853237479274988408152051681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11572857726833395991827858764815136540770138836967546125589583801816620974313392621909949150959282945375249 : Int) * (1631879635475348580049 : Int) * (964417549952798334666907293981994604601754872012481193162871371005153668283554527415508682659513602983066686070853237479274988408152051681 : Int) = (18885510848672953444513861853865976532522130980807062971325905534205339855634305334281202908884722008014974570453462043619807201 : Int) * 9702587932808293496286767941790639701158725840343663129288143358623552021482567429726835738273822834369418860280849 * 99397970585942389941969 := rfl
  have hBridge15 : (q11EdgeS004G005082P08LogP5 * (q11EdgeS004G005082P08LogY ^ 2)) = N3.frac (18885510848672953444513861853865976532522130980807062971325905534205339855634305334281202908884722008014974570453462043619807201) (964417549952798334666907293981994604601754872012481193162871371005153668283554527415508682659513602983066686070853237479274988408152051681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (964417549952798334666907293981994604601754872012481193162871371005153668283554527415508682659513602983066686070853237479274988408152051681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (964417549952798334666907293981994604601754872012481193162871371005153668283554527415508682659513602983066686070853237479274988408152051681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18885510848672953444513861853865976532522130980807062971325905534205339855634305334281202908884722008014974570453462043619807201 : Int) * 964417549952798334666907293981994604601754872012481193162871371005153668283554527415508682659513602983066686070853237479274988408152051681 = (18885510848672953444513861853865976532522130980807062971325905534205339855634305334281202908884722008014974570453462043619807201 : Int) * 964417549952798334666907293981994604601754872012481193162871371005153668283554527415508682659513602983066686070853237479274988408152051681 := rfl
  have hBridge19 : (q11EdgeS004G005082P08LogP5 * (q11EdgeS004G005082P08LogY ^ 2)) = q11EdgeS004G005082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P08LogY ^ 2) 5 q11EdgeS004G005082P08LogP5 q11EdgeS004G005082P08LogP6 q11EdgeS004G005082P08LogP5_exact hBridge19
def q11EdgeS004G005082P08LogPositive : QI := ⟨((70830272137 : Rat) / 274877906944), ((283321088561 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G005082P08LogPositive_exact : logPos q11EdgeS004G005082P08LogArgument q11EdgeS004G005082P08LogK = q11EdgeS004G005082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G005082P08LogArgument q11EdgeS004G005082P08LogK q11EdgeS004G005082P08LogDown q11EdgeS004G005082P08LogUp q11EdgeS004G005082P08LogY q11EdgeS004G005082P08LogH0 q11EdgeS004G005082P08LogP6 q11EdgeS004G005082P08LogPositive
    q11EdgeS004G005082P08LogDown_exact q11EdgeS004G005082P08LogUp_exact q11EdgeS004G005082P08LogY_exact q11EdgeS004G005082P08LogH0_exact q11EdgeS004G005082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082P08LogDown = N3.frac (177835483465) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G005082P08LogUp = N3.frac (1422683867721) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G005082P08LogY = N3.frac (40396529993) (315274436937) := rfl
  have hBridge7 : q11EdgeS004G005082P08LogH0 = N3.frac (3756142790691977924981549543170924331257040800526632787782033201170047543216830753038856764825226950663956146981532108) (3735496354131192996070405657589396284946109448532310304775935193070067528270788460444831759235421791232226261208126865) := rfl
  have hBridge8 : q11EdgeS004G005082P08LogP6 = N3.frac (18885510848672953444513861853865976532522130980807062971325905534205339855634305334281202908884722008014974570453462043619807201) (964417549952798334666907293981994604601754872012481193162871371005153668283554527415508682659513602983066686070853237479274988408152051681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (177835483465 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177835483464 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G005082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (315274436937 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315274436936 rfl
  have hInt15 : (0 : Int) * 315274436937 ≤ (40396529993 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40396529993 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G005082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (315274436937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3735496354131192996070405657589396284946109448532310304775935193070067528270788460444831759235421791232226261208126865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1177706509728928225664175197305676134478144265774799712389995829942767924364140161131781429444642754856440097911376882731338012505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40396529993 : Int) * (3756142790691977924981549543170924331257040800526632787782033201170047543216830753038856764825226950663956146981532108 : Int) * (1177706509728928225664175197305676134478144265774799712389995829942767924364140161131781429444642754856440097911376882731338012505 : Int) = (151735134902179207471011070092319693073158516090898851606934108157587628272794667217538953194693227915528435755576178217914515244 : Int) * 315274436937 * 3735496354131192996070405657589396284946109448532310304775935193070067528270788460444831759235421791232226261208126865 := rfl
  have hBridge21 : (q11EdgeS004G005082P08LogY * q11EdgeS004G005082P08LogH0) = N3.frac (151735134902179207471011070092319693073158516090898851606934108157587628272794667217538953194693227915528435755576178217914515244) (1177706509728928225664175197305676134478144265774799712389995829942767924364140161131781429444642754856440097911376882731338012505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1177706509728928225664175197305676134478144265774799712389995829942767924364140161131781429444642754856440097911376882731338012505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1177706509728928225664175197305676134478144265774799712389995829942767924364140161131781429444642754856440097911376882731338012505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (151735134902179207471011070092319693073158516090898851606934108157587628272794667217538953194693227915528435755576178217914515244 : Int) * (1177706509728928225664175197305676134478144265774799712389995829942767924364140161131781429444642754856440097911376882731338012505 : Int) = (303470269804358414942022140184639386146317032181797703213868216315175256545589334435077906389386455831056871511152356435829030488 : Int) * 1 * 1177706509728928225664175197305676134478144265774799712389995829942767924364140161131781429444642754856440097911376882731338012505 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G005082P08LogY * q11EdgeS004G005082P08LogH0)) = N3.frac (303470269804358414942022140184639386146317032181797703213868216315175256545589334435077906389386455831056871511152356435829030488) (1177706509728928225664175197305676134478144265774799712389995829942767924364140161131781429444642754856440097911376882731338012505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (315274436937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (964417549952798334666907293981994604601754872012481193162871371005153668283554527415508682659513602983066686070853237479274988408152051681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (304056200033529565889620484557351677581990216395831508210726205627807050493257728887861629766912766866778512996510795333441967177367340034408599341097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40396529993 : Int) * (18885510848672953444513861853865976532522130980807062971325905534205339855634305334281202908884722008014974570453462043619807201 : Int) * (304056200033529565889620484557351677581990216395831508210726205627807050493257728887861629766912766866778512996510795333441967177367340034408599341097 : Int) = (762909105431543848069196881683955503998264404102447026667406641890410698898889505476010504404880518776244106628455571055774615884073879593 : Int) * 315274436937 * 964417549952798334666907293981994604601754872012481193162871371005153668283554527415508682659513602983066686070853237479274988408152051681 := rfl
  have hBridge31 : (q11EdgeS004G005082P08LogY * q11EdgeS004G005082P08LogP6) = N3.frac (762909105431543848069196881683955503998264404102447026667406641890410698898889505476010504404880518776244106628455571055774615884073879593) (304056200033529565889620484557351677581990216395831508210726205627807050493257728887861629766912766866778512996510795333441967177367340034408599341097) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (315274436937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (315274436937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (99397970585942389941969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (40396529993 : Int) * (40396529993 : Int) * (99397970585942389941969 : Int) = (1631879635475348580049 : Int) * 315274436937 * 315274436937 := rfl
  have hBridge36 : (q11EdgeS004G005082P08LogY * q11EdgeS004G005082P08LogY) = N3.frac (1631879635475348580049) (99397970585942389941969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G005082P08LogY ^ 2) = (q11EdgeS004G005082P08LogY * q11EdgeS004G005082P08LogY) := pow_two q11EdgeS004G005082P08LogY
  have hBridge38 : (q11EdgeS004G005082P08LogY ^ 2) = N3.frac (1631879635475348580049) (99397970585942389941969) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (99397970585942389941969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (99397970585942389941969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 99397970585942389941969 - (1631879635475348580049 : Int) * 1) * (99397970585942389941969 : Int) = (97766090950467041361920 : Int) * 1 * 99397970585942389941969 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G005082P08LogY ^ 2)) = N3.frac (97766090950467041361920) (99397970585942389941969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (304056200033529565889620484557351677581990216395831508210726205627807050493257728887861629766912766866778512996510795333441967177367340034408599341097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (99397970585942389941969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (299064316215884401061173311337810528299578729276241959651729545667520078282407373918979007110313524698589265317159973595456893902673546920971951144960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (97766090950467041361920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (762909105431543848069196881683955503998264404102447026667406641890410698898889505476010504404880518776244106628455571055774615884073879593 : Int) * 99397970585942389941969 * (299064316215884401061173311337810528299578729276241959651729545667520078282407373918979007110313524698589265317159973595456893902673546920971951144960 : Int) = (762909105431543848069196881683955503998264404102447026667406641890410698898889505476010504404880518776244106628455571055774615884073879593 : Int) * 304056200033529565889620484557351677581990216395831508210726205627807050493257728887861629766912766866778512996510795333441967177367340034408599341097 * (97766090950467041361920 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G005082P08LogY * q11EdgeS004G005082P08LogP6) / ((1 : Rat) - (q11EdgeS004G005082P08LogY ^ 2))) = N3.frac (762909105431543848069196881683955503998264404102447026667406641890410698898889505476010504404880518776244106628455571055774615884073879593) (299064316215884401061173311337810528299578729276241959651729545667520078282407373918979007110313524698589265317159973595456893902673546920971951144960) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (299064316215884401061173311337810528299578729276241959651729545667520078282407373918979007110313524698589265317159973595456893902673546920971951144960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (149532158107942200530586655668905264149789364638120979825864772833760039141203686959489503555156762349294632658579986797728446951336773460485975572480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (762909105431543848069196881683955503998264404102447026667406641890410698898889505476010504404880518776244106628455571055774615884073879593 : Int) * (149532158107942200530586655668905264149789364638120979825864772833760039141203686959489503555156762349294632658579986797728446951336773460485975572480 : Int) = (762909105431543848069196881683955503998264404102447026667406641890410698898889505476010504404880518776244106628455571055774615884073879593 : Int) * 1 * 299064316215884401061173311337810528299578729276241959651729545667520078282407373918979007110313524698589265317159973595456893902673546920971951144960 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G005082P08LogY * q11EdgeS004G005082P08LogP6) / ((1 : Rat) - (q11EdgeS004G005082P08LogY ^ 2)))) = N3.frac (762909105431543848069196881683955503998264404102447026667406641890410698898889505476010504404880518776244106628455571055774615884073879593) (149532158107942200530586655668905264149789364638120979825864772833760039141203686959489503555156762349294632658579986797728446951336773460485975572480) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS004G005082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS004G005082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS004G005082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G005082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1422683867721 : Int) * 137438953472 - (177835483465 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS004G005082P08LogUp - q11EdgeS004G005082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1422683867720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (177835483465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1422683867720 : Int) = (1 : Int) * 1099511627776 * (177835483465 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G005082P08LogUp - q11EdgeS004G005082P08LogDown) / q11EdgeS004G005082P08LogDown) = N3.frac (1) (1422683867720) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1177706509728928225664175197305676134478144265774799712389995829942767924364140161131781429444642754856440097911376882731338012505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (149532158107942200530586655668905264149789364638120979825864772833760039141203686959489503555156762349294632658579986797728446951336773460485975572480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (767598411620769962723678165767047022635585405142354363106105833879968200924845593058712784916471380059712447647377265561672694350195437097161341272064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((303470269804358414942022140184639386146317032181797703213868216315175256545589334435077906389386455831056871511152356435829030488 : Int) * 149532158107942200530586655668905264149789364638120979825864772833760039141203686959489503555156762349294632658579986797728446951336773460485975572480 - (762909105431543848069196881683955503998264404102447026667406641890410698898889505476010504404880518776244106628455571055774615884073879593 : Int) * 1177706509728928225664175197305676134478144265774799712389995829942767924364140161131781429444642754856440097911376882731338012505) * (767598411620769962723678165767047022635585405142354363106105833879968200924845593058712784916471380059712447647377265561672694350195437097161341272064 : Int) = (197794013319121577723659627848387712788179882512739308552343615969284852367661960462387906563382662708712715036590773221411407257637275312351012232869 : Int) * 1177706509728928225664175197305676134478144265774799712389995829942767924364140161131781429444642754856440097911376882731338012505 * 149532158107942200530586655668905264149789364638120979825864772833760039141203686959489503555156762349294632658579986797728446951336773460485975572480 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G005082P08LogY * q11EdgeS004G005082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G005082P08LogY * q11EdgeS004G005082P08LogP6) / ((1 : Rat) - (q11EdgeS004G005082P08LogY ^ 2))))) = N3.frac (197794013319121577723659627848387712788179882512739308552343615969284852367661960462387906563382662708712715036590773221411407257637275312351012232869) (767598411620769962723678165767047022635585405142354363106105833879968200924845593058712784916471380059712447647377265561672694350195437097161341272064) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G005082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (767598411620769962723678165767047022635585405142354363106105833879968200924845593058712784916471380059712447647377265561672694350195437097161341272064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (767598411620769962723678165767047022635585405142354363106105833879968200924845593058712784916471380059712447647377265561672694350195437097161341272064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((197794013319121577723659627848387712788179882512739308552343615969284852367661960462387906563382662708712715036590773221411407257637275312351012232869 : Int) * 1 + (0 : Int) * 767598411620769962723678165767047022635585405142354363106105833879968200924845593058712784916471380059712447647377265561672694350195437097161341272064) * (767598411620769962723678165767047022635585405142354363106105833879968200924845593058712784916471380059712447647377265561672694350195437097161341272064 : Int) = (197794013319121577723659627848387712788179882512739308552343615969284852367661960462387906563382662708712715036590773221411407257637275312351012232869 : Int) * 767598411620769962723678165767047022635585405142354363106105833879968200924845593058712784916471380059712447647377265561672694350195437097161341272064 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G005082P08LogY * q11EdgeS004G005082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G005082P08LogY * q11EdgeS004G005082P08LogP6) / ((1 : Rat) - (q11EdgeS004G005082P08LogY ^ 2))))) + ((q11EdgeS004G005082P08LogK : Rat) * L2.lo)) = N3.frac (197794013319121577723659627848387712788179882512739308552343615969284852367661960462387906563382662708712715036590773221411407257637275312351012232869) (767598411620769962723678165767047022635585405142354363106105833879968200924845593058712784916471380059712447647377265561672694350195437097161341272064) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1177706509728928225664175197305676134478144265774799712389995829942767924364140161131781429444642754856440097911376882731338012505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (149532158107942200530586655668905264149789364638120979825864772833760039141203686959489503555156762349294632658579986797728446951336773460485975572480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (11513976174311549440855172486505705339533781077135315446591587508199523013872683895880691773747070700895686714710658983425090415252931556457420119080960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((303470269804358414942022140184639386146317032181797703213868216315175256545589334435077906389386455831056871511152356435829030488 : Int) * 149532158107942200530586655668905264149789364638120979825864772833760039141203686959489503555156762349294632658579986797728446951336773460485975572480 + (762909105431543848069196881683955503998264404102447026667406641890410698898889505476010504404880518776244106628455571055774615884073879593 : Int) * 1177706509728928225664175197305676134478144265774799712389995829942767924364140161131781429444642754856440097911376882731338012505) * (11513976174311549440855172486505705339533781077135315446591587508199523013872683895880691773747070700895686714710658983425090415252931556457420119080960 : Int) = (2966910199904311668091352170328472011602027385306822346516931081646053408366052654566247582294045558309042325440403190741953266807148420531412560950357 : Int) * 1177706509728928225664175197305676134478144265774799712389995829942767924364140161131781429444642754856440097911376882731338012505 * 149532158107942200530586655668905264149789364638120979825864772833760039141203686959489503555156762349294632658579986797728446951336773460485975572480 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G005082P08LogY * q11EdgeS004G005082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G005082P08LogY * q11EdgeS004G005082P08LogP6) / ((1 : Rat) - (q11EdgeS004G005082P08LogY ^ 2))))) = N3.frac (2966910199904311668091352170328472011602027385306822346516931081646053408366052654566247582294045558309042325440403190741953266807148420531412560950357) (11513976174311549440855172486505705339533781077135315446591587508199523013872683895880691773747070700895686714710658983425090415252931556457420119080960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (11513976174311549440855172486505705339533781077135315446591587508199523013872683895880691773747070700895686714710658983425090415252931556457420119080960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1422683867720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2302795234862309888171034497301141067906756215427063089318317501639904602774536779176138354749414140179137342942131796685018083050586311291484023816192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2966910199904311668091352170328472011602027385306822346516931081646053408366052654566247582294045558309042325440403190741953266807148420531412560950357 : Int) * 1422683867720 + (1 : Int) * 11513976174311549440855172486505705339533781077135315446591587508199523013872683895880691773747070700895686714710658983425090415252931556457420119080960) * (2302795234862309888171034497301141067906756215427063089318317501639904602774536779176138354749414140179137342942131796685018083050586311291484023816192 : Int) = (593382039982480961120213490883089263232802989481444894150833479326223557861108311965045287206719886569227624151924399874954621879081371760052308681745 : Int) * 11513976174311549440855172486505705339533781077135315446591587508199523013872683895880691773747070700895686714710658983425090415252931556457420119080960 * 1422683867720 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G005082P08LogY * q11EdgeS004G005082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G005082P08LogY * q11EdgeS004G005082P08LogP6) / ((1 : Rat) - (q11EdgeS004G005082P08LogY ^ 2))))) + ((q11EdgeS004G005082P08LogUp - q11EdgeS004G005082P08LogDown) / q11EdgeS004G005082P08LogDown)) = N3.frac (593382039982480961120213490883089263232802989481444894150833479326223557861108311965045287206719886569227624151924399874954621879081371760052308681745) (2302795234862309888171034497301141067906756215427063089318317501639904602774536779176138354749414140179137342942131796685018083050586311291484023816192) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G005082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2302795234862309888171034497301141067906756215427063089318317501639904602774536779176138354749414140179137342942131796685018083050586311291484023816192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (2302795234862309888171034497301141067906756215427063089318317501639904602774536779176138354749414140179137342942131796685018083050586311291484023816192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((593382039982480961120213490883089263232802989481444894150833479326223557861108311965045287206719886569227624151924399874954621879081371760052308681745 : Int) * 1 + (0 : Int) * 2302795234862309888171034497301141067906756215427063089318317501639904602774536779176138354749414140179137342942131796685018083050586311291484023816192) * (2302795234862309888171034497301141067906756215427063089318317501639904602774536779176138354749414140179137342942131796685018083050586311291484023816192 : Int) = (593382039982480961120213490883089263232802989481444894150833479326223557861108311965045287206719886569227624151924399874954621879081371760052308681745 : Int) * 2302795234862309888171034497301141067906756215427063089318317501639904602774536779176138354749414140179137342942131796685018083050586311291484023816192 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G005082P08LogY * q11EdgeS004G005082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G005082P08LogY * q11EdgeS004G005082P08LogP6) / ((1 : Rat) - (q11EdgeS004G005082P08LogY ^ 2))))) + ((q11EdgeS004G005082P08LogUp - q11EdgeS004G005082P08LogDown) / q11EdgeS004G005082P08LogDown)) + ((q11EdgeS004G005082P08LogK : Rat) * L2.hi)) = N3.frac (593382039982480961120213490883089263232802989481444894150833479326223557861108311965045287206719886569227624151924399874954621879081371760052308681745) (2302795234862309888171034497301141067906756215427063089318317501639904602774536779176138354749414140179137342942131796685018083050586311291484023816192) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (767598411620769962723678165767047022635585405142354363106105833879968200924845593058712784916471380059712447647377265561672694350195437097161341272064 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (283321088548 : Int) * 767598411620769962723678165767047022635585405142354363106105833879968200924845593058712784916471380059712447647377265561672694350195437097161341272064 ≤ (197794013319121577723659627848387712788179882512739308552343615969284852367661960462387906563382662708712715036590773221411407257637275312351012232869 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 742871664612417263815402784272781207724999148348892013904366987735416007100341671222598938028338740109963930095747259034160031546107847658191057846272 rfl
  have hInt114 : (197794013319121577723659627848387712788179882512739308552343615969284852367661960462387906563382662708712715036590773221411407257637275312351012232869 : Int) * 1099511627776 < ((283321088548 : Int)+1) * 767598411620769962723678165767047022635585405142354363106105833879968200924845593058712784916471380059712447647377265561672694350195437097161341272064 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24726747008352698908275381494265814910586256793462349201738846144552193824503921836113846888132639949748517551630006527512662804087589438970283425791 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G005082P08LogY * q11EdgeS004G005082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G005082P08LogY * q11EdgeS004G005082P08LogP6) / ((1 : Rat) - (q11EdgeS004G005082P08LogY ^ 2))))) + ((q11EdgeS004G005082P08LogK : Rat) * L2.lo))) = N3.frac (283321088548) 1099511627776 := root129_rdn_cert (283321088548 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2302795234862309888171034497301141067906756215427063089318317501639904602774536779176138354749414140179137342942131796685018083050586311291484023816192 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((283321088561 : Int)-1) * 2302795234862309888171034497301141067906756215427063089318317501639904602774536779176138354749414140179137342942131796685018083050586311291484023816192 < (593382039982480961120213490883089263232802989481444894150833479326223557861108311965045287206719886569227624151924399874954621879081371760052308681745 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2210656851545542540829142039144711470521101966764717208776350634109164486190702305446550469591919738236714705615364423226743646115838924119778892185599 rfl
  have hInt118 : (593382039982480961120213490883089263232802989481444894150833479326223557861108311965045287206719886569227624151924399874954621879081371760052308681745 : Int) * 1099511627776 ≤ (283321088561 : Int) * 2302795234862309888171034497301141067906756215427063089318317501639904602774536779176138354749414140179137342942131796685018083050586311291484023816192 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92138383316767347341892458156429597385654248662345880541966867530740116583834473729587885157494401942422637326767373458274436934747387171705131630592 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G005082P08LogY * q11EdgeS004G005082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G005082P08LogY * q11EdgeS004G005082P08LogP6) / ((1 : Rat) - (q11EdgeS004G005082P08LogY ^ 2))))) + ((q11EdgeS004G005082P08LogUp - q11EdgeS004G005082P08LogDown) / q11EdgeS004G005082P08LogDown)) + ((q11EdgeS004G005082P08LogK : Rat) * L2.hi))) = N3.frac (283321088561) 1099511627776 := root129_rup_cert (283321088561 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G005082P08LogPositive.lo = N3.frac (70830272137) (274877906944) := rfl
  have hBridge121 : q11EdgeS004G005082P08LogPositive.hi = N3.frac (283321088561) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (283321088548 : Int) * 274877906944 = (70830272137 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G005082P08LogY * q11EdgeS004G005082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G005082P08LogY * q11EdgeS004G005082P08LogP6) / ((1 : Rat) - (q11EdgeS004G005082P08LogY ^ 2))))) + ((q11EdgeS004G005082P08LogK : Rat) * L2.lo))) = q11EdgeS004G005082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (283321088561 : Int) * 1099511627776 = (283321088561 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G005082P08LogY * q11EdgeS004G005082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G005082P08LogY * q11EdgeS004G005082P08LogP6) / ((1 : Rat) - (q11EdgeS004G005082P08LogY ^ 2))))) + ((q11EdgeS004G005082P08LogUp - q11EdgeS004G005082P08LogDown) / q11EdgeS004G005082P08LogDown)) + ((q11EdgeS004G005082P08LogK : Rat) * L2.hi))) = q11EdgeS004G005082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G005082P08LogValue : QI := ⟨((70830272137 : Rat) / 274877906944), ((283321088561 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G005082P08LogValue_exact : logI q11EdgeS004G005082P08LogArgument = q11EdgeS004G005082P08LogValue := by
  refine q11LogI082_exact q11EdgeS004G005082P08LogArgument q11EdgeS004G005082P08LogK q11EdgeS004G005082P08LogPositive q11EdgeS004G005082P08LogValue q11EdgeS004G005082P08LogK_exact q11EdgeS004G005082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082P08LogArgument = N3.frac (60613319286870547918749216567823833077681) (46844594829631244658081196313592025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (46844594829631244658081196313592025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46844594829631244658081196313592024999999 rfl
  have hInt7 : (0 : Int) * 46844594829631244658081196313592025000000 < (60613319286870547918749216567823833077681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60613319286870547918749216567823833077680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G005082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G005082P08LogPositive.lo = N3.frac (70830272137) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G005082P08LogPositive.hi = N3.frac (283321088561) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G005082P08LogValue.lo = N3.frac (70830272137) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G005082P08LogValue.hi = N3.frac (283321088561) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (70830272137 : Int) * 274877906944 = (70830272137 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G005082P08LogPositive.lo = q11EdgeS004G005082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (283321088561 : Int) * 1099511627776 = (283321088561 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G005082P08LogPositive.hi = q11EdgeS004G005082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G005082P08AtanMagnitude : Rat := ((208266142223918181959 : Rat) / 131295595090000000000)
def q11EdgeS004G005082P08AtanReduced : Rat := ((131295595090000000000 : Rat) / 208266142223918181959)
def q11EdgeS004G005082P08AtanRatio : Rat := ((-99616046311754545877 : Rat) / 1226951354165672727836)
def q11EdgeS004G005082P08AtanDown : Rat := ((-89269228859 : Rat) / 1099511627776)
def q11EdgeS004G005082P08AtanUp : Rat := ((-44634614429 : Rat) / 549755813888)
def q11EdgeS004G005082P08AtanIndex : Nat := 3
theorem q11EdgeS004G005082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G005082P08AtanArgument = q11EdgeS004G005082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS004G005082P08AtanArgument = N3.frac (208266142223918181959) (131295595090000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (131295595090000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131295595089999999999 rfl
  have hInt5 : (0 : Int) * 131295595090000000000 ≤ (208266142223918181959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 208266142223918181959 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G005082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G005082P08AtanMagnitude = N3.frac (208266142223918181959) (131295595090000000000) := rfl
  have hInt8 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (208266142223918181959 : Int) * 131295595090000000000 = (208266142223918181959 : Int) * 131295595090000000000 := rfl
  have hBridge11 : q11EdgeS004G005082P08AtanArgument = q11EdgeS004G005082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G005082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS004G005082P08AtanMagnitude = q11EdgeS004G005082P08AtanReduced := by
  have hBridge1 : q11EdgeS004G005082P08AtanMagnitude = N3.frac (208266142223918181959) (131295595090000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (131295595090000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131295595089999999999 rfl
  have hInt5 : (1 : Int) * 131295595090000000000 < (208266142223918181959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76970547133918181958 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G005082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (208266142223918181959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (208266142223918181959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 131295595090000000000 * (208266142223918181959 : Int) = (131295595090000000000 : Int) * 1 * (208266142223918181959 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G005082P08AtanMagnitude) = N3.frac (131295595090000000000) (208266142223918181959) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G005082P08AtanReduced = N3.frac (131295595090000000000) (208266142223918181959) := rfl
  have hInt14 : (208266142223918181959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (208266142223918181959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (131295595090000000000 : Int) * 208266142223918181959 = (131295595090000000000 : Int) * 208266142223918181959 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G005082P08AtanMagnitude) = q11EdgeS004G005082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G005082P08AtanIndex_exact : atIdx q11EdgeS004G005082P08AtanReduced = q11EdgeS004G005082P08AtanIndex := by
  have hBridge1 : q11EdgeS004G005082P08AtanReduced = N3.frac (131295595090000000000) (208266142223918181959) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (208266142223918181959 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 208266142223918181958 rfl
  have hInt12 : (1 : Int) * 208266142223918181959 ≤ (131295595090000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 842098618496081818041 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G005082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (208266142223918181959 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 208266142223918181958 rfl
  have hInt24 : (3 : Int) * 208266142223918181959 ≤ (131295595090000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 425566334048245454123 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G005082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (208266142223918181959 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 208266142223918181958 rfl
  have hInt36 : (5 : Int) * 208266142223918181959 ≤ (131295595090000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9034049600409090205 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G005082P08AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G005082P08AtanIndex]
theorem q11EdgeS004G005082P08AtanRatio_exact : (q11EdgeS004G005082P08AtanReduced - (q11EdgeS004G005082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS004G005082P08AtanReduced * ((q11EdgeS004G005082P08AtanIndex : Rat) / 4)) = q11EdgeS004G005082P08AtanRatio := by
  have hBridge1 : q11EdgeS004G005082P08AtanReduced = N3.frac (131295595090000000000) (208266142223918181959) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G005082P08AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G005082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G005082P08AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G005082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (208266142223918181959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (833064568895672727836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((131295595090000000000 : Int) * 4 - (3 : Int) * 208266142223918181959) * (833064568895672727836 : Int) = (-99616046311754545877 : Int) * 208266142223918181959 * 4 := rfl
  have hBridge16 : (q11EdgeS004G005082P08AtanReduced - ((q11EdgeS004G005082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-99616046311754545877) (833064568895672727836) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (208266142223918181959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (208266142223918181959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (131295595090000000000 : Int) * (3 : Int) * (208266142223918181959 : Int) = (98471696317500000000 : Int) * 208266142223918181959 * 4 := rfl
  have hBridge22 : (q11EdgeS004G005082P08AtanReduced * ((q11EdgeS004G005082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (98471696317500000000) (208266142223918181959) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (208266142223918181959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (208266142223918181959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 208266142223918181959 + (98471696317500000000 : Int) * 1) * (208266142223918181959 : Int) = (306737838541418181959 : Int) * 1 * 208266142223918181959 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G005082P08AtanReduced * ((q11EdgeS004G005082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (306737838541418181959) (208266142223918181959) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (833064568895672727836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (208266142223918181959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1226951354165672727836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (306737838541418181959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-99616046311754545877 : Int) * 208266142223918181959 * (1226951354165672727836 : Int) = (-99616046311754545877 : Int) * 833064568895672727836 * (306737838541418181959 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G005082P08AtanReduced - ((q11EdgeS004G005082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G005082P08AtanReduced * ((q11EdgeS004G005082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-99616046311754545877) (1226951354165672727836) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G005082P08AtanRatio = N3.frac (-99616046311754545877) (1226951354165672727836) := rfl
  have hInt35 : (1226951354165672727836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1226951354165672727836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-99616046311754545877 : Int) * 1226951354165672727836 = (-99616046311754545877 : Int) * 1226951354165672727836 := rfl
  have hBridge38 : ((q11EdgeS004G005082P08AtanReduced - ((q11EdgeS004G005082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G005082P08AtanReduced * ((q11EdgeS004G005082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G005082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G005082P08AtanDown_exact : rdn q11EdgeS004G005082P08AtanRatio = q11EdgeS004G005082P08AtanDown := by
  have hBridge1 : q11EdgeS004G005082P08AtanRatio = N3.frac (-99616046311754545877) (1226951354165672727836) := rfl
  have hInt2 : 0 < (1226951354165672727836 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-89269228859 : Int) * 1226951354165672727836 ≤ (-99616046311754545877 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1028759843098764339572 rfl
  have hInt4 : (-99616046311754545877 : Int) * 1099511627776 < ((-89269228859 : Int)+1) * 1226951354165672727836 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198191511066908388263 rfl
  have hBridge5 : (rdn q11EdgeS004G005082P08AtanRatio) = N3.frac (-89269228859) 1099511627776 := root129_rdn_cert (-89269228859 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G005082P08AtanDown = N3.frac (-89269228859) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-89269228859 : Int) * 1099511627776 = (-89269228859 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G005082P08AtanRatio) = q11EdgeS004G005082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G005082P08AtanUp_exact : rup q11EdgeS004G005082P08AtanRatio = q11EdgeS004G005082P08AtanUp := by
  have hBridge1 : q11EdgeS004G005082P08AtanRatio = N3.frac (-99616046311754545877) (1226951354165672727836) := rfl
  have hInt2 : 0 < (1226951354165672727836 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-89269228858 : Int)-1) * 1226951354165672727836 < (-99616046311754545877 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1028759843098764339571 rfl
  have hInt4 : (-99616046311754545877 : Int) * 1099511627776 ≤ (-89269228858 : Int) * 1226951354165672727836 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 198191511066908388264 rfl
  have hBridge5 : (rup q11EdgeS004G005082P08AtanRatio) = N3.frac (-89269228858) 1099511627776 := root129_rup_cert (-89269228858 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G005082P08AtanUp = N3.frac (-44634614429) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-89269228858 : Int) * 549755813888 = (-44634614429 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G005082P08AtanRatio) = q11EdgeS004G005082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G005082P08AtanH0 : Rat := ((8927913190888452621685023779310010067830243177736333578571274517181995092118066905514687189527341919883110151292272599029533 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G005082P08AtanH1 : Rat := ((2457353297299433681525916366876676579927612439991267259604700392674372638161965403644452597710697947 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G005082P08AtanH2 : Rat := ((1218689297682957749253646064855464689544061434491904116192822910709893200493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G005082P08AtanH3 : Rat := ((143950850749409369147121215006036584845889638005455 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G005082P08AtanH4 : Rat := ((13226463058771196255791007 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G005082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G005082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G005082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G005082P08AtanP1 : Rat := ((7968995221080518441881 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G005082P08AtanP2 : Rat := ((63504884833604140998110593720884943974818161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G005082P08AtanP3 : Rat := ((506070123754260094198387644773922023597504147250332918224021800841 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G005082P08AtanP4 : Rat := ((4032870397729325246905178836029700692334797290807044864203245935335664805970093015421921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G005082P08AtanP5 : Rat := ((32137924926742082584875189213733308048503159626430672593822024128861296464849437719728767823925954982731873401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G005082P08AtanP6 : Rat := ((256106970156652126858847533284998654579387378717563446375409008190163757869726861627170978415536014674365961504470535328044668307281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G005082P08AtanH6_exact : hsum (-q11EdgeS004G005082P08AtanDown ^ 2) 6 0 = q11EdgeS004G005082P08AtanH6 := by
  have hBridge1 : q11EdgeS004G005082P08AtanDown = N3.frac (-89269228859) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-89269228859 : Int) * (-89269228859 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7968995221080518441881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082P08AtanDown * q11EdgeS004G005082P08AtanDown) = N3.frac (7968995221080518441881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P08AtanDown ^ 2) = (q11EdgeS004G005082P08AtanDown * q11EdgeS004G005082P08AtanDown) := pow_two q11EdgeS004G005082P08AtanDown
  have hBridge8 : (q11EdgeS004G005082P08AtanDown ^ 2) = N3.frac (7968995221080518441881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P08AtanDown ^ 2)) = N3.frac (-7968995221080518441881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7968995221080518441881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G005082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G005082P08AtanH5_exact : hsum (-q11EdgeS004G005082P08AtanDown ^ 2) 5 1 = q11EdgeS004G005082P08AtanH5 := by
  have hBridge1 : q11EdgeS004G005082P08AtanDown = N3.frac (-89269228859) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-89269228859 : Int) * (-89269228859 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7968995221080518441881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082P08AtanDown * q11EdgeS004G005082P08AtanDown) = N3.frac (7968995221080518441881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P08AtanDown ^ 2) = (q11EdgeS004G005082P08AtanDown * q11EdgeS004G005082P08AtanDown) := pow_two q11EdgeS004G005082P08AtanDown
  have hBridge8 : (q11EdgeS004G005082P08AtanDown ^ 2) = N3.frac (7968995221080518441881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P08AtanDown ^ 2)) = N3.frac (-7968995221080518441881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7968995221080518441881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7968995221080518441881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G005082P08AtanDown ^ 2)) * q11EdgeS004G005082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G005082P08AtanDown ^ 2)) * q11EdgeS004G005082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G005082P08AtanDown ^ 2)) * q11EdgeS004G005082P08AtanH6)) = q11EdgeS004G005082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082P08AtanDown ^ 2) 5 0 q11EdgeS004G005082P08AtanH6 q11EdgeS004G005082P08AtanH5 q11EdgeS004G005082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2c1a40c401d21b77 : q11EdgeS004G005082P08AtanH4 = N3.frac (13226463058771196255791007) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G005082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P08AtanH4_exact : hsum (-q11EdgeS004G005082P08AtanDown ^ 2) 4 2 = q11EdgeS004G005082P08AtanH4 := by
  have hBridge1 : q11EdgeS004G005082P08AtanDown = N3.frac (-89269228859) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-89269228859 : Int) * (-89269228859 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7968995221080518441881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082P08AtanDown * q11EdgeS004G005082P08AtanDown) = N3.frac (7968995221080518441881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P08AtanDown ^ 2) = (q11EdgeS004G005082P08AtanDown * q11EdgeS004G005082P08AtanDown) := pow_two q11EdgeS004G005082P08AtanDown
  have hBridge8 : (q11EdgeS004G005082P08AtanDown ^ 2) = N3.frac (7968995221080518441881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P08AtanDown ^ 2)) = N3.frac (-7968995221080518441881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7968995221080518441881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P08AtanH4 = N3.frac (13226463058771196255791007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2c1a40c401d21b77
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7968995221080518441881 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7968995221080518441881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G005082P08AtanDown ^ 2)) * q11EdgeS004G005082P08AtanH5) = N3.frac (-7968995221080518441881) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7968995221080518441881 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13226463058771196255791007 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G005082P08AtanDown ^ 2)) * q11EdgeS004G005082P08AtanH5)) = N3.frac (13226463058771196255791007) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13226463058771196255791007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13226463058771196255791007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G005082P08AtanDown ^ 2)) * q11EdgeS004G005082P08AtanH5)) = q11EdgeS004G005082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082P08AtanDown ^ 2) 4 1 q11EdgeS004G005082P08AtanH5 q11EdgeS004G005082P08AtanH4 q11EdgeS004G005082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_853d67c0d7e1837c : q11EdgeS004G005082P08AtanH3 = N3.frac (143950850749409369147121215006036584845889638005455) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G005082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P08AtanH3_exact : hsum (-q11EdgeS004G005082P08AtanDown ^ 2) 3 3 = q11EdgeS004G005082P08AtanH3 := by
  have hBridge1 : q11EdgeS004G005082P08AtanDown = N3.frac (-89269228859) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-89269228859 : Int) * (-89269228859 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7968995221080518441881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082P08AtanDown * q11EdgeS004G005082P08AtanDown) = N3.frac (7968995221080518441881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P08AtanDown ^ 2) = (q11EdgeS004G005082P08AtanDown * q11EdgeS004G005082P08AtanDown) := pow_two q11EdgeS004G005082P08AtanDown
  have hBridge8 : (q11EdgeS004G005082P08AtanDown ^ 2) = N3.frac (7968995221080518441881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P08AtanDown ^ 2)) = N3.frac (-7968995221080518441881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7968995221080518441881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P08AtanH3 = N3.frac (143950850749409369147121215006036584845889638005455) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_853d67c0d7e1837c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082P08AtanH4 = N3.frac (13226463058771196255791007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2c1a40c401d21b77
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7968995221080518441881 : Int) * (13226463058771196255791007 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-105401620907145679291940490410776300006811964167 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082P08AtanDown ^ 2)) * q11EdgeS004G005082P08AtanH4) = N3.frac (-105401620907145679291940490410776300006811964167) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-105401620907145679291940490410776300006811964167 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143950850749409369147121215006036584845889638005455 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G005082P08AtanDown ^ 2)) * q11EdgeS004G005082P08AtanH4)) = N3.frac (143950850749409369147121215006036584845889638005455) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143950850749409369147121215006036584845889638005455 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143950850749409369147121215006036584845889638005455 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G005082P08AtanDown ^ 2)) * q11EdgeS004G005082P08AtanH4)) = q11EdgeS004G005082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082P08AtanDown ^ 2) 3 2 q11EdgeS004G005082P08AtanH4 q11EdgeS004G005082P08AtanH3 q11EdgeS004G005082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a865161b93e57a3a : q11EdgeS004G005082P08AtanH2 = N3.frac (1218689297682957749253646064855464689544061434491904116192822910709893200493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G005082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P08AtanH2_exact : hsum (-q11EdgeS004G005082P08AtanDown ^ 2) 2 4 = q11EdgeS004G005082P08AtanH2 := by
  have hBridge1 : q11EdgeS004G005082P08AtanDown = N3.frac (-89269228859) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-89269228859 : Int) * (-89269228859 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7968995221080518441881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082P08AtanDown * q11EdgeS004G005082P08AtanDown) = N3.frac (7968995221080518441881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P08AtanDown ^ 2) = (q11EdgeS004G005082P08AtanDown * q11EdgeS004G005082P08AtanDown) := pow_two q11EdgeS004G005082P08AtanDown
  have hBridge8 : (q11EdgeS004G005082P08AtanDown ^ 2) = N3.frac (7968995221080518441881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P08AtanDown ^ 2)) = N3.frac (-7968995221080518441881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7968995221080518441881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P08AtanH2 = N3.frac (1218689297682957749253646064855464689544061434491904116192822910709893200493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a865161b93e57a3a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082P08AtanH3 = N3.frac (143950850749409369147121215006036584845889638005455) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_853d67c0d7e1837c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7968995221080518441881 : Int) * (143950850749409369147121215006036584845889638005455 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1147143641692518229515820631875568384876981208579964357090037357178460855 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082P08AtanDown ^ 2)) * q11EdgeS004G005082P08AtanH3) = N3.frac (-1147143641692518229515820631875568384876981208579964357090037357178460855) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1147143641692518229515820631875568384876981208579964357090037357178460855 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1218689297682957749253646064855464689544061434491904116192822910709893200493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G005082P08AtanDown ^ 2)) * q11EdgeS004G005082P08AtanH3)) = N3.frac (1218689297682957749253646064855464689544061434491904116192822910709893200493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1218689297682957749253646064855464689544061434491904116192822910709893200493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1218689297682957749253646064855464689544061434491904116192822910709893200493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G005082P08AtanDown ^ 2)) * q11EdgeS004G005082P08AtanH3)) = q11EdgeS004G005082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082P08AtanDown ^ 2) 2 3 q11EdgeS004G005082P08AtanH3 q11EdgeS004G005082P08AtanH2 q11EdgeS004G005082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c820c4abfc979de3 : q11EdgeS004G005082P08AtanH1 = N3.frac (2457353297299433681525916366876676579927612439991267259604700392674372638161965403644452597710697947) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G005082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P08AtanH1_exact : hsum (-q11EdgeS004G005082P08AtanDown ^ 2) 1 5 = q11EdgeS004G005082P08AtanH1 := by
  have hBridge1 : q11EdgeS004G005082P08AtanDown = N3.frac (-89269228859) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-89269228859 : Int) * (-89269228859 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7968995221080518441881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082P08AtanDown * q11EdgeS004G005082P08AtanDown) = N3.frac (7968995221080518441881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P08AtanDown ^ 2) = (q11EdgeS004G005082P08AtanDown * q11EdgeS004G005082P08AtanDown) := pow_two q11EdgeS004G005082P08AtanDown
  have hBridge8 : (q11EdgeS004G005082P08AtanDown ^ 2) = N3.frac (7968995221080518441881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P08AtanDown ^ 2)) = N3.frac (-7968995221080518441881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7968995221080518441881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P08AtanH1 = N3.frac (2457353297299433681525916366876676579927612439991267259604700392674372638161965403644452597710697947) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c820c4abfc979de3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082P08AtanH2 = N3.frac (1218689297682957749253646064855464689544061434491904116192822910709893200493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a865161b93e57a3a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7968995221080518441881 : Int) * (1218689297682957749253646064855464689544061434491904116192822910709893200493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-9711729189217463640333703749156112438511283330666689684132664360291145114674431632068612701047333 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082P08AtanDown ^ 2)) * q11EdgeS004G005082P08AtanH2) = N3.frac (-9711729189217463640333703749156112438511283330666689684132664360291145114674431632068612701047333) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-9711729189217463640333703749156112438511283330666689684132664360291145114674431632068612701047333 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2457353297299433681525916366876676579927612439991267259604700392674372638161965403644452597710697947 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G005082P08AtanDown ^ 2)) * q11EdgeS004G005082P08AtanH2)) = N3.frac (2457353297299433681525916366876676579927612439991267259604700392674372638161965403644452597710697947) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2457353297299433681525916366876676579927612439991267259604700392674372638161965403644452597710697947 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2457353297299433681525916366876676579927612439991267259604700392674372638161965403644452597710697947 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G005082P08AtanDown ^ 2)) * q11EdgeS004G005082P08AtanH2)) = q11EdgeS004G005082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082P08AtanDown ^ 2) 1 4 q11EdgeS004G005082P08AtanH2 q11EdgeS004G005082P08AtanH1 q11EdgeS004G005082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_831e2143021dff31 : q11EdgeS004G005082P08AtanH0 = N3.frac (8927913190888452621685023779310010067830243177736333578571274517181995092118066905514687189527341919883110151292272599029533) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G005082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P08AtanH0_exact : hsum (-q11EdgeS004G005082P08AtanDown ^ 2) 0 6 = q11EdgeS004G005082P08AtanH0 := by
  have hBridge1 : q11EdgeS004G005082P08AtanDown = N3.frac (-89269228859) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-89269228859 : Int) * (-89269228859 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7968995221080518441881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082P08AtanDown * q11EdgeS004G005082P08AtanDown) = N3.frac (7968995221080518441881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082P08AtanDown ^ 2) = (q11EdgeS004G005082P08AtanDown * q11EdgeS004G005082P08AtanDown) := pow_two q11EdgeS004G005082P08AtanDown
  have hBridge8 : (q11EdgeS004G005082P08AtanDown ^ 2) = N3.frac (7968995221080518441881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082P08AtanDown ^ 2)) = N3.frac (-7968995221080518441881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7968995221080518441881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082P08AtanH0 = N3.frac (8927913190888452621685023779310010067830243177736333578571274517181995092118066905514687189527341919883110151292272599029533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_831e2143021dff31
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082P08AtanH1 = N3.frac (2457353297299433681525916366876676579927612439991267259604700392674372638161965403644452597710697947) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c820c4abfc979de3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7968995221080518441881 : Int) * (2457353297299433681525916366876676579927612439991267259604700392674372638161965403644452597710697947 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-19582636682685641472736151680426076722187394416925893386960153231348918170287833877033959588335666042294339593297465518307 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082P08AtanDown ^ 2)) * q11EdgeS004G005082P08AtanH1) = N3.frac (-19582636682685641472736151680426076722187394416925893386960153231348918170287833877033959588335666042294339593297465518307) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-19582636682685641472736151680426076722187394416925893386960153231348918170287833877033959588335666042294339593297465518307 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8927913190888452621685023779310010067830243177736333578571274517181995092118066905514687189527341919883110151292272599029533 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G005082P08AtanDown ^ 2)) * q11EdgeS004G005082P08AtanH1)) = N3.frac (8927913190888452621685023779310010067830243177736333578571274517181995092118066905514687189527341919883110151292272599029533) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8927913190888452621685023779310010067830243177736333578571274517181995092118066905514687189527341919883110151292272599029533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8927913190888452621685023779310010067830243177736333578571274517181995092118066905514687189527341919883110151292272599029533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G005082P08AtanDown ^ 2)) * q11EdgeS004G005082P08AtanH1)) = q11EdgeS004G005082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082P08AtanDown ^ 2) 0 5 q11EdgeS004G005082P08AtanH1 q11EdgeS004G005082P08AtanH0 q11EdgeS004G005082P08AtanH1_exact hBridge33
theorem q11EdgeS004G005082P08AtanP0_exact : (q11EdgeS004G005082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G005082P08AtanP0 := by
  have hBridge1 : q11EdgeS004G005082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G005082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3b0acd363cdabb90 : q11EdgeS004G005082P08AtanP1 = N3.frac (7968995221080518441881) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G005082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P08AtanP1_exact : (q11EdgeS004G005082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G005082P08AtanP1 := by
  have hBridge1 : q11EdgeS004G005082P08AtanP1 = N3.frac (7968995221080518441881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3b0acd363cdabb90
  have hBridge2 : q11EdgeS004G005082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G005082P08AtanDown = N3.frac (-89269228859) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-89269228859 : Int) * (-89269228859 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7968995221080518441881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082P08AtanDown * q11EdgeS004G005082P08AtanDown) = N3.frac (7968995221080518441881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P08AtanDown ^ 2) = (q11EdgeS004G005082P08AtanDown * q11EdgeS004G005082P08AtanDown) := pow_two q11EdgeS004G005082P08AtanDown
  have hBridge10 : (q11EdgeS004G005082P08AtanDown ^ 2) = N3.frac (7968995221080518441881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7968995221080518441881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7968995221080518441881 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P08AtanP0 * (q11EdgeS004G005082P08AtanDown ^ 2)) = N3.frac (7968995221080518441881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7968995221080518441881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7968995221080518441881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082P08AtanP0 * (q11EdgeS004G005082P08AtanDown ^ 2)) = q11EdgeS004G005082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P08AtanDown ^ 2) 0 q11EdgeS004G005082P08AtanP0 q11EdgeS004G005082P08AtanP1 q11EdgeS004G005082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7890789ca6e3e2b5 : q11EdgeS004G005082P08AtanP2 = N3.frac (63504884833604140998110593720884943974818161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G005082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P08AtanP2_exact : (q11EdgeS004G005082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G005082P08AtanP2 := by
  have hBridge1 : q11EdgeS004G005082P08AtanP2 = N3.frac (63504884833604140998110593720884943974818161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7890789ca6e3e2b5
  have hBridge2 : q11EdgeS004G005082P08AtanP1 = N3.frac (7968995221080518441881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3b0acd363cdabb90
  have hBridge3 : q11EdgeS004G005082P08AtanDown = N3.frac (-89269228859) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-89269228859 : Int) * (-89269228859 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7968995221080518441881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082P08AtanDown * q11EdgeS004G005082P08AtanDown) = N3.frac (7968995221080518441881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P08AtanDown ^ 2) = (q11EdgeS004G005082P08AtanDown * q11EdgeS004G005082P08AtanDown) := pow_two q11EdgeS004G005082P08AtanDown
  have hBridge10 : (q11EdgeS004G005082P08AtanDown ^ 2) = N3.frac (7968995221080518441881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7968995221080518441881 : Int) * (7968995221080518441881 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (63504884833604140998110593720884943974818161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P08AtanP1 * (q11EdgeS004G005082P08AtanDown ^ 2)) = N3.frac (63504884833604140998110593720884943974818161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (63504884833604140998110593720884943974818161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (63504884833604140998110593720884943974818161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082P08AtanP1 * (q11EdgeS004G005082P08AtanDown ^ 2)) = q11EdgeS004G005082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P08AtanDown ^ 2) 1 q11EdgeS004G005082P08AtanP1 q11EdgeS004G005082P08AtanP2 q11EdgeS004G005082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6d7e2ee56101ddca : q11EdgeS004G005082P08AtanP3 = N3.frac (506070123754260094198387644773922023597504147250332918224021800841) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G005082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P08AtanP3_exact : (q11EdgeS004G005082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G005082P08AtanP3 := by
  have hBridge1 : q11EdgeS004G005082P08AtanP3 = N3.frac (506070123754260094198387644773922023597504147250332918224021800841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6d7e2ee56101ddca
  have hBridge2 : q11EdgeS004G005082P08AtanP2 = N3.frac (63504884833604140998110593720884943974818161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7890789ca6e3e2b5
  have hBridge3 : q11EdgeS004G005082P08AtanDown = N3.frac (-89269228859) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-89269228859 : Int) * (-89269228859 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7968995221080518441881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082P08AtanDown * q11EdgeS004G005082P08AtanDown) = N3.frac (7968995221080518441881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P08AtanDown ^ 2) = (q11EdgeS004G005082P08AtanDown * q11EdgeS004G005082P08AtanDown) := pow_two q11EdgeS004G005082P08AtanDown
  have hBridge10 : (q11EdgeS004G005082P08AtanDown ^ 2) = N3.frac (7968995221080518441881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (63504884833604140998110593720884943974818161 : Int) * (7968995221080518441881 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (506070123754260094198387644773922023597504147250332918224021800841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P08AtanP2 * (q11EdgeS004G005082P08AtanDown ^ 2)) = N3.frac (506070123754260094198387644773922023597504147250332918224021800841) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (506070123754260094198387644773922023597504147250332918224021800841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (506070123754260094198387644773922023597504147250332918224021800841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082P08AtanP2 * (q11EdgeS004G005082P08AtanDown ^ 2)) = q11EdgeS004G005082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P08AtanDown ^ 2) 2 q11EdgeS004G005082P08AtanP2 q11EdgeS004G005082P08AtanP3 q11EdgeS004G005082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_716a34fe047ad0db : q11EdgeS004G005082P08AtanP4 = N3.frac (4032870397729325246905178836029700692334797290807044864203245935335664805970093015421921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G005082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P08AtanP4_exact : (q11EdgeS004G005082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G005082P08AtanP4 := by
  have hBridge1 : q11EdgeS004G005082P08AtanP4 = N3.frac (4032870397729325246905178836029700692334797290807044864203245935335664805970093015421921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_716a34fe047ad0db
  have hBridge2 : q11EdgeS004G005082P08AtanP3 = N3.frac (506070123754260094198387644773922023597504147250332918224021800841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6d7e2ee56101ddca
  have hBridge3 : q11EdgeS004G005082P08AtanDown = N3.frac (-89269228859) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-89269228859 : Int) * (-89269228859 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7968995221080518441881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082P08AtanDown * q11EdgeS004G005082P08AtanDown) = N3.frac (7968995221080518441881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P08AtanDown ^ 2) = (q11EdgeS004G005082P08AtanDown * q11EdgeS004G005082P08AtanDown) := pow_two q11EdgeS004G005082P08AtanDown
  have hBridge10 : (q11EdgeS004G005082P08AtanDown ^ 2) = N3.frac (7968995221080518441881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (506070123754260094198387644773922023597504147250332918224021800841 : Int) * (7968995221080518441881 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (4032870397729325246905178836029700692334797290807044864203245935335664805970093015421921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P08AtanP3 * (q11EdgeS004G005082P08AtanDown ^ 2)) = N3.frac (4032870397729325246905178836029700692334797290807044864203245935335664805970093015421921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4032870397729325246905178836029700692334797290807044864203245935335664805970093015421921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (4032870397729325246905178836029700692334797290807044864203245935335664805970093015421921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082P08AtanP3 * (q11EdgeS004G005082P08AtanDown ^ 2)) = q11EdgeS004G005082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P08AtanDown ^ 2) 3 q11EdgeS004G005082P08AtanP3 q11EdgeS004G005082P08AtanP4 q11EdgeS004G005082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_678743b3a91d7212 : q11EdgeS004G005082P08AtanP5 = N3.frac (32137924926742082584875189213733308048503159626430672593822024128861296464849437719728767823925954982731873401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G005082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P08AtanP5_exact : (q11EdgeS004G005082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G005082P08AtanP5 := by
  have hBridge1 : q11EdgeS004G005082P08AtanP5 = N3.frac (32137924926742082584875189213733308048503159626430672593822024128861296464849437719728767823925954982731873401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_678743b3a91d7212
  have hBridge2 : q11EdgeS004G005082P08AtanP4 = N3.frac (4032870397729325246905178836029700692334797290807044864203245935335664805970093015421921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_716a34fe047ad0db
  have hBridge3 : q11EdgeS004G005082P08AtanDown = N3.frac (-89269228859) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-89269228859 : Int) * (-89269228859 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7968995221080518441881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082P08AtanDown * q11EdgeS004G005082P08AtanDown) = N3.frac (7968995221080518441881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P08AtanDown ^ 2) = (q11EdgeS004G005082P08AtanDown * q11EdgeS004G005082P08AtanDown) := pow_two q11EdgeS004G005082P08AtanDown
  have hBridge10 : (q11EdgeS004G005082P08AtanDown ^ 2) = N3.frac (7968995221080518441881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4032870397729325246905178836029700692334797290807044864203245935335664805970093015421921 : Int) * (7968995221080518441881 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (32137924926742082584875189213733308048503159626430672593822024128861296464849437719728767823925954982731873401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P08AtanP4 * (q11EdgeS004G005082P08AtanDown ^ 2)) = N3.frac (32137924926742082584875189213733308048503159626430672593822024128861296464849437719728767823925954982731873401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32137924926742082584875189213733308048503159626430672593822024128861296464849437719728767823925954982731873401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (32137924926742082584875189213733308048503159626430672593822024128861296464849437719728767823925954982731873401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082P08AtanP4 * (q11EdgeS004G005082P08AtanDown ^ 2)) = q11EdgeS004G005082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P08AtanDown ^ 2) 4 q11EdgeS004G005082P08AtanP4 q11EdgeS004G005082P08AtanP5 q11EdgeS004G005082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cdaa11e3654cf833 : q11EdgeS004G005082P08AtanP6 = N3.frac (256106970156652126858847533284998654579387378717563446375409008190163757869726861627170978415536014674365961504470535328044668307281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G005082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P08AtanP6_exact : (q11EdgeS004G005082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G005082P08AtanP6 := by
  have hBridge1 : q11EdgeS004G005082P08AtanP6 = N3.frac (256106970156652126858847533284998654579387378717563446375409008190163757869726861627170978415536014674365961504470535328044668307281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cdaa11e3654cf833
  have hBridge2 : q11EdgeS004G005082P08AtanP5 = N3.frac (32137924926742082584875189213733308048503159626430672593822024128861296464849437719728767823925954982731873401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_678743b3a91d7212
  have hBridge3 : q11EdgeS004G005082P08AtanDown = N3.frac (-89269228859) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-89269228859 : Int) * (-89269228859 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7968995221080518441881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082P08AtanDown * q11EdgeS004G005082P08AtanDown) = N3.frac (7968995221080518441881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082P08AtanDown ^ 2) = (q11EdgeS004G005082P08AtanDown * q11EdgeS004G005082P08AtanDown) := pow_two q11EdgeS004G005082P08AtanDown
  have hBridge10 : (q11EdgeS004G005082P08AtanDown ^ 2) = N3.frac (7968995221080518441881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32137924926742082584875189213733308048503159626430672593822024128861296464849437719728767823925954982731873401 : Int) * (7968995221080518441881 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (256106970156652126858847533284998654579387378717563446375409008190163757869726861627170978415536014674365961504470535328044668307281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082P08AtanP5 * (q11EdgeS004G005082P08AtanDown ^ 2)) = N3.frac (256106970156652126858847533284998654579387378717563446375409008190163757869726861627170978415536014674365961504470535328044668307281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (256106970156652126858847533284998654579387378717563446375409008190163757869726861627170978415536014674365961504470535328044668307281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (256106970156652126858847533284998654579387378717563446375409008190163757869726861627170978415536014674365961504470535328044668307281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082P08AtanP5 * (q11EdgeS004G005082P08AtanDown ^ 2)) = q11EdgeS004G005082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082P08AtanDown ^ 2) 5 q11EdgeS004G005082P08AtanP5 q11EdgeS004G005082P08AtanP6 q11EdgeS004G005082P08AtanP5_exact hBridge19
def q11EdgeS004G005082P08AtanSeries : QI := ⟨((-12525490659580768256714239497451181727450969006452300124397717442674372802981521403761979095082019216535919417472531009151391220849862737629619028252373397143171 : Rat) / (45045 * 2 ^ 520)), ((-12525490659439990656336157723504366566115557833486632140928731170042805917350978258304957609164737406967574468556129404330396102723840420818682332377497151078781 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G005082P08AtanShifted : QI := ⟨((8293892248568877513243790399953987108613638674453142477885964596138053564753247274715382533672148659468564040121669879325121270239678254755575344069390401072685690892969232109 : Rat) / (4295825958251953125 * 2 ^ 520)), ((8293892248582303111439123325678694408670200243067432587730643201139412024389328011706933730940191750098358666207256352316632736676001129247846555297722907650621739262585420051 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G005082P08AtanPositive : QI := ⟨((14867480729878193818533845302186704048259232570864493970157139125533205129795373640901672216759695601388318159790596742093596478783730966159257216680892036492863180469560592109 : Rat) / (4295825958251953125 * 2 ^ 520)), ((14867480729891619416802903167877752203583166204425583681907617051016568516152591807731168587457262974680471236530593391464538790563316812350833523569779246835842820601808501011 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G005082P08AtanValue : QI := ⟨((1108645727327 : Rat) / 1099511627776), ((1108645727329 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9aff3b0574ee7409 : q11EdgeS004G005082P08AtanSeries.lo = N3.frac (-12525490659580768256714239497451181727450969006452300124397717442674372802981521403761979095082019216535919417472531009151391220849862737629619028252373397143171) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3d24da243ac7802c : q11EdgeS004G005082P08AtanSeries.hi = N3.frac (-12525490659439990656336157723504366566115557833486632140928731170042805917350978258304957609164737406967574468556129404330396102723840420818682332377497151078781) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P08AtanSeries_exact : atser q11EdgeS004G005082P08AtanRatio = q11EdgeS004G005082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G005082P08AtanRatio q11EdgeS004G005082P08AtanDown q11EdgeS004G005082P08AtanUp q11EdgeS004G005082P08AtanH0 q11EdgeS004G005082P08AtanP6 q11EdgeS004G005082P08AtanSeries
    q11EdgeS004G005082P08AtanDown_exact q11EdgeS004G005082P08AtanUp_exact q11EdgeS004G005082P08AtanH0_exact q11EdgeS004G005082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082P08AtanDown = N3.frac (-89269228859) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G005082P08AtanUp = N3.frac (-44634614429) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G005082P08AtanH0 = N3.frac (8927913190888452621685023779310010067830243177736333578571274517181995092118066905514687189527341919883110151292272599029533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_831e2143021dff31
  have hBridge7 : q11EdgeS004G005082P08AtanP6 = N3.frac (256106970156652126858847533284998654579387378717563446375409008190163757869726861627170978415536014674365961504470535328044668307281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cdaa11e3654cf833
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-89269228859 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89269228858 rfl
  have hBridge11 : q11EdgeS004G005082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-89269228859 : Int) * (8927913190888452621685023779310010067830243177736333578571274517181995092118066905514687189527341919883110151292272599029533 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-796987925870706230625578933968082397854732091794968175785045563117634247632502501637064539907711793883989802624415997240982122676892847 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G005082P08AtanDown * q11EdgeS004G005082P08AtanH0) = N3.frac (-796987925870706230625578933968082397854732091794968175785045563117634247632502501637064539907711793883989802624415997240982122676892847) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G005082P08AtanDown) = N3.frac (89269228859) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-89269228859) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (89269228859 : Int) * (256106970156652126858847533284998654579387378717563446375409008190163757869726861627170978415536014674365961504470535328044668307281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (22862471731299261793811561237806164967154420294754277217339160781857933893960109518415751204899433695122757378262164169821464136097411725022379 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G005082P08AtanDown) * q11EdgeS004G005082P08AtanP6) = N3.frac (22862471731299261793811561237806164967154420294754277217339160781857933893960109518415751204899433695122757378262164169821464136097411725022379) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (22862471731299261793811561237806164967154420294754277217339160781857933893960109518415751204899433695122757378262164169821464136097411725022379 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (22862471731299261793811561237806164967154420294754277217339160781857933893960109518415751204899433695122757378262164169821464136097411725022379 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G005082P08AtanDown) * q11EdgeS004G005082P08AtanP6) / (13 : Rat)) = N3.frac (22862471731299261793811561237806164967154420294754277217339160781857933893960109518415751204899433695122757378262164169821464136097411725022379) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-796987925870706230625578933968082397854732091794968175785045563117634247632502501637064539907711793883989802624415997240982122676892847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (22862471731299261793811561237806164967154420294754277217339160781857933893960109518415751204899433695122757378262164169821464136097411725022379 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-12525490659580768256714239497451181727450969006452300124397717442674372802981521403761979095082019216535919417472531009151391220849862737629619028252373397143171 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G005082P08AtanDown * q11EdgeS004G005082P08AtanH0) - (((-q11EdgeS004G005082P08AtanDown) * q11EdgeS004G005082P08AtanP6) / (13 : Rat))) = N3.frac (-12525490659580768256714239497451181727450969006452300124397717442674372802981521403761979095082019216535919417472531009151391220849862737629619028252373397143171) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-796987925870706230625578933968082397854732091794968175785045563117634247632502501637064539907711793883989802624415997240982122676892847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (22862471731299261793811561237806164967154420294754277217339160781857933893960109518415751204899433695122757378262164169821464136097411725022379 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-12525490659580609819785141593566950613331591009729077744265074795533256642597303128280093951523056595380069464397023808442759864052165874883155873189118992056701 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G005082P08AtanDown * q11EdgeS004G005082P08AtanH0) + (((-q11EdgeS004G005082P08AtanDown) * q11EdgeS004G005082P08AtanP6) / (13 : Rat))) = N3.frac (-12525490659580609819785141593566950613331591009729077744265074795533256642597303128280093951523056595380069464397023808442759864052165874883155873189118992056701) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-44634614429 : Int) * 1099511627776 - (-89269228859 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G005082P08AtanUp - q11EdgeS004G005082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-12525490659580609819785141593566950613331591009729077744265074795533256642597303128280093951523056595380069464397023808442759864052165874883155873189118992056701 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-12525490659439990656336157723504366566115557833486632140928731170042805917350978258304957609164737406967574468556129404330396102723840420818682332377497151078781 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G005082P08AtanDown * q11EdgeS004G005082P08AtanH0) + (((-q11EdgeS004G005082P08AtanDown) * q11EdgeS004G005082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G005082P08AtanUp - q11EdgeS004G005082P08AtanDown)) = N3.frac (-12525490659439990656336157723504366566115557833486632140928731170042805917350978258304957609164737406967574468556129404330396102723840420818682332377497151078781) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G005082P08AtanSeries.lo = N3.frac (-12525490659580768256714239497451181727450969006452300124397717442674372802981521403761979095082019216535919417472531009151391220849862737629619028252373397143171) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9aff3b0574ee7409
  have hBridge53 : q11EdgeS004G005082P08AtanSeries.hi = N3.frac (-12525490659439990656336157723504366566115557833486632140928731170042805917350978258304957609164737406967574468556129404330396102723840420818682332377497151078781) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d24da243ac7802c
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-12525490659580768256714239497451181727450969006452300124397717442674372802981521403761979095082019216535919417472531009151391220849862737629619028252373397143171 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-12525490659580768256714239497451181727450969006452300124397717442674372802981521403761979095082019216535919417472531009151391220849862737629619028252373397143171 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G005082P08AtanDown * q11EdgeS004G005082P08AtanH0) - (((-q11EdgeS004G005082P08AtanDown) * q11EdgeS004G005082P08AtanP6) / (13 : Rat))) = q11EdgeS004G005082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-12525490659439990656336157723504366566115557833486632140928731170042805917350978258304957609164737406967574468556129404330396102723840420818682332377497151078781 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-12525490659439990656336157723504366566115557833486632140928731170042805917350978258304957609164737406967574468556129404330396102723840420818682332377497151078781 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G005082P08AtanDown * q11EdgeS004G005082P08AtanH0) + (((-q11EdgeS004G005082P08AtanDown) * q11EdgeS004G005082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G005082P08AtanUp - q11EdgeS004G005082P08AtanDown)) = q11EdgeS004G005082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_01b136f54949711d : q11EdgeS004G005082P08AtanShifted.lo = N3.frac (8293892248568877513243790399953987108613638674453142477885964596138053564753247274715382533672148659468564040121669879325121270239678254755575344069390401072685690892969232109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_21d6b02744f74b41 : q11EdgeS004G005082P08AtanShifted.hi = N3.frac (8293892248582303111439123325678694408670200243067432587730643201139412024389328011706933730940191750098358666207256352316632736676001129247846555297722907650621739262585420051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P08AtanShifted_exact : atanS q11EdgeS004G005082P08AtanReduced = q11EdgeS004G005082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G005082P08AtanReduced q11EdgeS004G005082P08AtanRatio q11EdgeS004G005082P08AtanIndex q11EdgeS004G005082P08AtanSeries q11EdgeS004G005082P08AtanShifted
    q11EdgeS004G005082P08AtanIndex_exact q11EdgeS004G005082P08AtanRatio_exact q11EdgeS004G005082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G005082P08AtanSeries.lo = N3.frac (-12525490659580768256714239497451181727450969006452300124397717442674372802981521403761979095082019216535919417472531009151391220849862737629619028252373397143171) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9aff3b0574ee7409
  have hBridge9 : q11EdgeS004G005082P08AtanSeries.hi = N3.frac (-12525490659439990656336157723504366566115557833486632140928731170042805917350978258304957609164737406967574468556129404330396102723840420818682332377497151078781) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d24da243ac7802c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-12525490659580768256714239497451181727450969006452300124397717442674372802981521403761979095082019216535919417472531009151391220849862737629619028252373397143171 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (8293892248568877513243790399953987108613638674453142477885964596138053564753247274715382533672148659468564040121669879325121270239678254755575344069390401072685690892969232109 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G005082P08AtanSeries.lo) = N3.frac (8293892248568877513243790399953987108613638674453142477885964596138053564753247274715382533672148659468564040121669879325121270239678254755575344069390401072685690892969232109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-12525490659439990656336157723504366566115557833486632140928731170042805917350978258304957609164737406967574468556129404330396102723840420818682332377497151078781 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (8293892248582303111439123325678694408670200243067432587730643201139412024389328011706933730940191750098358666207256352316632736676001129247846555297722907650621739262585420051 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G005082P08AtanSeries.hi) = N3.frac (8293892248582303111439123325678694408670200243067432587730643201139412024389328011706933730940191750098358666207256352316632736676001129247846555297722907650621739262585420051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G005082P08AtanShifted.lo = N3.frac (8293892248568877513243790399953987108613638674453142477885964596138053564753247274715382533672148659468564040121669879325121270239678254755575344069390401072685690892969232109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01b136f54949711d
  have hBridge21 : q11EdgeS004G005082P08AtanShifted.hi = N3.frac (8293892248582303111439123325678694408670200243067432587730643201139412024389328011706933730940191750098358666207256352316632736676001129247846555297722907650621739262585420051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21d6b02744f74b41
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (8293892248568877513243790399953987108613638674453142477885964596138053564753247274715382533672148659468564040121669879325121270239678254755575344069390401072685690892969232109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8293892248568877513243790399953987108613638674453142477885964596138053564753247274715382533672148659468564040121669879325121270239678254755575344069390401072685690892969232109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G005082P08AtanSeries.lo) = q11EdgeS004G005082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (8293892248582303111439123325678694408670200243067432587730643201139412024389328011706933730940191750098358666207256352316632736676001129247846555297722907650621739262585420051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8293892248582303111439123325678694408670200243067432587730643201139412024389328011706933730940191750098358666207256352316632736676001129247846555297722907650621739262585420051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G005082P08AtanSeries.hi) = q11EdgeS004G005082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G005082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_9136e7fc0b400404 : q11EdgeS004G005082P08AtanPositive.lo = N3.frac (14867480729878193818533845302186704048259232570864493970157139125533205129795373640901672216759695601388318159790596742093596478783730966159257216680892036492863180469560592109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0ffa28698c5a4704 : q11EdgeS004G005082P08AtanPositive.hi = N3.frac (14867480729891619416802903167877752203583166204425583681907617051016568516152591807731168587457262974680471236530593391464538790563316812350833523569779246835842820601808501011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082P08AtanPositive_exact : atanP q11EdgeS004G005082P08AtanMagnitude = q11EdgeS004G005082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G005082P08AtanMagnitude q11EdgeS004G005082P08AtanReduced q11EdgeS004G005082P08AtanShifted q11EdgeS004G005082P08AtanPositive
    q11EdgeS004G005082P08AtanReduced_exact q11EdgeS004G005082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082P08AtanMagnitude = N3.frac (208266142223918181959) (131295595090000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (131295595090000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131295595089999999999 rfl
  have hInt7 : (1 : Int) * 131295595090000000000 < (208266142223918181959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76970547133918181958 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G005082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G005082P08AtanShifted.lo = N3.frac (8293892248568877513243790399953987108613638674453142477885964596138053564753247274715382533672148659468564040121669879325121270239678254755575344069390401072685690892969232109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01b136f54949711d
  have hBridge24 : q11EdgeS004G005082P08AtanShifted.hi = N3.frac (8293892248582303111439123325678694408670200243067432587730643201139412024389328011706933730940191750098358666207256352316632736676001129247846555297722907650621739262585420051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21d6b02744f74b41
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (8293892248582303111439123325678694408670200243067432587730643201139412024389328011706933730940191750098358666207256352316632736676001129247846555297722907650621739262585420051 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (14867480729878193818533845302186704048259232570864493970157139125533205129795373640901672216759695601388318159790596742093596478783730966159257216680892036492863180469560592109 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G005082P08AtanShifted.hi) = N3.frac (14867480729878193818533845302186704048259232570864493970157139125533205129795373640901672216759695601388318159790596742093596478783730966159257216680892036492863180469560592109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (8293892248568877513243790399953987108613638674453142477885964596138053564753247274715382533672148659468564040121669879325121270239678254755575344069390401072685690892969232109 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (14867480729891619416802903167877752203583166204425583681907617051016568516152591807731168587457262974680471236530593391464538790563316812350833523569779246835842820601808501011 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G005082P08AtanShifted.lo) = N3.frac (14867480729891619416802903167877752203583166204425583681907617051016568516152591807731168587457262974680471236530593391464538790563316812350833523569779246835842820601808501011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G005082P08AtanPositive.lo = N3.frac (14867480729878193818533845302186704048259232570864493970157139125533205129795373640901672216759695601388318159790596742093596478783730966159257216680892036492863180469560592109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9136e7fc0b400404
  have hBridge46 : q11EdgeS004G005082P08AtanPositive.hi = N3.frac (14867480729891619416802903167877752203583166204425583681907617051016568516152591807731168587457262974680471236530593391464538790563316812350833523569779246835842820601808501011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ffa28698c5a4704
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (14867480729878193818533845302186704048259232570864493970157139125533205129795373640901672216759695601388318159790596742093596478783730966159257216680892036492863180469560592109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (14867480729878193818533845302186704048259232570864493970157139125533205129795373640901672216759695601388318159790596742093596478783730966159257216680892036492863180469560592109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G005082P08AtanShifted.hi) = q11EdgeS004G005082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (14867480729891619416802903167877752203583166204425583681907617051016568516152591807731168587457262974680471236530593391464538790563316812350833523569779246835842820601808501011 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (14867480729891619416802903167877752203583166204425583681907617051016568516152591807731168587457262974680471236530593391464538790563316812350833523569779246835842820601808501011 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G005082P08AtanShifted.lo) = q11EdgeS004G005082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G005082P08AtanValue_exact : atanI q11EdgeS004G005082P08AtanArgument = q11EdgeS004G005082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G005082P08AtanArgument q11EdgeS004G005082P08AtanMagnitude q11EdgeS004G005082P08AtanPositive q11EdgeS004G005082P08AtanValue
    q11EdgeS004G005082P08AtanMagnitude_exact q11EdgeS004G005082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082P08AtanArgument = N3.frac (208266142223918181959) (131295595090000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (131295595090000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131295595089999999999 rfl
  have hInt7 : (0 : Int) * 131295595090000000000 ≤ (208266142223918181959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 208266142223918181959 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G005082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G005082P08AtanPositive.lo = N3.frac (14867480729878193818533845302186704048259232570864493970157139125533205129795373640901672216759695601388318159790596742093596478783730966159257216680892036492863180469560592109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9136e7fc0b400404
  have hBridge10 : q11EdgeS004G005082P08AtanPositive.hi = N3.frac (14867480729891619416802903167877752203583166204425583681907617051016568516152591807731168587457262974680471236530593391464538790563316812350833523569779246835842820601808501011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ffa28698c5a4704
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1108645727327 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (14867480729878193818533845302186704048259232570864493970157139125533205129795373640901672216759695601388318159790596742093596478783730966159257216680892036492863180469560592109 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12011766284781006982568337212089064196832996659464164939879868215003964138257213221165396439843933766294247397029738719005671294666451655220698331801454980943018649228970819584 rfl
  have hInt13 : (14867480729878193818533845302186704048259232570864493970157139125533205129795373640901672216759695601388318159790596742093596478783730966159257216680892036492863180469560592109 : Int) * 1099511627776 < ((1108645727327 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2733221708487164070906075777270856184326867436936820404347617752585070547647643311306293691038101509591921671622855620855347837444489097788020020724889211056981350771029180415 rfl
  have hBridge14 : (rdn q11EdgeS004G005082P08AtanPositive.lo) = N3.frac (1108645727327) 1099511627776 := root129_rdn_cert (1108645727327 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1108645727329 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (14867480729891619416802903167877752203583166204425583681907617051016568516152591807731168587457262974680471236530593391464538790563316812350833523569779246835842820601808501011 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12028379698191297848994664594549493823821185066197797789820890788359467070210640284660317520845755904568437803007852038909585235785946428926878988752358164777612876039151681535 rfl
  have hInt17 : (14867480729891619416802903167877752203583166204425583681907617051016568516152591807731168587457262974680471236530593391464538790563316812350833523569779246835842820601808501011 : Int) * 1099511627776 ≤ (1108645727329 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2716608295076873204479748394810426557338679030203187554406595179229567615694216247811372610036279371317731265644742300951433896324994324081839363773986027222387123960848318464 rfl
  have hBridge18 : (rup q11EdgeS004G005082P08AtanPositive.hi) = N3.frac (1108645727329) 1099511627776 := root129_rup_cert (1108645727329 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G005082P08AtanValue.lo = N3.frac (1108645727327) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G005082P08AtanValue.hi = N3.frac (1108645727329) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1108645727327 : Int) * 1099511627776 = (1108645727327 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G005082P08AtanPositive.lo) = q11EdgeS004G005082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1108645727329 : Int) * 1099511627776 = (1108645727329 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G005082P08AtanPositive.hi) = q11EdgeS004G005082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G005082P08 : EV := ⟨⟨((-31145245661 : Rat) / 137438953472), ((-7786311415 : Rat) / 34359738368)⟩, ⟨((70830272137 : Rat) / 549755813888), ((283321088561 : Rat) / 2199023255552)⟩, ⟨((1108645727327 : Rat) / 1099511627776), ((1108645727329 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G005082P08AtU_exact : edge q11EdgeS004G005082P08U q11EdgeS004G005082Y = q11EdgeS004G005082P08 := by
  refine q11Edge082_exact q11EdgeS004G005082P08U q11EdgeS004G005082Y q11EdgeS004G005082P08LogArgument q11EdgeS004G005082P08AtanArgument q11EdgeS004G005082P08LogValue q11EdgeS004G005082P08AtanValue q11EdgeS004G005082P08
    q11EdgeS004G005082P08LogArgument_exact q11EdgeS004G005082P08AtanArgument_exact q11EdgeS004G005082P08LogValue_exact q11EdgeS004G005082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082P08U = N3.frac (208266142223918181959) (216436121822655205000) := rfl
  have hBridge5 : q11EdgeS004G005082Y = N3.frac (26259119018000000) (43287224364531041) := rfl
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
  have hInt17 : 0 < (216436121822655205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 216436121822655204999 rfl
  have hInt18 : (0 : Int) * 216436121822655205000 ≤ (208266142223918181959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 208266142223918181959 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G005082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (43287224364531041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43287224364531040 rfl
  have hInt22 : (0 : Int) * 43287224364531041 ≤ (26259119018000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26259119018000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G005082P08LogValue.lo = N3.frac (70830272137) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G005082P08LogValue.hi = N3.frac (283321088561) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (70830272137 : Int) * (549755813888 : Int) = (70830272137 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P08LogValue.lo) = N3.frac (70830272137) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (283321088561 : Int) * (2199023255552 : Int) = (283321088561 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P08LogValue.hi) = N3.frac (283321088561) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G005082P08AtanValue.lo = N3.frac (1108645727327) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G005082P08AtanValue.hi = N3.frac (1108645727329) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((70830272137 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-478925541751 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P08LogValue.lo) - (1 : Rat)) = N3.frac (-478925541751) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (118987016307376130221974487040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (208266142223918181959 : Int) * (-478925541751 : Int) * (118987016307376130221974487040000 : Int) = (-99743974992980831244613069470209 : Int) * 216436121822655205000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G005082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P08LogValue.lo) - (1 : Rat))) = N3.frac (-99743974992980831244613069470209) (118987016307376130221974487040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (371834425960550406943670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (26259119018000000 : Int) * (1108645727327 : Int) * (371834425960550406943670272 : Int) = (227437969552163031288171875 : Int) * 43287224364531041 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G005082Y * q11EdgeS004G005082P08AtanValue.lo) = N3.frac (227437969552163031288171875) (371834425960550406943670272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (118987016307376130221974487040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (371834425960550406943670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (118987016307376130221974487040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-99743974992980831244613069470209 : Int) * 371834425960550406943670272 + (227437969552163031288171875 : Int) * 118987016307376130221974487040000) * (118987016307376130221974487040000 : Int) = (-26963824736288661232398069470209 : Int) * 118987016307376130221974487040000 * 371834425960550406943670272 := rfl
  have hBridge57 : ((q11EdgeS004G005082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082P08AtanValue.lo)) = N3.frac (-26963824736288661232398069470209) (118987016307376130221974487040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((283321088561 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1915702166991 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1915702166991) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (475948065229504520887897948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (208266142223918181959 : Int) * (-1915702166991 : Int) * (475948065229504520887897948160000 : Int) = (-398975899969215865129541341515369 : Int) * 216436121822655205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G005082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P08LogValue.hi) - (1 : Rat))) = N3.frac (-398975899969215865129541341515369) (475948065229504520887897948160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (371834425960550406943670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (26259119018000000 : Int) * (1108645727329 : Int) * (371834425960550406943670272 : Int) = (227437969552573330022828125 : Int) * 43287224364531041 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G005082Y * q11EdgeS004G005082P08AtanValue.hi) = N3.frac (227437969552573330022828125) (371834425960550406943670272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (475948065229504520887897948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (371834425960550406943670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (475948065229504520887897948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-398975899969215865129541341515369 : Int) * 371834425960550406943670272 + (227437969552573330022828125 : Int) * 475948065229504520887897948160000) * (475948065229504520887897948160000 : Int) = (-107855298941922002700321341515369 : Int) * 475948065229504520887897948160000 * 371834425960550406943670272 := rfl
  have hBridge77 : ((q11EdgeS004G005082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082P08AtanValue.hi)) = N3.frac (-107855298941922002700321341515369) (475948065229504520887897948160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (118987016307376130221974487040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-249161965288 : Int) * 118987016307376130221974487040000 ≤ (-26963824736288661232398069470209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37621448081547283492658338594816 rfl
  have hInt80 : (-26963824736288661232398069470209 : Int) * 1099511627776 < ((-249161965288 : Int)+1) * 118987016307376130221974487040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81365568225828846729316148445183 rfl
  have hBridge81 : (rdn ((q11EdgeS004G005082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082P08AtanValue.lo))) = N3.frac (-249161965288) 1099511627776 := root129_rdn_cert (-249161965288 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (475948065229504520887897948160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-249161965280 : Int)-1) * 475948065229504520887897948160000 < (-107855298941922002700321341515369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 373177055242782124677682121670655 rfl
  have hInt84 : (-107855298941922002700321341515369 : Int) * 1099511627776 ≤ (-249161965280 : Int) * 475948065229504520887897948160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102771009986722396210215826489344 rfl
  have hBridge85 : (rup ((q11EdgeS004G005082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082P08AtanValue.hi))) = N3.frac (-249161965280) 1099511627776 := root129_rup_cert (-249161965280 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G005082P08.g.lo = N3.frac (-31145245661) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-249161965288 : Int) * 137438953472 = (-31145245661 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G005082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082P08AtanValue.lo))) = q11EdgeS004G005082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G005082P08.g.hi = N3.frac (-7786311415) (34359738368) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-249161965280 : Int) * 34359738368 = (-7786311415 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G005082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082P08AtanValue.hi))) = q11EdgeS004G005082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G005082P08.l.lo = N3.frac (70830272137) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (70830272137 : Int) * 549755813888 = (70830272137 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P08LogValue.lo) = q11EdgeS004G005082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G005082P08.l.hi = N3.frac (283321088561) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (283321088561 : Int) * 2199023255552 = (283321088561 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082P08LogValue.hi) = q11EdgeS004G005082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G005082P08.a.lo = N3.frac (1108645727327) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1108645727327 : Int) * 1099511627776 = (1108645727327 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G005082P08AtanValue.lo = q11EdgeS004G005082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G005082P08.a.hi = N3.frac (1108645727329) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1108645727329 : Int) * 1099511627776 = (1108645727329 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G005082P08AtanValue.hi = q11EdgeS004G005082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G005082P08_exact : edge (q11EdgeS004G005082X - pinnedEdge 8) q11EdgeS004G005082Y = q11EdgeS004G005082P08 := by
  rw [q11EdgeS004G005082P08U_exact]
  exact q11EdgeS004G005082P08AtU_exact

end Li2Lean.P0.Q11Data
end
