/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G020.Coordinates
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
def q11EdgeS001G020082P06U : Rat := ((7019598971516497268241 : Rat) / 5010781627963400045000)
def q11EdgeS001G020082P06LogArgument : Rat := ((49557469396929797106526938588122415507234081 : Rat) / 25107932523135541619802086076706002025000000)
def q11EdgeS001G020082P06AtanArgument : Rat := ((2339866323838832422747 : Rat) / 177231698950000000000)
theorem q11EdgeS001G020082P06U_exact : q11EdgeS001G020082X - pinnedEdge 6 = q11EdgeS001G020082P06U := by
  have hBridge1 : q11EdgeS001G020082X = N3.frac (12030380599479897313241) (5010781627963400045000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030380599479897313241 : Int) * 32 - (32 : Int) * 5010781627963400045000) * (5010781627963400045000 : Int) = (7019598971516497268241 : Int) * 5010781627963400045000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G020082X - pinnedEdge 6) = N3.frac (7019598971516497268241) (5010781627963400045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G020082P06U = N3.frac (7019598971516497268241) (5010781627963400045000) := rfl
  have hInt9 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7019598971516497268241 : Int) * 5010781627963400045000 = (7019598971516497268241 : Int) * 5010781627963400045000 := rfl
  have hBridge12 : (q11EdgeS001G020082X - pinnedEdge 6) = q11EdgeS001G020082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G020082P06LogArgument_exact : q11EdgeS001G020082P06U ^ 2 + q11EdgeS001G020082Y ^ 2 = q11EdgeS001G020082P06LogArgument := by
  have hBridge1 : q11EdgeS001G020082P06U = N3.frac (7019598971516497268241) (5010781627963400045000) := rfl
  have hInt2 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7019598971516497268241 : Int) * (7019598971516497268241 : Int) * (25107932523135541619802086076706002025000000 : Int) = (49274769720915466226604438588122415507234081 : Int) * 5010781627963400045000 * 5010781627963400045000 := rfl
  have hBridge6 : (q11EdgeS001G020082P06U * q11EdgeS001G020082P06U) = N3.frac (49274769720915466226604438588122415507234081) (25107932523135541619802086076706002025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P06U ^ 2) = (q11EdgeS001G020082P06U * q11EdgeS001G020082P06U) := pow_two q11EdgeS001G020082P06U
  have hBridge8 : (q11EdgeS001G020082P06U ^ 2) = N3.frac (49274769720915466226604438588122415507234081) (25107932523135541619802086076706002025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082Y = N3.frac (106339019370000000) (1002156325592680009) := rfl
  have hInt10 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1004317300925421664792083443068240081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (106339019370000000 : Int) * (106339019370000000 : Int) * (1004317300925421664792083443068240081 : Int) = (11307987040573235196900000000000000 : Int) * 1002156325592680009 * 1002156325592680009 := rfl
  have hBridge14 : (q11EdgeS001G020082Y * q11EdgeS001G020082Y) = N3.frac (11307987040573235196900000000000000) (1004317300925421664792083443068240081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G020082Y ^ 2) = (q11EdgeS001G020082Y * q11EdgeS001G020082Y) := pow_two q11EdgeS001G020082Y
  have hBridge16 : (q11EdgeS001G020082Y ^ 2) = N3.frac (11307987040573235196900000000000000) (1004317300925421664792083443068240081) := hBridge15.trans hBridge14
  have hInt17 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1004317300925421664792083443068240081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((49274769720915466226604438588122415507234081 : Int) * 1004317300925421664792083443068240081 + (11307987040573235196900000000000000 : Int) * 25107932523135541619802086076706002025000000) * (25107932523135541619802086076706002025000000 : Int) = (49557469396929797106526938588122415507234081 : Int) * 25107932523135541619802086076706002025000000 * 1004317300925421664792083443068240081 := rfl
  have hBridge21 : ((q11EdgeS001G020082P06U ^ 2) + (q11EdgeS001G020082Y ^ 2)) = N3.frac (49557469396929797106526938588122415507234081) (25107932523135541619802086076706002025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G020082P06LogArgument = N3.frac (49557469396929797106526938588122415507234081) (25107932523135541619802086076706002025000000) := rfl
  have hInt23 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49557469396929797106526938588122415507234081 : Int) * 25107932523135541619802086076706002025000000 = (49557469396929797106526938588122415507234081 : Int) * 25107932523135541619802086076706002025000000 := rfl
  have hBridge26 : ((q11EdgeS001G020082P06U ^ 2) + (q11EdgeS001G020082Y ^ 2)) = q11EdgeS001G020082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G020082P06AtanArgument_exact : q11EdgeS001G020082P06U / q11EdgeS001G020082Y = q11EdgeS001G020082P06AtanArgument := by
  have hBridge1 : q11EdgeS001G020082P06U = N3.frac (7019598971516497268241) (5010781627963400045000) := rfl
  have hBridge2 : q11EdgeS001G020082Y = N3.frac (106339019370000000) (1002156325592680009) := rfl
  have hInt3 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177231698950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (106339019370000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7019598971516497268241 : Int) * 1002156325592680009 * (177231698950000000000 : Int) = (2339866323838832422747 : Int) * 5010781627963400045000 * (106339019370000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G020082P06U / q11EdgeS001G020082Y) = N3.frac (2339866323838832422747) (177231698950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G020082P06AtanArgument = N3.frac (2339866323838832422747) (177231698950000000000) := rfl
  have hInt10 : (177231698950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (177231698950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2339866323838832422747 : Int) * 177231698950000000000 = (2339866323838832422747 : Int) * 177231698950000000000 := rfl
  have hBridge13 : (q11EdgeS001G020082P06U / q11EdgeS001G020082Y) = q11EdgeS001G020082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G020082P06LogK : Int := 1
def q11EdgeS001G020082P06LogDown : Rat := ((1085095592695 : Rat) / 1099511627776)
def q11EdgeS001G020082P06LogUp : Rat := ((135636949087 : Rat) / 137438953472)
def q11EdgeS001G020082P06LogY : Rat := ((-14416035081 : Rat) / 2184607220471)
theorem q11EdgeS001G020082P06LogK_exact : logRed q11EdgeS001G020082P06LogArgument = q11EdgeS001G020082P06LogK := by
  have hBridge1 : q11EdgeS001G020082P06LogArgument = N3.frac (49557469396929797106526938588122415507234081) (25107932523135541619802086076706002025000000) := rfl
  have hInt2 : (25107932523135541619802086076706002025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (6316888354328362554374734658421882843060321 : Int) * 49557469396929797106526938588122415507234081 + (-12468131377005776303701991121736412171984486 : Int) * 25107932523135541619802086076706002025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G020082P06LogArgument.num = (49557469396929797106526938588122415507234081 : Int) ∧ q11EdgeS001G020082P06LogArgument.den = (25107932523135541619802086076706002025000000 : Nat) := N3.canonical hInt2 (6316888354328362554374734658421882843060321) (-12468131377005776303701991121736412171984486) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 49557469396929797106526938588122415507234081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (49557469396929797106526938588122415507234081 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 49557469396929797106526938588122415507234081 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25107932523135541619802086076706002025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25107932523135541619802086076706002025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25107932523135541619802086076706002025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50215865046271083239604172153412004050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49557469396929797106526938588122415507234081 : Int) * 1 * (50215865046271083239604172153412004050000000 : Int) = (49557469396929797106526938588122415507234081 : Int) * 25107932523135541619802086076706002025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G020082P06LogArgument / pow2z (1 : Int)) = N3.frac (49557469396929797106526938588122415507234081) (50215865046271083239604172153412004050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50215865046271083239604172153412004050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50215865046271083239604172153412004049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (49557469396929797106526938588122415507234081 : Int) * 3 ≤ (4 : Int) * 50215865046271083239604172153412004050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52191051994294941638835872849280769678297757 rfl
  have hBridge42 : (q11EdgeS001G020082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50215865046271083239604172153412004050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50215865046271083239604172153412004049999999 rfl
  have hInt45 : (2 : Int) * 50215865046271083239604172153412004050000000 ≤ (49557469396929797106526938588122415507234081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48240678098247224840372471457543238421702243 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G020082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G020082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G020082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 49557469396929797106526938588122415507234081 : Int) - (Nat.log2 25107932523135541619802086076706002025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G020082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G020082P06LogDown_exact : rdn (q11EdgeS001G020082P06LogArgument / pow2z q11EdgeS001G020082P06LogK) = q11EdgeS001G020082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G020082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G020082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G020082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P06LogArgument = N3.frac (49557469396929797106526938588122415507234081) (25107932523135541619802086076706002025000000) := rfl
  have hInt10 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50215865046271083239604172153412004050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49557469396929797106526938588122415507234081 : Int) * 1 * (50215865046271083239604172153412004050000000 : Int) = (49557469396929797106526938588122415507234081 : Int) * 25107932523135541619802086076706002025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P06LogArgument / pow2z q11EdgeS001G020082P06LogK) = N3.frac (49557469396929797106526938588122415507234081) (50215865046271083239604172153412004050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50215865046271083239604172153412004050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1085095592695 : Int) * 50215865046271083239604172153412004050000000 ≤ (49557469396929797106526938588122415507234081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1931605876879241019051292749478689023433856 rfl
  have hInt18 : (49557469396929797106526938588122415507234081 : Int) * 1099511627776 < ((1085095592695 : Int)+1) * 50215865046271083239604172153412004050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48284259169391842220552879403933315026566143 rfl
  have hBridge19 : (rdn (q11EdgeS001G020082P06LogArgument / pow2z q11EdgeS001G020082P06LogK)) = N3.frac (1085095592695) 1099511627776 := root129_rdn_cert (1085095592695 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G020082P06LogDown = N3.frac (1085095592695) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1085095592695 : Int) * 1099511627776 = (1085095592695 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G020082P06LogArgument / pow2z q11EdgeS001G020082P06LogK)) = q11EdgeS001G020082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G020082P06LogUp_exact : rup (q11EdgeS001G020082P06LogArgument / pow2z q11EdgeS001G020082P06LogK) = q11EdgeS001G020082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G020082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G020082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G020082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P06LogArgument = N3.frac (49557469396929797106526938588122415507234081) (25107932523135541619802086076706002025000000) := rfl
  have hInt10 : (25107932523135541619802086076706002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50215865046271083239604172153412004050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49557469396929797106526938588122415507234081 : Int) * 1 * (50215865046271083239604172153412004050000000 : Int) = (49557469396929797106526938588122415507234081 : Int) * 25107932523135541619802086076706002025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P06LogArgument / pow2z q11EdgeS001G020082P06LogK) = N3.frac (49557469396929797106526938588122415507234081) (50215865046271083239604172153412004050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50215865046271083239604172153412004050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1085095592696 : Int)-1) * 50215865046271083239604172153412004050000000 < (49557469396929797106526938588122415507234081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1931605876879241019051292749478689023433855 rfl
  have hInt18 : (49557469396929797106526938588122415507234081 : Int) * 1099511627776 ≤ (1085095592696 : Int) * 50215865046271083239604172153412004050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48284259169391842220552879403933315026566144 rfl
  have hBridge19 : (rup (q11EdgeS001G020082P06LogArgument / pow2z q11EdgeS001G020082P06LogK)) = N3.frac (1085095592696) 1099511627776 := root129_rup_cert (1085095592696 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G020082P06LogUp = N3.frac (135636949087) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1085095592696 : Int) * 137438953472 = (135636949087 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G020082P06LogArgument / pow2z q11EdgeS001G020082P06LogK)) = q11EdgeS001G020082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G020082P06LogY_exact : logCoordinate q11EdgeS001G020082P06LogDown = q11EdgeS001G020082P06LogY := by
  have hBridge1 : q11EdgeS001G020082P06LogDown = N3.frac (1085095592695) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1085095592695 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-14416035081 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G020082P06LogDown - (1 : Rat)) = N3.frac (-14416035081) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1085095592695 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2184607220471 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G020082P06LogDown + (1 : Rat)) = N3.frac (2184607220471) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2184607220471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2184607220471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-14416035081 : Int) * 1099511627776 * (2184607220471 : Int) = (-14416035081 : Int) * 1099511627776 * (2184607220471 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G020082P06LogDown - (1 : Rat)) / (q11EdgeS001G020082P06LogDown + (1 : Rat))) = N3.frac (-14416035081) (2184607220471) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G020082P06LogDown = ((q11EdgeS001G020082P06LogDown - (1 : Rat)) / (q11EdgeS001G020082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G020082P06LogDown = N3.frac (-14416035081) (2184607220471) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G020082P06LogY = N3.frac (-14416035081) (2184607220471) := rfl
  have hInt23 : (2184607220471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2184607220471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-14416035081 : Int) * 2184607220471 = (-14416035081 : Int) * 2184607220471 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G020082P06LogDown = q11EdgeS001G020082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G020082P06LogH0 : Rat := ((136176648323822789310416636075771561839010761135837764161126664850542296086480046779213172581596093409766394376437095918457556 : Rat) / 136174671666613400462719641732811928579157114700507899057575395078720919232441679279389788419331513801447297138985757787286055)
def q11EdgeS001G020082P06LogH1 : Rat := ((28533888151239120870990170346326361959812623064094426470353205531324416527639455477507751852023697623 : Rat) / 85599427893722183242793590929877053565976983458493020975838049353642597638284341807219144487155598565)
def q11EdgeS001G020082P06LogH2 : Rat := ((1195766499546109466826632587386622936750831902061725149183046285655367374496 : Rat) / 5978646531330934121080407612105577925203984828804107937274398803060974547655)
def q11EdgeS001G020082P06LogH3 : Rat := ((250553719000837119857036276333302602946035407139991 : Rat) / 1753816631135578680737424288365188570948344991414637)
def q11EdgeS001G020082P06LogH4 : Rat := ((52499466183681422020169300 : Rat) / 472478362065668811744722259)
def q11EdgeS001G020082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G020082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G020082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G020082P06LogP1 : Rat := ((207822067456622676561 : Rat) / 4772508707734028401461841)
def q11EdgeS001G020082P06LogP2 : Rat := ((43190011721945026172463211923731618786721 : Rat) / 22776839365397125723862653095651799622705779109281)
def q11EdgeS001G020082P06LogP3 : Rat := ((8975837529530383352705905535220300392433691937724854424746481 : Rat) / 108702664206016984019643774765555962276436087796438326132261796419290446321)
def q11EdgeS001G020082P06LogP4 : Rat := ((1865377112541748764772568855321191615279999838914725609143759188598049108085931841 : Rat) / 518784411477104140865415702605315476157436263384806187732351814264500591747177829134661481740336961)
def q11EdgeS001G020082P06LogP5 : Rat := ((387666528114691342014175087238739969538988832996029824726980987808803853936803545734852331827234278801 : Rat) / 2475903121211152735685811667869307792348311176372870891955916274158562167862575986897996153078754796389950857072468323405201)
def q11EdgeS001G020082P06LogP6 : Rat := ((80565659356526095445230327706745964082548816063137411136545870809545177448928326552021377538389162094721945887121121883361 : Rat) / 11816269205486086026804411000613975544600385088279638878415810461193805095547238813428729310992415145202559684279708997438028419918583408063382435041)
theorem q11EdgeS001G020082P06LogH6_exact : hsum (q11EdgeS001G020082P06LogY ^ 2) 6 0 = q11EdgeS001G020082P06LogH6 := by
  have hBridge1 : q11EdgeS001G020082P06LogY = N3.frac (-14416035081) (2184607220471) := rfl
  have hInt2 : (2184607220471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2184607220471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4772508707734028401461841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14416035081 : Int) * (-14416035081 : Int) * (4772508707734028401461841 : Int) = (207822067456622676561 : Int) * 2184607220471 * 2184607220471 := rfl
  have hBridge6 : (q11EdgeS001G020082P06LogY * q11EdgeS001G020082P06LogY) = N3.frac (207822067456622676561) (4772508707734028401461841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P06LogY ^ 2) = (q11EdgeS001G020082P06LogY * q11EdgeS001G020082P06LogY) := pow_two q11EdgeS001G020082P06LogY
  have hBridge8 : (q11EdgeS001G020082P06LogY ^ 2) = N3.frac (207822067456622676561) (4772508707734028401461841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G020082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G020082P06LogH5_exact : hsum (q11EdgeS001G020082P06LogY ^ 2) 5 1 = q11EdgeS001G020082P06LogH5 := by
  have hBridge1 : q11EdgeS001G020082P06LogY = N3.frac (-14416035081) (2184607220471) := rfl
  have hInt2 : (2184607220471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2184607220471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4772508707734028401461841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14416035081 : Int) * (-14416035081 : Int) * (4772508707734028401461841 : Int) = (207822067456622676561 : Int) * 2184607220471 * 2184607220471 := rfl
  have hBridge6 : (q11EdgeS001G020082P06LogY * q11EdgeS001G020082P06LogY) = N3.frac (207822067456622676561) (4772508707734028401461841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P06LogY ^ 2) = (q11EdgeS001G020082P06LogY * q11EdgeS001G020082P06LogY) := pow_two q11EdgeS001G020082P06LogY
  have hBridge8 : (q11EdgeS001G020082P06LogY ^ 2) = N3.frac (207822067456622676561) (4772508707734028401461841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4772508707734028401461841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (207822067456622676561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4772508707734028401461841 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G020082P06LogY ^ 2) * q11EdgeS001G020082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G020082P06LogY ^ 2) * q11EdgeS001G020082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G020082P06LogY ^ 2) * q11EdgeS001G020082P06LogH6)) = q11EdgeS001G020082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082P06LogY ^ 2) 5 0 q11EdgeS001G020082P06LogH6 q11EdgeS001G020082P06LogH5 q11EdgeS001G020082P06LogH6_exact hBridge32
theorem q11EdgeS001G020082P06LogH4_exact : hsum (q11EdgeS001G020082P06LogY ^ 2) 4 2 = q11EdgeS001G020082P06LogH4 := by
  have hBridge1 : q11EdgeS001G020082P06LogY = N3.frac (-14416035081) (2184607220471) := rfl
  have hInt2 : (2184607220471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2184607220471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4772508707734028401461841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14416035081 : Int) * (-14416035081 : Int) * (4772508707734028401461841 : Int) = (207822067456622676561 : Int) * 2184607220471 * 2184607220471 := rfl
  have hBridge6 : (q11EdgeS001G020082P06LogY * q11EdgeS001G020082P06LogY) = N3.frac (207822067456622676561) (4772508707734028401461841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P06LogY ^ 2) = (q11EdgeS001G020082P06LogY * q11EdgeS001G020082P06LogY) := pow_two q11EdgeS001G020082P06LogY
  have hBridge8 : (q11EdgeS001G020082P06LogY ^ 2) = N3.frac (207822067456622676561) (4772508707734028401461841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P06LogH4 = N3.frac (52499466183681422020169300) (472478362065668811744722259) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4772508707734028401461841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52497595785074312416080251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (207822067456622676561 : Int) * (1 : Int) * (52497595785074312416080251 : Int) = (207822067456622676561 : Int) * 4772508707734028401461841 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G020082P06LogY ^ 2) * q11EdgeS001G020082P06LogH5) = N3.frac (207822067456622676561) (52497595785074312416080251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52497595785074312416080251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (472478362065668811744722259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52497595785074312416080251 + (207822067456622676561 : Int) * 9) * (472478362065668811744722259 : Int) = (52499466183681422020169300 : Int) * 9 * 52497595785074312416080251 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G020082P06LogY ^ 2) * q11EdgeS001G020082P06LogH5)) = N3.frac (52499466183681422020169300) (472478362065668811744722259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (472478362065668811744722259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (472478362065668811744722259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52499466183681422020169300 : Int) * 472478362065668811744722259 = (52499466183681422020169300 : Int) * 472478362065668811744722259 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G020082P06LogY ^ 2) * q11EdgeS001G020082P06LogH5)) = q11EdgeS001G020082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082P06LogY ^ 2) 4 1 q11EdgeS001G020082P06LogH5 q11EdgeS001G020082P06LogH4 q11EdgeS001G020082P06LogH5_exact hBridge32
theorem q11EdgeS001G020082P06LogH3_exact : hsum (q11EdgeS001G020082P06LogY ^ 2) 3 3 = q11EdgeS001G020082P06LogH3 := by
  have hBridge1 : q11EdgeS001G020082P06LogY = N3.frac (-14416035081) (2184607220471) := rfl
  have hInt2 : (2184607220471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2184607220471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4772508707734028401461841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14416035081 : Int) * (-14416035081 : Int) * (4772508707734028401461841 : Int) = (207822067456622676561 : Int) * 2184607220471 * 2184607220471 := rfl
  have hBridge6 : (q11EdgeS001G020082P06LogY * q11EdgeS001G020082P06LogY) = N3.frac (207822067456622676561) (4772508707734028401461841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P06LogY ^ 2) = (q11EdgeS001G020082P06LogY * q11EdgeS001G020082P06LogY) := pow_two q11EdgeS001G020082P06LogY
  have hBridge8 : (q11EdgeS001G020082P06LogY ^ 2) = N3.frac (207822067456622676561) (4772508707734028401461841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P06LogH3 = N3.frac (250553719000837119857036276333302602946035407139991) (1753816631135578680737424288365188570948344991414637) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082P06LogH4 = N3.frac (52499466183681422020169300) (472478362065668811744722259) := rfl
  have hInt19 : (4772508707734028401461841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (472478362065668811744722259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (250545233019368382962489184052169795849763570202091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (207822067456622676561 : Int) * (52499466183681422020169300 : Int) * (250545233019368382962489184052169795849763570202091 : Int) = (1212283066962413506727468733258156610262419700 : Int) * 4772508707734028401461841 * 472478362065668811744722259 := rfl
  have hBridge23 : ((q11EdgeS001G020082P06LogY ^ 2) * q11EdgeS001G020082P06LogH4) = N3.frac (1212283066962413506727468733258156610262419700) (250545233019368382962489184052169795849763570202091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (250545233019368382962489184052169795849763570202091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1753816631135578680737424288365188570948344991414637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 250545233019368382962489184052169795849763570202091 + (1212283066962413506727468733258156610262419700 : Int) * 7) * (1753816631135578680737424288365188570948344991414637 : Int) = (250553719000837119857036276333302602946035407139991 : Int) * 7 * 250545233019368382962489184052169795849763570202091 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G020082P06LogY ^ 2) * q11EdgeS001G020082P06LogH4)) = N3.frac (250553719000837119857036276333302602946035407139991) (1753816631135578680737424288365188570948344991414637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1753816631135578680737424288365188570948344991414637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1753816631135578680737424288365188570948344991414637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (250553719000837119857036276333302602946035407139991 : Int) * 1753816631135578680737424288365188570948344991414637 = (250553719000837119857036276333302602946035407139991 : Int) * 1753816631135578680737424288365188570948344991414637 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G020082P06LogY ^ 2) * q11EdgeS001G020082P06LogH4)) = q11EdgeS001G020082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082P06LogY ^ 2) 3 2 q11EdgeS001G020082P06LogH4 q11EdgeS001G020082P06LogH3 q11EdgeS001G020082P06LogH4_exact hBridge32
theorem q11EdgeS001G020082P06LogH2_exact : hsum (q11EdgeS001G020082P06LogY ^ 2) 2 4 = q11EdgeS001G020082P06LogH2 := by
  have hBridge1 : q11EdgeS001G020082P06LogY = N3.frac (-14416035081) (2184607220471) := rfl
  have hInt2 : (2184607220471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2184607220471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4772508707734028401461841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14416035081 : Int) * (-14416035081 : Int) * (4772508707734028401461841 : Int) = (207822067456622676561 : Int) * 2184607220471 * 2184607220471 := rfl
  have hBridge6 : (q11EdgeS001G020082P06LogY * q11EdgeS001G020082P06LogY) = N3.frac (207822067456622676561) (4772508707734028401461841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P06LogY ^ 2) = (q11EdgeS001G020082P06LogY * q11EdgeS001G020082P06LogY) := pow_two q11EdgeS001G020082P06LogY
  have hBridge8 : (q11EdgeS001G020082P06LogY ^ 2) = N3.frac (207822067456622676561) (4772508707734028401461841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P06LogH2 = N3.frac (1195766499546109466826632587386622936750831902061725149183046285655367374496) (5978646531330934121080407612105577925203984828804107937274398803060974547655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082P06LogH3 = N3.frac (250553719000837119857036276333302602946035407139991) (1753816631135578680737424288365188570948344991414637) := rfl
  have hInt19 : (4772508707734028401461841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1753816631135578680737424288365188570948344991414637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1195729306266186824216081522421115585040796965760821587454879760612194909531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (207822067456622676561 : Int) * (250553719000837119857036276333302602946035407139991 : Int) * (1195729306266186824216081522421115585040796965760821587454879760612194909531 : Int) = (7438655984528522110212993101470342006987260180712345633305008634492993 : Int) * 4772508707734028401461841 * 1753816631135578680737424288365188570948344991414637 := rfl
  have hBridge23 : ((q11EdgeS001G020082P06LogY ^ 2) * q11EdgeS001G020082P06LogH3) = N3.frac (7438655984528522110212993101470342006987260180712345633305008634492993) (1195729306266186824216081522421115585040796965760821587454879760612194909531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1195729306266186824216081522421115585040796965760821587454879760612194909531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5978646531330934121080407612105577925203984828804107937274398803060974547655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1195729306266186824216081522421115585040796965760821587454879760612194909531 + (7438655984528522110212993101470342006987260180712345633305008634492993 : Int) * 5) * (5978646531330934121080407612105577925203984828804107937274398803060974547655 : Int) = (1195766499546109466826632587386622936750831902061725149183046285655367374496 : Int) * 5 * 1195729306266186824216081522421115585040796965760821587454879760612194909531 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G020082P06LogY ^ 2) * q11EdgeS001G020082P06LogH3)) = N3.frac (1195766499546109466826632587386622936750831902061725149183046285655367374496) (5978646531330934121080407612105577925203984828804107937274398803060974547655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5978646531330934121080407612105577925203984828804107937274398803060974547655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5978646531330934121080407612105577925203984828804107937274398803060974547655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1195766499546109466826632587386622936750831902061725149183046285655367374496 : Int) * 5978646531330934121080407612105577925203984828804107937274398803060974547655 = (1195766499546109466826632587386622936750831902061725149183046285655367374496 : Int) * 5978646531330934121080407612105577925203984828804107937274398803060974547655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G020082P06LogY ^ 2) * q11EdgeS001G020082P06LogH3)) = q11EdgeS001G020082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082P06LogY ^ 2) 2 3 q11EdgeS001G020082P06LogH3 q11EdgeS001G020082P06LogH2 q11EdgeS001G020082P06LogH3_exact hBridge32
theorem q11EdgeS001G020082P06LogH1_exact : hsum (q11EdgeS001G020082P06LogY ^ 2) 1 5 = q11EdgeS001G020082P06LogH1 := by
  have hBridge1 : q11EdgeS001G020082P06LogY = N3.frac (-14416035081) (2184607220471) := rfl
  have hInt2 : (2184607220471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2184607220471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4772508707734028401461841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14416035081 : Int) * (-14416035081 : Int) * (4772508707734028401461841 : Int) = (207822067456622676561 : Int) * 2184607220471 * 2184607220471 := rfl
  have hBridge6 : (q11EdgeS001G020082P06LogY * q11EdgeS001G020082P06LogY) = N3.frac (207822067456622676561) (4772508707734028401461841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P06LogY ^ 2) = (q11EdgeS001G020082P06LogY * q11EdgeS001G020082P06LogY) := pow_two q11EdgeS001G020082P06LogY
  have hBridge8 : (q11EdgeS001G020082P06LogY ^ 2) = N3.frac (207822067456622676561) (4772508707734028401461841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P06LogH1 = N3.frac (28533888151239120870990170346326361959812623064094426470353205531324416527639455477507751852023697623) (85599427893722183242793590929877053565976983458493020975838049353642597638284341807219144487155598565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082P06LogH2 = N3.frac (1195766499546109466826632587386622936750831902061725149183046285655367374496) (5978646531330934121080407612105577925203984828804107937274398803060974547655) := rfl
  have hInt19 : (4772508707734028401461841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5978646531330934121080407612105577925203984828804107937274398803060974547655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28533142631240727747597863643292351188658994486164340325279349784547532546094780602406381495718532855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (207822067456622676561 : Int) * (1195766499546109466826632587386622936750831902061725149183046285655367374496 : Int) * (28533142631240727747597863643292351188658994486164340325279349784547532546094780602406381495718532855 : Int) = (248506666131041130768901011336923717876192643362048357951915592294660514891625033790118768388256 : Int) * 4772508707734028401461841 * 5978646531330934121080407612105577925203984828804107937274398803060974547655 := rfl
  have hBridge23 : ((q11EdgeS001G020082P06LogY ^ 2) * q11EdgeS001G020082P06LogH2) = N3.frac (248506666131041130768901011336923717876192643362048357951915592294660514891625033790118768388256) (28533142631240727747597863643292351188658994486164340325279349784547532546094780602406381495718532855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28533142631240727747597863643292351188658994486164340325279349784547532546094780602406381495718532855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (85599427893722183242793590929877053565976983458493020975838049353642597638284341807219144487155598565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 28533142631240727747597863643292351188658994486164340325279349784547532546094780602406381495718532855 + (248506666131041130768901011336923717876192643362048357951915592294660514891625033790118768388256 : Int) * 3) * (85599427893722183242793590929877053565976983458493020975838049353642597638284341807219144487155598565 : Int) = (28533888151239120870990170346326361959812623064094426470353205531324416527639455477507751852023697623 : Int) * 3 * 28533142631240727747597863643292351188658994486164340325279349784547532546094780602406381495718532855 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G020082P06LogY ^ 2) * q11EdgeS001G020082P06LogH2)) = N3.frac (28533888151239120870990170346326361959812623064094426470353205531324416527639455477507751852023697623) (85599427893722183242793590929877053565976983458493020975838049353642597638284341807219144487155598565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (85599427893722183242793590929877053565976983458493020975838049353642597638284341807219144487155598565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (85599427893722183242793590929877053565976983458493020975838049353642597638284341807219144487155598565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28533888151239120870990170346326361959812623064094426470353205531324416527639455477507751852023697623 : Int) * 85599427893722183242793590929877053565976983458493020975838049353642597638284341807219144487155598565 = (28533888151239120870990170346326361959812623064094426470353205531324416527639455477507751852023697623 : Int) * 85599427893722183242793590929877053565976983458493020975838049353642597638284341807219144487155598565 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G020082P06LogY ^ 2) * q11EdgeS001G020082P06LogH2)) = q11EdgeS001G020082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082P06LogY ^ 2) 1 4 q11EdgeS001G020082P06LogH2 q11EdgeS001G020082P06LogH1 q11EdgeS001G020082P06LogH2_exact hBridge32
theorem q11EdgeS001G020082P06LogH0_exact : hsum (q11EdgeS001G020082P06LogY ^ 2) 0 6 = q11EdgeS001G020082P06LogH0 := by
  have hBridge1 : q11EdgeS001G020082P06LogY = N3.frac (-14416035081) (2184607220471) := rfl
  have hInt2 : (2184607220471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2184607220471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4772508707734028401461841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14416035081 : Int) * (-14416035081 : Int) * (4772508707734028401461841 : Int) = (207822067456622676561 : Int) * 2184607220471 * 2184607220471 := rfl
  have hBridge6 : (q11EdgeS001G020082P06LogY * q11EdgeS001G020082P06LogY) = N3.frac (207822067456622676561) (4772508707734028401461841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P06LogY ^ 2) = (q11EdgeS001G020082P06LogY * q11EdgeS001G020082P06LogY) := pow_two q11EdgeS001G020082P06LogY
  have hBridge8 : (q11EdgeS001G020082P06LogY ^ 2) = N3.frac (207822067456622676561) (4772508707734028401461841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G020082P06LogH0 = N3.frac (136176648323822789310416636075771561839010761135837764161126664850542296086480046779213172581596093409766394376437095918457556) (136174671666613400462719641732811928579157114700507899057575395078720919232441679279389788419331513801447297138985757787286055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G020082P06LogH1 = N3.frac (28533888151239120870990170346326361959812623064094426470353205531324416527639455477507751852023697623) (85599427893722183242793590929877053565976983458493020975838049353642597638284341807219144487155598565) := rfl
  have hInt19 : (4772508707734028401461841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (85599427893722183242793590929877053565976983458493020975838049353642597638284341807219144487155598565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (136174671666613400462719641732811928579157114700507899057575395078720919232441679279389788419331513801447297138985757787286055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (207822067456622676561 : Int) * (28533888151239120870990170346326361959812623064094426470353205531324416527639455477507751852023697623 : Int) * (136174671666613400462719641732811928579157114700507899057575395078720919232441679279389788419331513801447297138985757787286055 : Int) = (1976657209388847696994342959633259853646435329865103551269771821376854038367499823384162264579608319097237451338131171501 : Int) * 4772508707734028401461841 * 85599427893722183242793590929877053565976983458493020975838049353642597638284341807219144487155598565 := rfl
  have hBridge23 : ((q11EdgeS001G020082P06LogY ^ 2) * q11EdgeS001G020082P06LogH1) = N3.frac (1976657209388847696994342959633259853646435329865103551269771821376854038367499823384162264579608319097237451338131171501) (136174671666613400462719641732811928579157114700507899057575395078720919232441679279389788419331513801447297138985757787286055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (136174671666613400462719641732811928579157114700507899057575395078720919232441679279389788419331513801447297138985757787286055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (136174671666613400462719641732811928579157114700507899057575395078720919232441679279389788419331513801447297138985757787286055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 136174671666613400462719641732811928579157114700507899057575395078720919232441679279389788419331513801447297138985757787286055 + (1976657209388847696994342959633259853646435329865103551269771821376854038367499823384162264579608319097237451338131171501 : Int) * 1) * (136174671666613400462719641732811928579157114700507899057575395078720919232441679279389788419331513801447297138985757787286055 : Int) = (136176648323822789310416636075771561839010761135837764161126664850542296086480046779213172581596093409766394376437095918457556 : Int) * 1 * 136174671666613400462719641732811928579157114700507899057575395078720919232441679279389788419331513801447297138985757787286055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G020082P06LogY ^ 2) * q11EdgeS001G020082P06LogH1)) = N3.frac (136176648323822789310416636075771561839010761135837764161126664850542296086480046779213172581596093409766394376437095918457556) (136174671666613400462719641732811928579157114700507899057575395078720919232441679279389788419331513801447297138985757787286055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (136174671666613400462719641732811928579157114700507899057575395078720919232441679279389788419331513801447297138985757787286055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (136174671666613400462719641732811928579157114700507899057575395078720919232441679279389788419331513801447297138985757787286055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (136176648323822789310416636075771561839010761135837764161126664850542296086480046779213172581596093409766394376437095918457556 : Int) * 136174671666613400462719641732811928579157114700507899057575395078720919232441679279389788419331513801447297138985757787286055 = (136176648323822789310416636075771561839010761135837764161126664850542296086480046779213172581596093409766394376437095918457556 : Int) * 136174671666613400462719641732811928579157114700507899057575395078720919232441679279389788419331513801447297138985757787286055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G020082P06LogY ^ 2) * q11EdgeS001G020082P06LogH1)) = q11EdgeS001G020082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G020082P06LogY ^ 2) 0 5 q11EdgeS001G020082P06LogH1 q11EdgeS001G020082P06LogH0 q11EdgeS001G020082P06LogH1_exact hBridge32
theorem q11EdgeS001G020082P06LogP0_exact : (q11EdgeS001G020082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G020082P06LogP0 := by
  have hBridge1 : q11EdgeS001G020082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G020082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G020082P06LogP1_exact : (q11EdgeS001G020082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G020082P06LogP1 := by
  have hBridge1 : q11EdgeS001G020082P06LogP1 = N3.frac (207822067456622676561) (4772508707734028401461841) := rfl
  have hBridge2 : q11EdgeS001G020082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G020082P06LogY = N3.frac (-14416035081) (2184607220471) := rfl
  have hInt4 : (2184607220471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2184607220471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4772508707734028401461841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14416035081 : Int) * (-14416035081 : Int) * (4772508707734028401461841 : Int) = (207822067456622676561 : Int) * 2184607220471 * 2184607220471 := rfl
  have hBridge8 : (q11EdgeS001G020082P06LogY * q11EdgeS001G020082P06LogY) = N3.frac (207822067456622676561) (4772508707734028401461841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P06LogY ^ 2) = (q11EdgeS001G020082P06LogY * q11EdgeS001G020082P06LogY) := pow_two q11EdgeS001G020082P06LogY
  have hBridge10 : (q11EdgeS001G020082P06LogY ^ 2) = N3.frac (207822067456622676561) (4772508707734028401461841) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4772508707734028401461841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4772508707734028401461841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (207822067456622676561 : Int) * (4772508707734028401461841 : Int) = (207822067456622676561 : Int) * 1 * 4772508707734028401461841 := rfl
  have hBridge15 : (q11EdgeS001G020082P06LogP0 * (q11EdgeS001G020082P06LogY ^ 2)) = N3.frac (207822067456622676561) (4772508707734028401461841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4772508707734028401461841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4772508707734028401461841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (207822067456622676561 : Int) * 4772508707734028401461841 = (207822067456622676561 : Int) * 4772508707734028401461841 := rfl
  have hBridge19 : (q11EdgeS001G020082P06LogP0 * (q11EdgeS001G020082P06LogY ^ 2)) = q11EdgeS001G020082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P06LogY ^ 2) 0 q11EdgeS001G020082P06LogP0 q11EdgeS001G020082P06LogP1 q11EdgeS001G020082P06LogP0_exact hBridge19
theorem q11EdgeS001G020082P06LogP2_exact : (q11EdgeS001G020082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G020082P06LogP2 := by
  have hBridge1 : q11EdgeS001G020082P06LogP2 = N3.frac (43190011721945026172463211923731618786721) (22776839365397125723862653095651799622705779109281) := rfl
  have hBridge2 : q11EdgeS001G020082P06LogP1 = N3.frac (207822067456622676561) (4772508707734028401461841) := rfl
  have hBridge3 : q11EdgeS001G020082P06LogY = N3.frac (-14416035081) (2184607220471) := rfl
  have hInt4 : (2184607220471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2184607220471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4772508707734028401461841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14416035081 : Int) * (-14416035081 : Int) * (4772508707734028401461841 : Int) = (207822067456622676561 : Int) * 2184607220471 * 2184607220471 := rfl
  have hBridge8 : (q11EdgeS001G020082P06LogY * q11EdgeS001G020082P06LogY) = N3.frac (207822067456622676561) (4772508707734028401461841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P06LogY ^ 2) = (q11EdgeS001G020082P06LogY * q11EdgeS001G020082P06LogY) := pow_two q11EdgeS001G020082P06LogY
  have hBridge10 : (q11EdgeS001G020082P06LogY ^ 2) = N3.frac (207822067456622676561) (4772508707734028401461841) := hBridge9.trans hBridge8
  have hInt11 : (4772508707734028401461841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4772508707734028401461841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22776839365397125723862653095651799622705779109281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (207822067456622676561 : Int) * (207822067456622676561 : Int) * (22776839365397125723862653095651799622705779109281 : Int) = (43190011721945026172463211923731618786721 : Int) * 4772508707734028401461841 * 4772508707734028401461841 := rfl
  have hBridge15 : (q11EdgeS001G020082P06LogP1 * (q11EdgeS001G020082P06LogY ^ 2)) = N3.frac (43190011721945026172463211923731618786721) (22776839365397125723862653095651799622705779109281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22776839365397125723862653095651799622705779109281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22776839365397125723862653095651799622705779109281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43190011721945026172463211923731618786721 : Int) * 22776839365397125723862653095651799622705779109281 = (43190011721945026172463211923731618786721 : Int) * 22776839365397125723862653095651799622705779109281 := rfl
  have hBridge19 : (q11EdgeS001G020082P06LogP1 * (q11EdgeS001G020082P06LogY ^ 2)) = q11EdgeS001G020082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P06LogY ^ 2) 1 q11EdgeS001G020082P06LogP1 q11EdgeS001G020082P06LogP2 q11EdgeS001G020082P06LogP1_exact hBridge19
theorem q11EdgeS001G020082P06LogP3_exact : (q11EdgeS001G020082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G020082P06LogP3 := by
  have hBridge1 : q11EdgeS001G020082P06LogP3 = N3.frac (8975837529530383352705905535220300392433691937724854424746481) (108702664206016984019643774765555962276436087796438326132261796419290446321) := rfl
  have hBridge2 : q11EdgeS001G020082P06LogP2 = N3.frac (43190011721945026172463211923731618786721) (22776839365397125723862653095651799622705779109281) := rfl
  have hBridge3 : q11EdgeS001G020082P06LogY = N3.frac (-14416035081) (2184607220471) := rfl
  have hInt4 : (2184607220471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2184607220471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4772508707734028401461841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14416035081 : Int) * (-14416035081 : Int) * (4772508707734028401461841 : Int) = (207822067456622676561 : Int) * 2184607220471 * 2184607220471 := rfl
  have hBridge8 : (q11EdgeS001G020082P06LogY * q11EdgeS001G020082P06LogY) = N3.frac (207822067456622676561) (4772508707734028401461841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P06LogY ^ 2) = (q11EdgeS001G020082P06LogY * q11EdgeS001G020082P06LogY) := pow_two q11EdgeS001G020082P06LogY
  have hBridge10 : (q11EdgeS001G020082P06LogY ^ 2) = N3.frac (207822067456622676561) (4772508707734028401461841) := hBridge9.trans hBridge8
  have hInt11 : (22776839365397125723862653095651799622705779109281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4772508707734028401461841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (108702664206016984019643774765555962276436087796438326132261796419290446321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43190011721945026172463211923731618786721 : Int) * (207822067456622676561 : Int) * (108702664206016984019643774765555962276436087796438326132261796419290446321 : Int) = (8975837529530383352705905535220300392433691937724854424746481 : Int) * 22776839365397125723862653095651799622705779109281 * 4772508707734028401461841 := rfl
  have hBridge15 : (q11EdgeS001G020082P06LogP2 * (q11EdgeS001G020082P06LogY ^ 2)) = N3.frac (8975837529530383352705905535220300392433691937724854424746481) (108702664206016984019643774765555962276436087796438326132261796419290446321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (108702664206016984019643774765555962276436087796438326132261796419290446321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (108702664206016984019643774765555962276436087796438326132261796419290446321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8975837529530383352705905535220300392433691937724854424746481 : Int) * 108702664206016984019643774765555962276436087796438326132261796419290446321 = (8975837529530383352705905535220300392433691937724854424746481 : Int) * 108702664206016984019643774765555962276436087796438326132261796419290446321 := rfl
  have hBridge19 : (q11EdgeS001G020082P06LogP2 * (q11EdgeS001G020082P06LogY ^ 2)) = q11EdgeS001G020082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P06LogY ^ 2) 2 q11EdgeS001G020082P06LogP2 q11EdgeS001G020082P06LogP3 q11EdgeS001G020082P06LogP2_exact hBridge19
theorem q11EdgeS001G020082P06LogP4_exact : (q11EdgeS001G020082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G020082P06LogP4 := by
  have hBridge1 : q11EdgeS001G020082P06LogP4 = N3.frac (1865377112541748764772568855321191615279999838914725609143759188598049108085931841) (518784411477104140865415702605315476157436263384806187732351814264500591747177829134661481740336961) := rfl
  have hBridge2 : q11EdgeS001G020082P06LogP3 = N3.frac (8975837529530383352705905535220300392433691937724854424746481) (108702664206016984019643774765555962276436087796438326132261796419290446321) := rfl
  have hBridge3 : q11EdgeS001G020082P06LogY = N3.frac (-14416035081) (2184607220471) := rfl
  have hInt4 : (2184607220471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2184607220471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4772508707734028401461841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14416035081 : Int) * (-14416035081 : Int) * (4772508707734028401461841 : Int) = (207822067456622676561 : Int) * 2184607220471 * 2184607220471 := rfl
  have hBridge8 : (q11EdgeS001G020082P06LogY * q11EdgeS001G020082P06LogY) = N3.frac (207822067456622676561) (4772508707734028401461841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P06LogY ^ 2) = (q11EdgeS001G020082P06LogY * q11EdgeS001G020082P06LogY) := pow_two q11EdgeS001G020082P06LogY
  have hBridge10 : (q11EdgeS001G020082P06LogY ^ 2) = N3.frac (207822067456622676561) (4772508707734028401461841) := hBridge9.trans hBridge8
  have hInt11 : (108702664206016984019643774765555962276436087796438326132261796419290446321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4772508707734028401461841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (518784411477104140865415702605315476157436263384806187732351814264500591747177829134661481740336961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8975837529530383352705905535220300392433691937724854424746481 : Int) * (207822067456622676561 : Int) * (518784411477104140865415702605315476157436263384806187732351814264500591747177829134661481740336961 : Int) = (1865377112541748764772568855321191615279999838914725609143759188598049108085931841 : Int) * 108702664206016984019643774765555962276436087796438326132261796419290446321 * 4772508707734028401461841 := rfl
  have hBridge15 : (q11EdgeS001G020082P06LogP3 * (q11EdgeS001G020082P06LogY ^ 2)) = N3.frac (1865377112541748764772568855321191615279999838914725609143759188598049108085931841) (518784411477104140865415702605315476157436263384806187732351814264500591747177829134661481740336961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (518784411477104140865415702605315476157436263384806187732351814264500591747177829134661481740336961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (518784411477104140865415702605315476157436263384806187732351814264500591747177829134661481740336961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1865377112541748764772568855321191615279999838914725609143759188598049108085931841 : Int) * 518784411477104140865415702605315476157436263384806187732351814264500591747177829134661481740336961 = (1865377112541748764772568855321191615279999838914725609143759188598049108085931841 : Int) * 518784411477104140865415702605315476157436263384806187732351814264500591747177829134661481740336961 := rfl
  have hBridge19 : (q11EdgeS001G020082P06LogP3 * (q11EdgeS001G020082P06LogY ^ 2)) = q11EdgeS001G020082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P06LogY ^ 2) 3 q11EdgeS001G020082P06LogP3 q11EdgeS001G020082P06LogP4 q11EdgeS001G020082P06LogP3_exact hBridge19
theorem q11EdgeS001G020082P06LogP5_exact : (q11EdgeS001G020082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G020082P06LogP5 := by
  have hBridge1 : q11EdgeS001G020082P06LogP5 = N3.frac (387666528114691342014175087238739969538988832996029824726980987808803853936803545734852331827234278801) (2475903121211152735685811667869307792348311176372870891955916274158562167862575986897996153078754796389950857072468323405201) := rfl
  have hBridge2 : q11EdgeS001G020082P06LogP4 = N3.frac (1865377112541748764772568855321191615279999838914725609143759188598049108085931841) (518784411477104140865415702605315476157436263384806187732351814264500591747177829134661481740336961) := rfl
  have hBridge3 : q11EdgeS001G020082P06LogY = N3.frac (-14416035081) (2184607220471) := rfl
  have hInt4 : (2184607220471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2184607220471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4772508707734028401461841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14416035081 : Int) * (-14416035081 : Int) * (4772508707734028401461841 : Int) = (207822067456622676561 : Int) * 2184607220471 * 2184607220471 := rfl
  have hBridge8 : (q11EdgeS001G020082P06LogY * q11EdgeS001G020082P06LogY) = N3.frac (207822067456622676561) (4772508707734028401461841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P06LogY ^ 2) = (q11EdgeS001G020082P06LogY * q11EdgeS001G020082P06LogY) := pow_two q11EdgeS001G020082P06LogY
  have hBridge10 : (q11EdgeS001G020082P06LogY ^ 2) = N3.frac (207822067456622676561) (4772508707734028401461841) := hBridge9.trans hBridge8
  have hInt11 : (518784411477104140865415702605315476157436263384806187732351814264500591747177829134661481740336961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4772508707734028401461841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2475903121211152735685811667869307792348311176372870891955916274158562167862575986897996153078754796389950857072468323405201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1865377112541748764772568855321191615279999838914725609143759188598049108085931841 : Int) * (207822067456622676561 : Int) * (2475903121211152735685811667869307792348311176372870891955916274158562167862575986897996153078754796389950857072468323405201 : Int) = (387666528114691342014175087238739969538988832996029824726980987808803853936803545734852331827234278801 : Int) * 518784411477104140865415702605315476157436263384806187732351814264500591747177829134661481740336961 * 4772508707734028401461841 := rfl
  have hBridge15 : (q11EdgeS001G020082P06LogP4 * (q11EdgeS001G020082P06LogY ^ 2)) = N3.frac (387666528114691342014175087238739969538988832996029824726980987808803853936803545734852331827234278801) (2475903121211152735685811667869307792348311176372870891955916274158562167862575986897996153078754796389950857072468323405201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2475903121211152735685811667869307792348311176372870891955916274158562167862575986897996153078754796389950857072468323405201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2475903121211152735685811667869307792348311176372870891955916274158562167862575986897996153078754796389950857072468323405201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (387666528114691342014175087238739969538988832996029824726980987808803853936803545734852331827234278801 : Int) * 2475903121211152735685811667869307792348311176372870891955916274158562167862575986897996153078754796389950857072468323405201 = (387666528114691342014175087238739969538988832996029824726980987808803853936803545734852331827234278801 : Int) * 2475903121211152735685811667869307792348311176372870891955916274158562167862575986897996153078754796389950857072468323405201 := rfl
  have hBridge19 : (q11EdgeS001G020082P06LogP4 * (q11EdgeS001G020082P06LogY ^ 2)) = q11EdgeS001G020082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P06LogY ^ 2) 4 q11EdgeS001G020082P06LogP4 q11EdgeS001G020082P06LogP5 q11EdgeS001G020082P06LogP4_exact hBridge19
theorem q11EdgeS001G020082P06LogP6_exact : (q11EdgeS001G020082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G020082P06LogP6 := by
  have hBridge1 : q11EdgeS001G020082P06LogP6 = N3.frac (80565659356526095445230327706745964082548816063137411136545870809545177448928326552021377538389162094721945887121121883361) (11816269205486086026804411000613975544600385088279638878415810461193805095547238813428729310992415145202559684279708997438028419918583408063382435041) := rfl
  have hBridge2 : q11EdgeS001G020082P06LogP5 = N3.frac (387666528114691342014175087238739969538988832996029824726980987808803853936803545734852331827234278801) (2475903121211152735685811667869307792348311176372870891955916274158562167862575986897996153078754796389950857072468323405201) := rfl
  have hBridge3 : q11EdgeS001G020082P06LogY = N3.frac (-14416035081) (2184607220471) := rfl
  have hInt4 : (2184607220471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2184607220471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4772508707734028401461841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14416035081 : Int) * (-14416035081 : Int) * (4772508707734028401461841 : Int) = (207822067456622676561 : Int) * 2184607220471 * 2184607220471 := rfl
  have hBridge8 : (q11EdgeS001G020082P06LogY * q11EdgeS001G020082P06LogY) = N3.frac (207822067456622676561) (4772508707734028401461841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P06LogY ^ 2) = (q11EdgeS001G020082P06LogY * q11EdgeS001G020082P06LogY) := pow_two q11EdgeS001G020082P06LogY
  have hBridge10 : (q11EdgeS001G020082P06LogY ^ 2) = N3.frac (207822067456622676561) (4772508707734028401461841) := hBridge9.trans hBridge8
  have hInt11 : (2475903121211152735685811667869307792348311176372870891955916274158562167862575986897996153078754796389950857072468323405201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4772508707734028401461841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11816269205486086026804411000613975544600385088279638878415810461193805095547238813428729310992415145202559684279708997438028419918583408063382435041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (387666528114691342014175087238739969538988832996029824726980987808803853936803545734852331827234278801 : Int) * (207822067456622676561 : Int) * (11816269205486086026804411000613975544600385088279638878415810461193805095547238813428729310992415145202559684279708997438028419918583408063382435041 : Int) = (80565659356526095445230327706745964082548816063137411136545870809545177448928326552021377538389162094721945887121121883361 : Int) * 2475903121211152735685811667869307792348311176372870891955916274158562167862575986897996153078754796389950857072468323405201 * 4772508707734028401461841 := rfl
  have hBridge15 : (q11EdgeS001G020082P06LogP5 * (q11EdgeS001G020082P06LogY ^ 2)) = N3.frac (80565659356526095445230327706745964082548816063137411136545870809545177448928326552021377538389162094721945887121121883361) (11816269205486086026804411000613975544600385088279638878415810461193805095547238813428729310992415145202559684279708997438028419918583408063382435041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11816269205486086026804411000613975544600385088279638878415810461193805095547238813428729310992415145202559684279708997438028419918583408063382435041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11816269205486086026804411000613975544600385088279638878415810461193805095547238813428729310992415145202559684279708997438028419918583408063382435041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80565659356526095445230327706745964082548816063137411136545870809545177448928326552021377538389162094721945887121121883361 : Int) * 11816269205486086026804411000613975544600385088279638878415810461193805095547238813428729310992415145202559684279708997438028419918583408063382435041 = (80565659356526095445230327706745964082548816063137411136545870809545177448928326552021377538389162094721945887121121883361 : Int) * 11816269205486086026804411000613975544600385088279638878415810461193805095547238813428729310992415145202559684279708997438028419918583408063382435041 := rfl
  have hBridge19 : (q11EdgeS001G020082P06LogP5 * (q11EdgeS001G020082P06LogY ^ 2)) = q11EdgeS001G020082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P06LogY ^ 2) 5 q11EdgeS001G020082P06LogP5 q11EdgeS001G020082P06LogP6 q11EdgeS001G020082P06LogP5_exact hBridge19
def q11EdgeS001G020082P06LogPositive : QI := ⟨((747612008891 : Rat) / 1099511627776), ((747612008893 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G020082P06LogPositive_exact : logPos q11EdgeS001G020082P06LogArgument q11EdgeS001G020082P06LogK = q11EdgeS001G020082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G020082P06LogArgument q11EdgeS001G020082P06LogK q11EdgeS001G020082P06LogDown q11EdgeS001G020082P06LogUp q11EdgeS001G020082P06LogY q11EdgeS001G020082P06LogH0 q11EdgeS001G020082P06LogP6 q11EdgeS001G020082P06LogPositive
    q11EdgeS001G020082P06LogDown_exact q11EdgeS001G020082P06LogUp_exact q11EdgeS001G020082P06LogY_exact q11EdgeS001G020082P06LogH0_exact q11EdgeS001G020082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P06LogDown = N3.frac (1085095592695) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G020082P06LogUp = N3.frac (135636949087) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G020082P06LogY = N3.frac (-14416035081) (2184607220471) := rfl
  have hBridge7 : q11EdgeS001G020082P06LogH0 = N3.frac (136176648323822789310416636075771561839010761135837764161126664850542296086480046779213172581596093409766394376437095918457556) (136174671666613400462719641732811928579157114700507899057575395078720919232441679279389788419331513801447297138985757787286055) := rfl
  have hBridge8 : q11EdgeS001G020082P06LogP6 = N3.frac (80565659356526095445230327706745964082548816063137411136545870809545177448928326552021377538389162094721945887121121883361) (11816269205486086026804411000613975544600385088279638878415810461193805095547238813428729310992415145202559684279708997438028419918583408063382435041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1085095592695 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1085095592694 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G020082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2184607220471 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2184607220470 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-14416035081 : Int) * 1 < (0 : Int) * 2184607220471 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14416035080 rfl
  have hBridge16 : q11EdgeS001G020082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G020082P06LogY) = N3.frac (14416035081) (2184607220471) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-14416035081) (2184607220471))
  have hInt18 : (2184607220471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (136174671666613400462719641732811928579157114700507899057575395078720919232441679279389788419331513801447297138985757787286055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (297488170968151337954583581783255201332305392649880694972149624239444199602306503741159359915736602969676554779795306891738631876128831905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-14416035081 : Int) * (136176648323822789310416636075771561839010761135837764161126664850542296086480046779213172581596093409766394376437095918457556 : Int) * (297488170968151337954583581783255201332305392649880694972149624239444199602306503741159359915736602969676554779795306891738631876128831905 : Int) = (-1963127339449229178726238024394333009613340006870748614471406536969947362256985364175658157513596617567745249345598294550246042705522036 : Int) * 2184607220471 * 136174671666613400462719641732811928579157114700507899057575395078720919232441679279389788419331513801447297138985757787286055 := rfl
  have hBridge22 : (q11EdgeS001G020082P06LogY * q11EdgeS001G020082P06LogH0) = N3.frac (-1963127339449229178726238024394333009613340006870748614471406536969947362256985364175658157513596617567745249345598294550246042705522036) (297488170968151337954583581783255201332305392649880694972149624239444199602306503741159359915736602969676554779795306891738631876128831905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (297488170968151337954583581783255201332305392649880694972149624239444199602306503741159359915736602969676554779795306891738631876128831905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (297488170968151337954583581783255201332305392649880694972149624239444199602306503741159359915736602969676554779795306891738631876128831905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1963127339449229178726238024394333009613340006870748614471406536969947362256985364175658157513596617567745249345598294550246042705522036 : Int) * (297488170968151337954583581783255201332305392649880694972149624239444199602306503741159359915736602969676554779795306891738631876128831905 : Int) = (-3926254678898458357452476048788666019226680013741497228942813073939894724513970728351316315027193235135490498691196589100492085411044072 : Int) * 1 * 297488170968151337954583581783255201332305392649880694972149624239444199602306503741159359915736602969676554779795306891738631876128831905 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G020082P06LogY * q11EdgeS001G020082P06LogH0)) = N3.frac (-3926254678898458357452476048788666019226680013741497228942813073939894724513970728351316315027193235135490498691196589100492085411044072) (297488170968151337954583581783255201332305392649880694972149624239444199602306503741159359915736602969676554779795306891738631876128831905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2184607220471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11816269205486086026804411000613975544600385088279638878415810461193805095547238813428729310992415145202559684279708997438028419918583408063382435041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25813907025334029939481976318413592988926615760142817849359591607409363158227569962883384489344586996924287782148778386597821326512640511209124270409602722924311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14416035081 : Int) * (80565659356526095445230327706745964082548816063137411136545870809545177448928326552021377538389162094721945887121121883361 : Int) * (25813907025334029939481976318413592988926615760142817849359591607409363158227569962883384489344586996924287782148778386597821326512640511209124270409602722924311 : Int) = (1161437371607576078230394718345576098569189712261205229867965354756097147758120841428563950055363584987707016849321759166608966187241 : Int) * 2184607220471 * 11816269205486086026804411000613975544600385088279638878415810461193805095547238813428729310992415145202559684279708997438028419918583408063382435041 := rfl
  have hBridge32 : ((-q11EdgeS001G020082P06LogY) * q11EdgeS001G020082P06LogP6) = N3.frac (1161437371607576078230394718345576098569189712261205229867965354756097147758120841428563950055363584987707016849321759166608966187241) (25813907025334029939481976318413592988926615760142817849359591607409363158227569962883384489344586996924287782148778386597821326512640511209124270409602722924311) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2184607220471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2184607220471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4772508707734028401461841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-14416035081 : Int) * (-14416035081 : Int) * (4772508707734028401461841 : Int) = (207822067456622676561 : Int) * 2184607220471 * 2184607220471 := rfl
  have hBridge37 : (q11EdgeS001G020082P06LogY * q11EdgeS001G020082P06LogY) = N3.frac (207822067456622676561) (4772508707734028401461841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G020082P06LogY ^ 2) = (q11EdgeS001G020082P06LogY * q11EdgeS001G020082P06LogY) := pow_two q11EdgeS001G020082P06LogY
  have hBridge39 : (q11EdgeS001G020082P06LogY ^ 2) = N3.frac (207822067456622676561) (4772508707734028401461841) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4772508707734028401461841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4772508707734028401461841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4772508707734028401461841 - (207822067456622676561 : Int) * 1) * (4772508707734028401461841 : Int) = (4772300885666571778785280 : Int) * 1 * 4772508707734028401461841 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G020082P06LogY ^ 2)) = N3.frac (4772300885666571778785280) (4772508707734028401461841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (25813907025334029939481976318413592988926615760142817849359591607409363158227569962883384489344586996924287782148778386597821326512640511209124270409602722924311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4772508707734028401461841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (25812782941575221022262062668400622173215680540288646448724665221561395515077306375066140080278378424678420914821366254232746058536333942384562181903007749242880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4772300885666571778785280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1161437371607576078230394718345576098569189712261205229867965354756097147758120841428563950055363584987707016849321759166608966187241 : Int) * 4772508707734028401461841 * (25812782941575221022262062668400622173215680540288646448724665221561395515077306375066140080278378424678420914821366254232746058536333942384562181903007749242880 : Int) = (1161437371607576078230394718345576098569189712261205229867965354756097147758120841428563950055363584987707016849321759166608966187241 : Int) * 25813907025334029939481976318413592988926615760142817849359591607409363158227569962883384489344586996924287782148778386597821326512640511209124270409602722924311 * (4772300885666571778785280 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G020082P06LogY) * q11EdgeS001G020082P06LogP6) / ((1 : Rat) - (q11EdgeS001G020082P06LogY ^ 2))) = N3.frac (1161437371607576078230394718345576098569189712261205229867965354756097147758120841428563950055363584987707016849321759166608966187241) (25812782941575221022262062668400622173215680540288646448724665221561395515077306375066140080278378424678420914821366254232746058536333942384562181903007749242880) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (25812782941575221022262062668400622173215680540288646448724665221561395515077306375066140080278378424678420914821366254232746058536333942384562181903007749242880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12906391470787610511131031334200311086607840270144323224362332610780697757538653187533070040139189212339210457410683127116373029268166971192281090951503874621440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1161437371607576078230394718345576098569189712261205229867965354756097147758120841428563950055363584987707016849321759166608966187241 : Int) * (12906391470787610511131031334200311086607840270144323224362332610780697757538653187533070040139189212339210457410683127116373029268166971192281090951503874621440 : Int) = (1161437371607576078230394718345576098569189712261205229867965354756097147758120841428563950055363584987707016849321759166608966187241 : Int) * 1 * 25812782941575221022262062668400622173215680540288646448724665221561395515077306375066140080278378424678420914821366254232746058536333942384562181903007749242880 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G020082P06LogY) * q11EdgeS001G020082P06LogP6) / ((1 : Rat) - (q11EdgeS001G020082P06LogY ^ 2)))) = N3.frac (1161437371607576078230394718345576098569189712261205229867965354756097147758120841428563950055363584987707016849321759166608966187241) (12906391470787610511131031334200311086607840270144323224362332610780697757538653187533070040139189212339210457410683127116373029268166971192281090951503874621440) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G020082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G020082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G020082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G020082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((135636949087 : Int) * 1099511627776 - (1085095592695 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G020082P06LogUp - q11EdgeS001G020082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1085095592695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1085095592695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1085095592695 : Int) = (1 : Int) * 1099511627776 * (1085095592695 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G020082P06LogUp - q11EdgeS001G020082P06LogDown) / q11EdgeS001G020082P06LogDown) = N3.frac (1) (1085095592695) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (297488170968151337954583581783255201332305392649880694972149624239444199602306503741159359915736602969676554779795306891738631876128831905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12906391470787610511131031334200311086607840270144323224362332610780697757538653187533070040139189212339210457410683127116373029268166971192281090951503874621440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (141970306178663715622441344676203421952686242971587555467985658718587675332925185062863770441531081335731315031517514398280103321949836683115092000466542620835840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3926254678898458357452476048788666019226680013741497228942813073939894724513970728351316315027193235135490498691196589100492085411044072 : Int) * 12906391470787610511131031334200311086607840270144323224362332610780697757538653187533070040139189212339210457410683127116373029268166971192281090951503874621440 - (1161437371607576078230394718345576098569189712261205229867965354756097147758120841428563950055363584987707016849321759166608966187241 : Int) * 297488170968151337954583581783255201332305392649880694972149624239444199602306503741159359915736602969676554779795306891738631876128831905) * (141970306178663715622441344676203421952686242971587555467985658718587675332925185062863770441531081335731315031517514398280103321949836683115092000466542620835840 : Int) = (-1873726868145963420968347166386500278764203689681065233829726681123320529429940232960688864779332218680421294791351360626514964394686635454119916106797098545667 : Int) * 297488170968151337954583581783255201332305392649880694972149624239444199602306503741159359915736602969676554779795306891738631876128831905 * 12906391470787610511131031334200311086607840270144323224362332610780697757538653187533070040139189212339210457410683127116373029268166971192281090951503874621440 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G020082P06LogY * q11EdgeS001G020082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G020082P06LogY) * q11EdgeS001G020082P06LogP6) / ((1 : Rat) - (q11EdgeS001G020082P06LogY ^ 2))))) = N3.frac (-1873726868145963420968347166386500278764203689681065233829726681123320529429940232960688864779332218680421294791351360626514964394686635454119916106797098545667) (141970306178663715622441344676203421952686242971587555467985658718587675332925185062863770441531081335731315031517514398280103321949836683115092000466542620835840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G020082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (141970306178663715622441344676203421952686242971587555467985658718587675332925185062863770441531081335731315031517514398280103321949836683115092000466542620835840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (13539343469492312967533239810581533618229507729681735560225072738512771161358374124800087970879657872746593001510383071735391933627113025962361526533750784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1873726868145963420968347166386500278764203689681065233829726681123320529429940232960688864779332218680421294791351360626514964394686635454119916106797098545667 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 141970306178663715622441344676203421952686242971587555467985658718587675332925185062863770441531081335731315031517514398280103321949836683115092000466542620835840) * (13539343469492312967533239810581533618229507729681735560225072738512771161358374124800087970879657872746593001510383071735391933627113025962361526533750784000000000000000000000 : Int) = (9206065233500192094067277597344468140386641486454084169096274206765748989032826665676020391337636206391787815356759044499408074390714625373038348077453877740875669013151411053 : Int) * 141970306178663715622441344676203421952686242971587555467985658718587675332925185062863770441531081335731315031517514398280103321949836683115092000466542620835840 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G020082P06LogY * q11EdgeS001G020082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G020082P06LogY) * q11EdgeS001G020082P06LogP6) / ((1 : Rat) - (q11EdgeS001G020082P06LogY ^ 2))))) + ((q11EdgeS001G020082P06LogK : Rat) * L2.lo)) = N3.frac (9206065233500192094067277597344468140386641486454084169096274206765748989032826665676020391337636206391787815356759044499408074390714625373038348077453877740875669013151411053) (13539343469492312967533239810581533618229507729681735560225072738512771161358374124800087970879657872746593001510383071735391933627113025962361526533750784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (297488170968151337954583581783255201332305392649880694972149624239444199602306503741159359915736602969676554779795306891738631876128831905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12906391470787610511131031334200311086607840270144323224362332610780697757538653187533070040139189212339210457410683127116373029268166971192281090951503874621440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (28394061235732743124488268935240684390537248594317511093597131743717535066585037012572754088306216267146263006303502879656020664389967336623018400093308524167168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3926254678898458357452476048788666019226680013741497228942813073939894724513970728351316315027193235135490498691196589100492085411044072 : Int) * 12906391470787610511131031334200311086607840270144323224362332610780697757538653187533070040139189212339210457410683127116373029268166971192281090951503874621440 + (1161437371607576078230394718345576098569189712261205229867965354756097147758120841428563950055363584987707016849321759166608966187241 : Int) * 297488170968151337954583581783255201332305392649880694972149624239444199602306503741159359915736602969676554779795306891738631876128831905) * (28394061235732743124488268935240684390537248594317511093597131743717535066585037012572754088306216267146263006303502879656020664389967336623018400093308524167168 : Int) = (-374745373629192684193669428166975620679505993722476286045410502520229371936685035173090212029038993600352556672588891881703218933026452953808242888279968485273 : Int) * 297488170968151337954583581783255201332305392649880694972149624239444199602306503741159359915736602969676554779795306891738631876128831905 * 12906391470787610511131031334200311086607840270144323224362332610780697757538653187533070040139189212339210457410683127116373029268166971192281090951503874621440 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G020082P06LogY * q11EdgeS001G020082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G020082P06LogY) * q11EdgeS001G020082P06LogP6) / ((1 : Rat) - (q11EdgeS001G020082P06LogY ^ 2))))) = N3.frac (-374745373629192684193669428166975620679505993722476286045410502520229371936685035173090212029038993600352556672588891881703218933026452953808242888279968485273) (28394061235732743124488268935240684390537248594317511093597131743717535066585037012572754088306216267146263006303502879656020664389967336623018400093308524167168) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (28394061235732743124488268935240684390537248594317511093597131743717535066585037012572754088306216267146263006303502879656020664389967336623018400093308524167168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1085095592695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (141970306178663715622441344676203421952686242971587555467985658718587675332925185062863770441531081335731315031517514398280103321949836683115092000466542620835840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-374745373629192684193669428166975620679505993722476286045410502520229371936685035173090212029038993600352556672588891881703218933026452953808242888279968485273 : Int) * 1085095592695 + (1 : Int) * 28394061235732743124488268935240684390537248594317511093597131743717535066585037012572754088306216267146263006303502879656020664389967336623018400093308524167168) * (141970306178663715622441344676203421952686242971587555467985658718587675332925185062863770441531081335731315031517514398280103321949836683115092000466542620835840 : Int) = (-1873726868015126739726228315455695509650829429717620747760167253008736310750089960709349669836189543365614863951242977682853546218483859112694953335259029229053 : Int) * 28394061235732743124488268935240684390537248594317511093597131743717535066585037012572754088306216267146263006303502879656020664389967336623018400093308524167168 * 1085095592695 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G020082P06LogY * q11EdgeS001G020082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G020082P06LogY) * q11EdgeS001G020082P06LogP6) / ((1 : Rat) - (q11EdgeS001G020082P06LogY ^ 2))))) + ((q11EdgeS001G020082P06LogUp - q11EdgeS001G020082P06LogDown) / q11EdgeS001G020082P06LogDown)) = N3.frac (-1873726868015126739726228315455695509650829429717620747760167253008736310750089960709349669836189543365614863951242977682853546218483859112694953335259029229053) (141970306178663715622441344676203421952686242971587555467985658718587675332925185062863770441531081335731315031517514398280103321949836683115092000466542620835840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G020082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (141970306178663715622441344676203421952686242971587555467985658718587675332925185062863770441531081335731315031517514398280103321949836683115092000466542620835840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (13539343469492312967533239810581533618229507729681735560225072738512771161358374124800087970879657872746593001510383071735391933627113025962361526533750784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1873726868015126739726228315455695509650829429717620747760167253008736310750089960709349669836189543365614863951242977682853546218483859112694953335259029229053 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 141970306178663715622441344676203421952686242971587555467985658718587675332925185062863770441531081335731315031517514398280103321949836683115092000466542620835840) * (13539343469492312967533239810581533618229507729681735560225072738512771161358374124800087970879657872746593001510383071735391933627113025962361526533750784000000000000000000000 : Int) = (9206065233512669652335260953544635651824612182392160942551154508344859303797596785435573048491344460288278885272686880372000307400789268578652921183598583131780008994275005587 : Int) * 141970306178663715622441344676203421952686242971587555467985658718587675332925185062863770441531081335731315031517514398280103321949836683115092000466542620835840 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G020082P06LogY * q11EdgeS001G020082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G020082P06LogY) * q11EdgeS001G020082P06LogP6) / ((1 : Rat) - (q11EdgeS001G020082P06LogY ^ 2))))) + ((q11EdgeS001G020082P06LogUp - q11EdgeS001G020082P06LogDown) / q11EdgeS001G020082P06LogDown)) + ((q11EdgeS001G020082P06LogK : Rat) * L2.hi)) = N3.frac (9206065233512669652335260953544635651824612182392160942551154508344859303797596785435573048491344460288278885272686880372000307400789268578652921183598583131780008994275005587) (13539343469492312967533239810581533618229507729681735560225072738512771161358374124800087970879657872746593001510383071735391933627113025962361526533750784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (13539343469492312967533239810581533618229507729681735560225072738512771161358374124800087970879657872746593001510383071735391933627113025962361526533750784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (747612008891 : Int) * 13539343469492312967533239810581533618229507729681735560225072738512771161358374124800087970879657872746593001510383071735391933627113025962361526533750784000000000000000000000 ≤ (9206065233500192094067277597344468140386641486454084169096274206765748989032826665676020391337636206391787815356759044499408074390714625373038348077453877740875669013151411053 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5447865816983427906557792753273734295487428795058941791720271652804427248552016246547984651084082826574181726298865859609431719364485911204569701047279824283111518435308208128 rfl
  have hInt115 : (9206065233500192094067277597344468140386641486454084169096274206765748989032826665676020391337636206391787815356759044499408074390714625373038348077453877740875669013151411053 : Int) * 1099511627776 < ((747612008891 : Int)+1) * 13539343469492312967533239810581533618229507729681735560225072738512771161358374124800087970879657872746593001510383071735391933627113025962361526533750784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8091477652508885060975447057307799322742078934622793768504801085708343912806357878252103319795575046172411275211517212125960214262627114757791825486470959716888481564691791871 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G020082P06LogY * q11EdgeS001G020082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G020082P06LogY) * q11EdgeS001G020082P06LogP6) / ((1 : Rat) - (q11EdgeS001G020082P06LogY ^ 2))))) + ((q11EdgeS001G020082P06LogK : Rat) * L2.lo))) = N3.frac (747612008891) 1099511627776 := root129_rdn_cert (747612008891 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (13539343469492312967533239810581533618229507729681735560225072738512771161358374124800087970879657872746593001510383071735391933627113025962361526533750784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((747612008893 : Int)-1) * 13539343469492312967533239810581533618229507729681735560225072738512771161358374124800087970879657872746593001510383071735391933627113025962361526533750784000000000000000000000 < (9206065233512669652335260953544635651824612182392160942551154508344859303797596785435573048491344460288278885272686880372000307400789268578652921183598583131780008994275005587 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5627742749391382139546355527726459022320265545610633911980564339175777002465845914407709956542015851737227014411334249475890944005070823646725626670722277631232057953864384511 rfl
  have hInt119 : (9206065233512669652335260953544635651824612182392160942551154508344859303797596785435573048491344460288278885272686880372000307400789268578652921183598583131780008994275005587 : Int) * 1099511627776 ≤ (747612008893 : Int) * 13539343469492312967533239810581533618229507729681735560225072738512771161358374124800087970879657872746593001510383071735391933627113025962361526533750784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7911600720100930827986884282855074595909242184071101648244508399336994158892528210392378014337642021009365987099048822259500989622042202315635899863028506368767942046135615488 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G020082P06LogY * q11EdgeS001G020082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G020082P06LogY) * q11EdgeS001G020082P06LogP6) / ((1 : Rat) - (q11EdgeS001G020082P06LogY ^ 2))))) + ((q11EdgeS001G020082P06LogUp - q11EdgeS001G020082P06LogDown) / q11EdgeS001G020082P06LogDown)) + ((q11EdgeS001G020082P06LogK : Rat) * L2.hi))) = N3.frac (747612008893) 1099511627776 := root129_rup_cert (747612008893 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G020082P06LogPositive.lo = N3.frac (747612008891) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G020082P06LogPositive.hi = N3.frac (747612008893) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (747612008891 : Int) * 1099511627776 = (747612008891 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G020082P06LogY * q11EdgeS001G020082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G020082P06LogY) * q11EdgeS001G020082P06LogP6) / ((1 : Rat) - (q11EdgeS001G020082P06LogY ^ 2))))) + ((q11EdgeS001G020082P06LogK : Rat) * L2.lo))) = q11EdgeS001G020082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (747612008893 : Int) * 1099511627776 = (747612008893 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G020082P06LogY * q11EdgeS001G020082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G020082P06LogY) * q11EdgeS001G020082P06LogP6) / ((1 : Rat) - (q11EdgeS001G020082P06LogY ^ 2))))) + ((q11EdgeS001G020082P06LogUp - q11EdgeS001G020082P06LogDown) / q11EdgeS001G020082P06LogDown)) + ((q11EdgeS001G020082P06LogK : Rat) * L2.hi))) = q11EdgeS001G020082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G020082P06LogValue : QI := ⟨((747612008891 : Rat) / 1099511627776), ((747612008893 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G020082P06LogValue_exact : logI q11EdgeS001G020082P06LogArgument = q11EdgeS001G020082P06LogValue := by
  refine q11LogI082_exact q11EdgeS001G020082P06LogArgument q11EdgeS001G020082P06LogK q11EdgeS001G020082P06LogPositive q11EdgeS001G020082P06LogValue q11EdgeS001G020082P06LogK_exact q11EdgeS001G020082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P06LogArgument = N3.frac (49557469396929797106526938588122415507234081) (25107932523135541619802086076706002025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25107932523135541619802086076706002025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25107932523135541619802086076706002024999999 rfl
  have hInt7 : (0 : Int) * 25107932523135541619802086076706002025000000 < (49557469396929797106526938588122415507234081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49557469396929797106526938588122415507234080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G020082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G020082P06LogPositive.lo = N3.frac (747612008891) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G020082P06LogPositive.hi = N3.frac (747612008893) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G020082P06LogValue.lo = N3.frac (747612008891) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G020082P06LogValue.hi = N3.frac (747612008893) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (747612008891 : Int) * 1099511627776 = (747612008891 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G020082P06LogPositive.lo = q11EdgeS001G020082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (747612008893 : Int) * 1099511627776 = (747612008893 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G020082P06LogPositive.hi = q11EdgeS001G020082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G020082P06AtanMagnitude : Rat := ((2339866323838832422747 : Rat) / 177231698950000000000)
def q11EdgeS001G020082P06AtanReduced : Rat := ((177231698950000000000 : Rat) / 2339866323838832422747)
def q11EdgeS001G020082P06AtanRatio : Rat := ((177231698950000000000 : Rat) / 2339866323838832422747)
def q11EdgeS001G020082P06AtanDown : Rat := ((41640907393 : Rat) / 549755813888)
def q11EdgeS001G020082P06AtanUp : Rat := ((83281814787 : Rat) / 1099511627776)
def q11EdgeS001G020082P06AtanIndex : Nat := 0
theorem q11EdgeS001G020082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G020082P06AtanArgument = q11EdgeS001G020082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS001G020082P06AtanArgument = N3.frac (2339866323838832422747) (177231698950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (177231698950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177231698949999999999 rfl
  have hInt5 : (0 : Int) * 177231698950000000000 ≤ (2339866323838832422747 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2339866323838832422747 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G020082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G020082P06AtanMagnitude = N3.frac (2339866323838832422747) (177231698950000000000) := rfl
  have hInt8 : (177231698950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (177231698950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2339866323838832422747 : Int) * 177231698950000000000 = (2339866323838832422747 : Int) * 177231698950000000000 := rfl
  have hBridge11 : q11EdgeS001G020082P06AtanArgument = q11EdgeS001G020082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G020082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS001G020082P06AtanMagnitude = q11EdgeS001G020082P06AtanReduced := by
  have hBridge1 : q11EdgeS001G020082P06AtanMagnitude = N3.frac (2339866323838832422747) (177231698950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (177231698950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177231698949999999999 rfl
  have hInt5 : (1 : Int) * 177231698950000000000 < (2339866323838832422747 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2162634624888832422746 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G020082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (177231698950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2339866323838832422747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2339866323838832422747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 177231698950000000000 * (2339866323838832422747 : Int) = (177231698950000000000 : Int) * 1 * (2339866323838832422747 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G020082P06AtanMagnitude) = N3.frac (177231698950000000000) (2339866323838832422747) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G020082P06AtanReduced = N3.frac (177231698950000000000) (2339866323838832422747) := rfl
  have hInt14 : (2339866323838832422747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2339866323838832422747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (177231698950000000000 : Int) * 2339866323838832422747 = (177231698950000000000 : Int) * 2339866323838832422747 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G020082P06AtanMagnitude) = q11EdgeS001G020082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G020082P06AtanIndex_exact : atIdx q11EdgeS001G020082P06AtanReduced = q11EdgeS001G020082P06AtanIndex := by
  have hBridge1 : q11EdgeS001G020082P06AtanReduced = N3.frac (177231698950000000000) (2339866323838832422747) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2339866323838832422747 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2339866323838832422746 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (177231698950000000000 : Int) * 8 < (1 : Int) * 2339866323838832422747 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 922012732238832422746 rfl
  have hBridge13 : q11EdgeS001G020082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G020082P06AtanIndex]
theorem q11EdgeS001G020082P06AtanRatio_exact : (q11EdgeS001G020082P06AtanReduced - (q11EdgeS001G020082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS001G020082P06AtanReduced * ((q11EdgeS001G020082P06AtanIndex : Rat) / 4)) = q11EdgeS001G020082P06AtanRatio := by
  have hBridge1 : q11EdgeS001G020082P06AtanReduced = N3.frac (177231698950000000000) (2339866323838832422747) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G020082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G020082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G020082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G020082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2339866323838832422747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2339866323838832422747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((177231698950000000000 : Int) * 1 - (0 : Int) * 2339866323838832422747) * (2339866323838832422747 : Int) = (177231698950000000000 : Int) * 2339866323838832422747 * 1 := rfl
  have hBridge16 : (q11EdgeS001G020082P06AtanReduced - ((q11EdgeS001G020082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (177231698950000000000) (2339866323838832422747) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2339866323838832422747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (177231698950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2339866323838832422747 * 1 := rfl
  have hBridge22 : (q11EdgeS001G020082P06AtanReduced * ((q11EdgeS001G020082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G020082P06AtanReduced * ((q11EdgeS001G020082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2339866323838832422747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2339866323838832422747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (177231698950000000000 : Int) * 1 * (2339866323838832422747 : Int) = (177231698950000000000 : Int) * 2339866323838832422747 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G020082P06AtanReduced - ((q11EdgeS001G020082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G020082P06AtanReduced * ((q11EdgeS001G020082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (177231698950000000000) (2339866323838832422747) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G020082P06AtanRatio = N3.frac (177231698950000000000) (2339866323838832422747) := rfl
  have hInt35 : (2339866323838832422747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2339866323838832422747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (177231698950000000000 : Int) * 2339866323838832422747 = (177231698950000000000 : Int) * 2339866323838832422747 := rfl
  have hBridge38 : ((q11EdgeS001G020082P06AtanReduced - ((q11EdgeS001G020082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G020082P06AtanReduced * ((q11EdgeS001G020082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G020082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G020082P06AtanDown_exact : rdn q11EdgeS001G020082P06AtanRatio = q11EdgeS001G020082P06AtanDown := by
  have hBridge1 : q11EdgeS001G020082P06AtanRatio = N3.frac (177231698950000000000) (2339866323838832422747) := rfl
  have hInt2 : 0 < (2339866323838832422747 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (83281814786 : Int) * 2339866323838832422747 ≤ (177231698950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76151689492692662858 rfl
  have hInt4 : (177231698950000000000 : Int) * 1099511627776 < ((83281814786 : Int)+1) * 2339866323838832422747 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2263714634346139759888 rfl
  have hBridge5 : (rdn q11EdgeS001G020082P06AtanRatio) = N3.frac (83281814786) 1099511627776 := root129_rdn_cert (83281814786 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G020082P06AtanDown = N3.frac (41640907393) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (83281814786 : Int) * 549755813888 = (41640907393 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G020082P06AtanRatio) = q11EdgeS001G020082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G020082P06AtanUp_exact : rup q11EdgeS001G020082P06AtanRatio = q11EdgeS001G020082P06AtanUp := by
  have hBridge1 : q11EdgeS001G020082P06AtanRatio = N3.frac (177231698950000000000) (2339866323838832422747) := rfl
  have hInt2 : 0 < (2339866323838832422747 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((83281814787 : Int)-1) * 2339866323838832422747 < (177231698950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76151689492692662857 rfl
  have hInt4 : (177231698950000000000 : Int) * 1099511627776 ≤ (83281814787 : Int) * 2339866323838832422747 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2263714634346139759889 rfl
  have hBridge5 : (rup q11EdgeS001G020082P06AtanRatio) = N3.frac (83281814787) 1099511627776 := root129_rup_cert (83281814787 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G020082P06AtanUp = N3.frac (83281814787) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (83281814787 : Int) * 1099511627776 = (83281814787 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G020082P06AtanRatio) = q11EdgeS001G020082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G020082P06AtanH0 : Rat := ((8721136006204110668845747781908886540892798474688415599349660626375835411534986672766397454433353501301788440565130075077 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G020082P06AtanH1 : Rat := ((9603934502684292375632781554857996821835392631324582803667288791979786595362531983298931305291067 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G020082P06AtanH2 : Rat := ((19053587486619029224933230999649650730953856086142748782338514710941968837 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G020082P06AtanH3 : Rat := ((9002878270199269324406826055464053053118066570815 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G020082P06AtanH4 : Rat := ((3308940317423618611933943 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G020082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G020082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G020082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G020082P06AtanP1 : Rat := ((1733965168512402056449 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G020082P06AtanP2 : Rat := ((3006635205614242860050827404317164182489601 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G020082P06AtanP3 : Rat := ((5213400720958221226369533420359974787610243363953605468957486849 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G020082P06AtanP4 : Rat := ((9039855259639000440274705817520929974067443800119979357173770470305904925582473139201 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G020082P06AtanP5 : Rat := ((15674794148607663442813336893987832349376319086016680870420561654284686515307496108646486896445897036757249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G020082P06AtanP6 : Rat := ((27179547077287700863866604958202643044165351419410793438538130817446959460491563824221412627661133473949694788405761730007948801 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G020082P06AtanH6_exact : hsum (-q11EdgeS001G020082P06AtanDown ^ 2) 6 0 = q11EdgeS001G020082P06AtanH6 := by
  have hBridge1 : q11EdgeS001G020082P06AtanDown = N3.frac (41640907393) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41640907393 : Int) * (41640907393 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1733965168512402056449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G020082P06AtanDown * q11EdgeS001G020082P06AtanDown) = N3.frac (1733965168512402056449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P06AtanDown ^ 2) = (q11EdgeS001G020082P06AtanDown * q11EdgeS001G020082P06AtanDown) := pow_two q11EdgeS001G020082P06AtanDown
  have hBridge8 : (q11EdgeS001G020082P06AtanDown ^ 2) = N3.frac (1733965168512402056449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P06AtanDown ^ 2)) = N3.frac (-1733965168512402056449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1733965168512402056449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G020082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G020082P06AtanH5_exact : hsum (-q11EdgeS001G020082P06AtanDown ^ 2) 5 1 = q11EdgeS001G020082P06AtanH5 := by
  have hBridge1 : q11EdgeS001G020082P06AtanDown = N3.frac (41640907393) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41640907393 : Int) * (41640907393 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1733965168512402056449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G020082P06AtanDown * q11EdgeS001G020082P06AtanDown) = N3.frac (1733965168512402056449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P06AtanDown ^ 2) = (q11EdgeS001G020082P06AtanDown * q11EdgeS001G020082P06AtanDown) := pow_two q11EdgeS001G020082P06AtanDown
  have hBridge8 : (q11EdgeS001G020082P06AtanDown ^ 2) = N3.frac (1733965168512402056449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P06AtanDown ^ 2)) = N3.frac (-1733965168512402056449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1733965168512402056449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1733965168512402056449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G020082P06AtanDown ^ 2)) * q11EdgeS001G020082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G020082P06AtanDown ^ 2)) * q11EdgeS001G020082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G020082P06AtanDown ^ 2)) * q11EdgeS001G020082P06AtanH6)) = q11EdgeS001G020082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082P06AtanDown ^ 2) 5 0 q11EdgeS001G020082P06AtanH6 q11EdgeS001G020082P06AtanH5 q11EdgeS001G020082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a68feff4d10c9b2d : q11EdgeS001G020082P06AtanH4 = N3.frac (3308940317423618611933943) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G020082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P06AtanH4_exact : hsum (-q11EdgeS001G020082P06AtanDown ^ 2) 4 2 = q11EdgeS001G020082P06AtanH4 := by
  have hBridge1 : q11EdgeS001G020082P06AtanDown = N3.frac (41640907393) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41640907393 : Int) * (41640907393 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1733965168512402056449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G020082P06AtanDown * q11EdgeS001G020082P06AtanDown) = N3.frac (1733965168512402056449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P06AtanDown ^ 2) = (q11EdgeS001G020082P06AtanDown * q11EdgeS001G020082P06AtanDown) := pow_two q11EdgeS001G020082P06AtanDown
  have hBridge8 : (q11EdgeS001G020082P06AtanDown ^ 2) = N3.frac (1733965168512402056449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P06AtanDown ^ 2)) = N3.frac (-1733965168512402056449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1733965168512402056449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P06AtanH4 = N3.frac (3308940317423618611933943) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a68feff4d10c9b2d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1733965168512402056449 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1733965168512402056449 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G020082P06AtanDown ^ 2)) * q11EdgeS001G020082P06AtanH5) = N3.frac (-1733965168512402056449) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1733965168512402056449 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3308940317423618611933943 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G020082P06AtanDown ^ 2)) * q11EdgeS001G020082P06AtanH5)) = N3.frac (3308940317423618611933943) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3308940317423618611933943 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3308940317423618611933943 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G020082P06AtanDown ^ 2)) * q11EdgeS001G020082P06AtanH5)) = q11EdgeS001G020082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082P06AtanDown ^ 2) 4 1 q11EdgeS001G020082P06AtanH5 q11EdgeS001G020082P06AtanH4 q11EdgeS001G020082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5f17d4bd87638ec4 : q11EdgeS001G020082P06AtanH3 = N3.frac (9002878270199269324406826055464053053118066570815) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G020082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P06AtanH3_exact : hsum (-q11EdgeS001G020082P06AtanDown ^ 2) 3 3 = q11EdgeS001G020082P06AtanH3 := by
  have hBridge1 : q11EdgeS001G020082P06AtanDown = N3.frac (41640907393) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41640907393 : Int) * (41640907393 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1733965168512402056449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G020082P06AtanDown * q11EdgeS001G020082P06AtanDown) = N3.frac (1733965168512402056449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P06AtanDown ^ 2) = (q11EdgeS001G020082P06AtanDown * q11EdgeS001G020082P06AtanDown) := pow_two q11EdgeS001G020082P06AtanDown
  have hBridge8 : (q11EdgeS001G020082P06AtanDown ^ 2) = N3.frac (1733965168512402056449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P06AtanDown ^ 2)) = N3.frac (-1733965168512402056449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1733965168512402056449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P06AtanH3 = N3.frac (9002878270199269324406826055464053053118066570815) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5f17d4bd87638ec4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082P06AtanH4 = N3.frac (3308940317423618611933943) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a68feff4d10c9b2d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1733965168512402056449 : Int) * (3308940317423618611933943 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-5737587255098925996924835281135447286145148407 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082P06AtanDown ^ 2)) * q11EdgeS001G020082P06AtanH4) = N3.frac (-5737587255098925996924835281135447286145148407) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-5737587255098925996924835281135447286145148407 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9002878270199269324406826055464053053118066570815 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G020082P06AtanDown ^ 2)) * q11EdgeS001G020082P06AtanH4)) = N3.frac (9002878270199269324406826055464053053118066570815) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9002878270199269324406826055464053053118066570815 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9002878270199269324406826055464053053118066570815 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G020082P06AtanDown ^ 2)) * q11EdgeS001G020082P06AtanH4)) = q11EdgeS001G020082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082P06AtanDown ^ 2) 3 2 q11EdgeS001G020082P06AtanH4 q11EdgeS001G020082P06AtanH3 q11EdgeS001G020082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_578fa2a899400c8c : q11EdgeS001G020082P06AtanH2 = N3.frac (19053587486619029224933230999649650730953856086142748782338514710941968837) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G020082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P06AtanH2_exact : hsum (-q11EdgeS001G020082P06AtanDown ^ 2) 2 4 = q11EdgeS001G020082P06AtanH2 := by
  have hBridge1 : q11EdgeS001G020082P06AtanDown = N3.frac (41640907393) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41640907393 : Int) * (41640907393 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1733965168512402056449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G020082P06AtanDown * q11EdgeS001G020082P06AtanDown) = N3.frac (1733965168512402056449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P06AtanDown ^ 2) = (q11EdgeS001G020082P06AtanDown * q11EdgeS001G020082P06AtanDown) := pow_two q11EdgeS001G020082P06AtanDown
  have hBridge8 : (q11EdgeS001G020082P06AtanDown ^ 2) = N3.frac (1733965168512402056449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P06AtanDown ^ 2)) = N3.frac (-1733965168512402056449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1733965168512402056449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P06AtanH2 = N3.frac (19053587486619029224933230999649650730953856086142748782338514710941968837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_578fa2a899400c8c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082P06AtanH3 = N3.frac (9002878270199269324406826055464053053118066570815) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5f17d4bd87638ec4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1733965168512402056449 : Int) * (9002878270199269324406826055464053053118066570815 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-15610677336882718767182450116452764648123596942712549714400487485935935 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082P06AtanDown ^ 2)) * q11EdgeS001G020082P06AtanH3) = N3.frac (-15610677336882718767182450116452764648123596942712549714400487485935935) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-15610677336882718767182450116452764648123596942712549714400487485935935 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19053587486619029224933230999649650730953856086142748782338514710941968837 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G020082P06AtanDown ^ 2)) * q11EdgeS001G020082P06AtanH3)) = N3.frac (19053587486619029224933230999649650730953856086142748782338514710941968837) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19053587486619029224933230999649650730953856086142748782338514710941968837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19053587486619029224933230999649650730953856086142748782338514710941968837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G020082P06AtanDown ^ 2)) * q11EdgeS001G020082P06AtanH3)) = q11EdgeS001G020082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082P06AtanDown ^ 2) 2 3 q11EdgeS001G020082P06AtanH3 q11EdgeS001G020082P06AtanH2 q11EdgeS001G020082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_049f73193468ee32 : q11EdgeS001G020082P06AtanH1 = N3.frac (9603934502684292375632781554857996821835392631324582803667288791979786595362531983298931305291067) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G020082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P06AtanH1_exact : hsum (-q11EdgeS001G020082P06AtanDown ^ 2) 1 5 = q11EdgeS001G020082P06AtanH1 := by
  have hBridge1 : q11EdgeS001G020082P06AtanDown = N3.frac (41640907393) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41640907393 : Int) * (41640907393 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1733965168512402056449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G020082P06AtanDown * q11EdgeS001G020082P06AtanDown) = N3.frac (1733965168512402056449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P06AtanDown ^ 2) = (q11EdgeS001G020082P06AtanDown * q11EdgeS001G020082P06AtanDown) := pow_two q11EdgeS001G020082P06AtanDown
  have hBridge8 : (q11EdgeS001G020082P06AtanDown ^ 2) = N3.frac (1733965168512402056449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P06AtanDown ^ 2)) = N3.frac (-1733965168512402056449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1733965168512402056449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P06AtanH1 = N3.frac (9603934502684292375632781554857996821835392631324582803667288791979786595362531983298931305291067) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_049f73193468ee32
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082P06AtanH2 = N3.frac (19053587486619029224933230999649650730953856086142748782338514710941968837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_578fa2a899400c8c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1733965168512402056449 : Int) * (19053587486619029224933230999649650730953856086142748782338514710941968837 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-33038257037001160172882783524162132719778162901721685742215337061868808061842373249979672879813 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082P06AtanDown ^ 2)) * q11EdgeS001G020082P06AtanH2) = N3.frac (-33038257037001160172882783524162132719778162901721685742215337061868808061842373249979672879813) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-33038257037001160172882783524162132719778162901721685742215337061868808061842373249979672879813 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9603934502684292375632781554857996821835392631324582803667288791979786595362531983298931305291067 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G020082P06AtanDown ^ 2)) * q11EdgeS001G020082P06AtanH2)) = N3.frac (9603934502684292375632781554857996821835392631324582803667288791979786595362531983298931305291067) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9603934502684292375632781554857996821835392631324582803667288791979786595362531983298931305291067 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9603934502684292375632781554857996821835392631324582803667288791979786595362531983298931305291067 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G020082P06AtanDown ^ 2)) * q11EdgeS001G020082P06AtanH2)) = q11EdgeS001G020082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082P06AtanDown ^ 2) 1 4 q11EdgeS001G020082P06AtanH2 q11EdgeS001G020082P06AtanH1 q11EdgeS001G020082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d2af9168b2bb2778 : q11EdgeS001G020082P06AtanH0 = N3.frac (8721136006204110668845747781908886540892798474688415599349660626375835411534986672766397454433353501301788440565130075077) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G020082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P06AtanH0_exact : hsum (-q11EdgeS001G020082P06AtanDown ^ 2) 0 6 = q11EdgeS001G020082P06AtanH0 := by
  have hBridge1 : q11EdgeS001G020082P06AtanDown = N3.frac (41640907393) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41640907393 : Int) * (41640907393 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1733965168512402056449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G020082P06AtanDown * q11EdgeS001G020082P06AtanDown) = N3.frac (1733965168512402056449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G020082P06AtanDown ^ 2) = (q11EdgeS001G020082P06AtanDown * q11EdgeS001G020082P06AtanDown) := pow_two q11EdgeS001G020082P06AtanDown
  have hBridge8 : (q11EdgeS001G020082P06AtanDown ^ 2) = N3.frac (1733965168512402056449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G020082P06AtanDown ^ 2)) = N3.frac (-1733965168512402056449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1733965168512402056449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G020082P06AtanH0 = N3.frac (8721136006204110668845747781908886540892798474688415599349660626375835411534986672766397454433353501301788440565130075077) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d2af9168b2bb2778
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G020082P06AtanH1 = N3.frac (9603934502684292375632781554857996821835392631324582803667288791979786595362531983298931305291067) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_049f73193468ee32
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1733965168512402056449 : Int) * (9603934502684292375632781554857996821835392631324582803667288791979786595362531983298931305291067 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-16652887908329041269252150698961256521684505930001853734552918949695848512234752420830230249925391203489382565309441083 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G020082P06AtanDown ^ 2)) * q11EdgeS001G020082P06AtanH1) = N3.frac (-16652887908329041269252150698961256521684505930001853734552918949695848512234752420830230249925391203489382565309441083) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-16652887908329041269252150698961256521684505930001853734552918949695848512234752420830230249925391203489382565309441083 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8721136006204110668845747781908886540892798474688415599349660626375835411534986672766397454433353501301788440565130075077 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G020082P06AtanDown ^ 2)) * q11EdgeS001G020082P06AtanH1)) = N3.frac (8721136006204110668845747781908886540892798474688415599349660626375835411534986672766397454433353501301788440565130075077) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8721136006204110668845747781908886540892798474688415599349660626375835411534986672766397454433353501301788440565130075077 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8721136006204110668845747781908886540892798474688415599349660626375835411534986672766397454433353501301788440565130075077 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G020082P06AtanDown ^ 2)) * q11EdgeS001G020082P06AtanH1)) = q11EdgeS001G020082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G020082P06AtanDown ^ 2) 0 5 q11EdgeS001G020082P06AtanH1 q11EdgeS001G020082P06AtanH0 q11EdgeS001G020082P06AtanH1_exact hBridge33
theorem q11EdgeS001G020082P06AtanP0_exact : (q11EdgeS001G020082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G020082P06AtanP0 := by
  have hBridge1 : q11EdgeS001G020082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G020082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5cf73a80bd3c7884 : q11EdgeS001G020082P06AtanP1 = N3.frac (1733965168512402056449) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G020082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P06AtanP1_exact : (q11EdgeS001G020082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G020082P06AtanP1 := by
  have hBridge1 : q11EdgeS001G020082P06AtanP1 = N3.frac (1733965168512402056449) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5cf73a80bd3c7884
  have hBridge2 : q11EdgeS001G020082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G020082P06AtanDown = N3.frac (41640907393) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41640907393 : Int) * (41640907393 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1733965168512402056449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G020082P06AtanDown * q11EdgeS001G020082P06AtanDown) = N3.frac (1733965168512402056449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P06AtanDown ^ 2) = (q11EdgeS001G020082P06AtanDown * q11EdgeS001G020082P06AtanDown) := pow_two q11EdgeS001G020082P06AtanDown
  have hBridge10 : (q11EdgeS001G020082P06AtanDown ^ 2) = N3.frac (1733965168512402056449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1733965168512402056449 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1733965168512402056449 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P06AtanP0 * (q11EdgeS001G020082P06AtanDown ^ 2)) = N3.frac (1733965168512402056449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1733965168512402056449 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1733965168512402056449 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082P06AtanP0 * (q11EdgeS001G020082P06AtanDown ^ 2)) = q11EdgeS001G020082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P06AtanDown ^ 2) 0 q11EdgeS001G020082P06AtanP0 q11EdgeS001G020082P06AtanP1 q11EdgeS001G020082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_194cae1637245762 : q11EdgeS001G020082P06AtanP2 = N3.frac (3006635205614242860050827404317164182489601) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G020082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P06AtanP2_exact : (q11EdgeS001G020082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G020082P06AtanP2 := by
  have hBridge1 : q11EdgeS001G020082P06AtanP2 = N3.frac (3006635205614242860050827404317164182489601) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_194cae1637245762
  have hBridge2 : q11EdgeS001G020082P06AtanP1 = N3.frac (1733965168512402056449) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5cf73a80bd3c7884
  have hBridge3 : q11EdgeS001G020082P06AtanDown = N3.frac (41640907393) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41640907393 : Int) * (41640907393 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1733965168512402056449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G020082P06AtanDown * q11EdgeS001G020082P06AtanDown) = N3.frac (1733965168512402056449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P06AtanDown ^ 2) = (q11EdgeS001G020082P06AtanDown * q11EdgeS001G020082P06AtanDown) := pow_two q11EdgeS001G020082P06AtanDown
  have hBridge10 : (q11EdgeS001G020082P06AtanDown ^ 2) = N3.frac (1733965168512402056449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1733965168512402056449 : Int) * (1733965168512402056449 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3006635205614242860050827404317164182489601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P06AtanP1 * (q11EdgeS001G020082P06AtanDown ^ 2)) = N3.frac (3006635205614242860050827404317164182489601) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3006635205614242860050827404317164182489601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3006635205614242860050827404317164182489601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082P06AtanP1 * (q11EdgeS001G020082P06AtanDown ^ 2)) = q11EdgeS001G020082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P06AtanDown ^ 2) 1 q11EdgeS001G020082P06AtanP1 q11EdgeS001G020082P06AtanP2 q11EdgeS001G020082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_52c4f3e456445677 : q11EdgeS001G020082P06AtanP3 = N3.frac (5213400720958221226369533420359974787610243363953605468957486849) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G020082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P06AtanP3_exact : (q11EdgeS001G020082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G020082P06AtanP3 := by
  have hBridge1 : q11EdgeS001G020082P06AtanP3 = N3.frac (5213400720958221226369533420359974787610243363953605468957486849) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_52c4f3e456445677
  have hBridge2 : q11EdgeS001G020082P06AtanP2 = N3.frac (3006635205614242860050827404317164182489601) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_194cae1637245762
  have hBridge3 : q11EdgeS001G020082P06AtanDown = N3.frac (41640907393) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41640907393 : Int) * (41640907393 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1733965168512402056449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G020082P06AtanDown * q11EdgeS001G020082P06AtanDown) = N3.frac (1733965168512402056449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P06AtanDown ^ 2) = (q11EdgeS001G020082P06AtanDown * q11EdgeS001G020082P06AtanDown) := pow_two q11EdgeS001G020082P06AtanDown
  have hBridge10 : (q11EdgeS001G020082P06AtanDown ^ 2) = N3.frac (1733965168512402056449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3006635205614242860050827404317164182489601 : Int) * (1733965168512402056449 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (5213400720958221226369533420359974787610243363953605468957486849 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P06AtanP2 * (q11EdgeS001G020082P06AtanDown ^ 2)) = N3.frac (5213400720958221226369533420359974787610243363953605468957486849) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5213400720958221226369533420359974787610243363953605468957486849 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (5213400720958221226369533420359974787610243363953605468957486849 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082P06AtanP2 * (q11EdgeS001G020082P06AtanDown ^ 2)) = q11EdgeS001G020082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P06AtanDown ^ 2) 2 q11EdgeS001G020082P06AtanP2 q11EdgeS001G020082P06AtanP3 q11EdgeS001G020082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4abfef161175c24c : q11EdgeS001G020082P06AtanP4 = N3.frac (9039855259639000440274705817520929974067443800119979357173770470305904925582473139201) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G020082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P06AtanP4_exact : (q11EdgeS001G020082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G020082P06AtanP4 := by
  have hBridge1 : q11EdgeS001G020082P06AtanP4 = N3.frac (9039855259639000440274705817520929974067443800119979357173770470305904925582473139201) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4abfef161175c24c
  have hBridge2 : q11EdgeS001G020082P06AtanP3 = N3.frac (5213400720958221226369533420359974787610243363953605468957486849) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_52c4f3e456445677
  have hBridge3 : q11EdgeS001G020082P06AtanDown = N3.frac (41640907393) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41640907393 : Int) * (41640907393 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1733965168512402056449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G020082P06AtanDown * q11EdgeS001G020082P06AtanDown) = N3.frac (1733965168512402056449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P06AtanDown ^ 2) = (q11EdgeS001G020082P06AtanDown * q11EdgeS001G020082P06AtanDown) := pow_two q11EdgeS001G020082P06AtanDown
  have hBridge10 : (q11EdgeS001G020082P06AtanDown ^ 2) = N3.frac (1733965168512402056449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5213400720958221226369533420359974787610243363953605468957486849 : Int) * (1733965168512402056449 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (9039855259639000440274705817520929974067443800119979357173770470305904925582473139201 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P06AtanP3 * (q11EdgeS001G020082P06AtanDown ^ 2)) = N3.frac (9039855259639000440274705817520929974067443800119979357173770470305904925582473139201) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9039855259639000440274705817520929974067443800119979357173770470305904925582473139201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (9039855259639000440274705817520929974067443800119979357173770470305904925582473139201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082P06AtanP3 * (q11EdgeS001G020082P06AtanDown ^ 2)) = q11EdgeS001G020082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P06AtanDown ^ 2) 3 q11EdgeS001G020082P06AtanP3 q11EdgeS001G020082P06AtanP4 q11EdgeS001G020082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ab19215e03713e85 : q11EdgeS001G020082P06AtanP5 = N3.frac (15674794148607663442813336893987832349376319086016680870420561654284686515307496108646486896445897036757249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G020082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P06AtanP5_exact : (q11EdgeS001G020082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G020082P06AtanP5 := by
  have hBridge1 : q11EdgeS001G020082P06AtanP5 = N3.frac (15674794148607663442813336893987832349376319086016680870420561654284686515307496108646486896445897036757249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ab19215e03713e85
  have hBridge2 : q11EdgeS001G020082P06AtanP4 = N3.frac (9039855259639000440274705817520929974067443800119979357173770470305904925582473139201) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4abfef161175c24c
  have hBridge3 : q11EdgeS001G020082P06AtanDown = N3.frac (41640907393) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41640907393 : Int) * (41640907393 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1733965168512402056449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G020082P06AtanDown * q11EdgeS001G020082P06AtanDown) = N3.frac (1733965168512402056449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P06AtanDown ^ 2) = (q11EdgeS001G020082P06AtanDown * q11EdgeS001G020082P06AtanDown) := pow_two q11EdgeS001G020082P06AtanDown
  have hBridge10 : (q11EdgeS001G020082P06AtanDown ^ 2) = N3.frac (1733965168512402056449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9039855259639000440274705817520929974067443800119979357173770470305904925582473139201 : Int) * (1733965168512402056449 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (15674794148607663442813336893987832349376319086016680870420561654284686515307496108646486896445897036757249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P06AtanP4 * (q11EdgeS001G020082P06AtanDown ^ 2)) = N3.frac (15674794148607663442813336893987832349376319086016680870420561654284686515307496108646486896445897036757249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15674794148607663442813336893987832349376319086016680870420561654284686515307496108646486896445897036757249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (15674794148607663442813336893987832349376319086016680870420561654284686515307496108646486896445897036757249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082P06AtanP4 * (q11EdgeS001G020082P06AtanDown ^ 2)) = q11EdgeS001G020082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P06AtanDown ^ 2) 4 q11EdgeS001G020082P06AtanP4 q11EdgeS001G020082P06AtanP5 q11EdgeS001G020082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6c261cc97877b453 : q11EdgeS001G020082P06AtanP6 = N3.frac (27179547077287700863866604958202643044165351419410793438538130817446959460491563824221412627661133473949694788405761730007948801) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G020082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P06AtanP6_exact : (q11EdgeS001G020082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G020082P06AtanP6 := by
  have hBridge1 : q11EdgeS001G020082P06AtanP6 = N3.frac (27179547077287700863866604958202643044165351419410793438538130817446959460491563824221412627661133473949694788405761730007948801) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6c261cc97877b453
  have hBridge2 : q11EdgeS001G020082P06AtanP5 = N3.frac (15674794148607663442813336893987832349376319086016680870420561654284686515307496108646486896445897036757249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ab19215e03713e85
  have hBridge3 : q11EdgeS001G020082P06AtanDown = N3.frac (41640907393) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41640907393 : Int) * (41640907393 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1733965168512402056449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G020082P06AtanDown * q11EdgeS001G020082P06AtanDown) = N3.frac (1733965168512402056449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G020082P06AtanDown ^ 2) = (q11EdgeS001G020082P06AtanDown * q11EdgeS001G020082P06AtanDown) := pow_two q11EdgeS001G020082P06AtanDown
  have hBridge10 : (q11EdgeS001G020082P06AtanDown ^ 2) = N3.frac (1733965168512402056449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15674794148607663442813336893987832349376319086016680870420561654284686515307496108646486896445897036757249 : Int) * (1733965168512402056449 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (27179547077287700863866604958202643044165351419410793438538130817446959460491563824221412627661133473949694788405761730007948801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G020082P06AtanP5 * (q11EdgeS001G020082P06AtanDown ^ 2)) = N3.frac (27179547077287700863866604958202643044165351419410793438538130817446959460491563824221412627661133473949694788405761730007948801) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27179547077287700863866604958202643044165351419410793438538130817446959460491563824221412627661133473949694788405761730007948801 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (27179547077287700863866604958202643044165351419410793438538130817446959460491563824221412627661133473949694788405761730007948801 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G020082P06AtanP5 * (q11EdgeS001G020082P06AtanDown ^ 2)) = q11EdgeS001G020082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G020082P06AtanDown ^ 2) 5 q11EdgeS001G020082P06AtanP5 q11EdgeS001G020082P06AtanP6 q11EdgeS001G020082P06AtanP5_exact hBridge19
def q11EdgeS001G020082P06AtanSeries : QI := ⟨((1426843227072938833270368205218563740142066478026684757304156903346256996908096517875477322034648374925701012817354184767998769171476965370244253473590509047 : Rat) / (45045 * 2 ^ 507)), ((1426843227090112101738423849159852230120143403789068146247976936769908020515881727823481237994784017948681399485219141828213367240547415358942605690300236297 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G020082P06AtanShifted : QI := ⟨((1426843227072938833270368205218563740142066478026684757304156903346256996908096517875477322034648374925701012817354184767998769171476965370244253473590509047 : Rat) / (45045 * 2 ^ 507)), ((1426843227090112101738423849159852230120143403789068146247976936769908020515881727823481237994784017948681399485219141828213367240547415358942605690300236297 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G020082P06AtanPositive : QI := ⟨((538248332697664718029536743059308200736036884270549733120887459590359534012613990545569121838780818785748766666260391598069763728101914725535397003981149524815763421194971 : Rat) / (859165191650390625 * 2 ^ 507)), ((538248332697992272132671347839471103276631236399423307938225319004281220753696012642976915607662172637654574228239875828605005429389128122824842397776539617079095739618597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G020082P06AtanValue : QI := ⟨((410996433445 : Rat) / 274877906944), ((821992866891 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_ffb19ce676653484 : q11EdgeS001G020082P06AtanSeries.lo = N3.frac (1426843227072938833270368205218563740142066478026684757304156903346256996908096517875477322034648374925701012817354184767998769171476965370244253473590509047) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G020082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b82be353d603f318 : q11EdgeS001G020082P06AtanSeries.hi = N3.frac (1426843227090112101738423849159852230120143403789068146247976936769908020515881727823481237994784017948681399485219141828213367240547415358942605690300236297) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G020082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P06AtanSeries_exact : atser q11EdgeS001G020082P06AtanRatio = q11EdgeS001G020082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G020082P06AtanRatio q11EdgeS001G020082P06AtanDown q11EdgeS001G020082P06AtanUp q11EdgeS001G020082P06AtanH0 q11EdgeS001G020082P06AtanP6 q11EdgeS001G020082P06AtanSeries
    q11EdgeS001G020082P06AtanDown_exact q11EdgeS001G020082P06AtanUp_exact q11EdgeS001G020082P06AtanH0_exact q11EdgeS001G020082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P06AtanDown = N3.frac (41640907393) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G020082P06AtanUp = N3.frac (83281814787) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G020082P06AtanH0 = N3.frac (8721136006204110668845747781908886540892798474688415599349660626375835411534986672766397454433353501301788440565130075077) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d2af9168b2bb2778
  have hBridge7 : q11EdgeS001G020082P06AtanP6 = N3.frac (27179547077287700863866604958202643044165351419410793438538130817446959460491563824221412627661133473949694788405761730007948801) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6c261cc97877b453
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (41640907393 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41640907393 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G020082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (41640907393 : Int) * (8721136006204110668845747781908886540892798474688415599349660626375835411534986672766397454433353501301788440565130075077 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (363156016796103245817329073588303105213061128825111968502415809168894535584738424020154751522290210438140077398850466041280494344261 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G020082P06AtanDown * q11EdgeS001G020082P06AtanH0) = N3.frac (363156016796103245817329073588303105213061128825111968502415809168894535584738424020154751522290210438140077398850466041280494344261) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (41640907393 : Int) * (27179547077287700863866604958202643044165351419410793438538130817446959460491563824221412627661133473949694788405761730007948801 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1131781002829020965290155396969830894729925007434985952198818342668628227583754451462152773556078049174151618624619054306884465176326385793 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G020082P06AtanDown * q11EdgeS001G020082P06AtanP6) = N3.frac (1131781002829020965290155396969830894729925007434985952198818342668628227583754451462152773556078049174151618624619054306884465176326385793) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1131781002829020965290155396969830894729925007434985952198818342668628227583754451462152773556078049174151618624619054306884465176326385793 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1131781002829020965290155396969830894729925007434985952198818342668628227583754451462152773556078049174151618624619054306884465176326385793 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G020082P06AtanDown * q11EdgeS001G020082P06AtanP6) / (13 : Rat)) = N3.frac (1131781002829020965290155396969830894729925007434985952198818342668628227583754451462152773556078049174151618624619054306884465176326385793) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((363156016796103245817329073588303105213061128825111968502415809168894535584738424020154751522290210438140077398850466041280494344261 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1131781002829020965290155396969830894729925007434985952198818342668628227583754451462152773556078049174151618624619054306884465176326385793 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1426843227072938833270368205218563740142066478026684757304156903346256996908096517875477322034648374925701012817354184767998769171476965370244253473590509047 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G020082P06AtanDown * q11EdgeS001G020082P06AtanH0) - ((q11EdgeS001G020082P06AtanDown * q11EdgeS001G020082P06AtanP6) / (13 : Rat))) = N3.frac (1426843227072938833270368205218563740142066478026684757304156903346256996908096517875477322034648374925701012817354184767998769171476965370244253473590509047) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((363156016796103245817329073588303105213061128825111968502415809168894535584738424020154751522290210438140077398850466041280494344261 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1131781002829020965290155396969830894729925007434985952198818342668628227583754451462152773556078049174151618624619054306884465176326385793 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1426843227072946676512717810333853200918967478954785235684458427798905734719211211469094477452997007644421756438234961638715837781523312079587925415444054537 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G020082P06AtanDown * q11EdgeS001G020082P06AtanH0) + ((q11EdgeS001G020082P06AtanDown * q11EdgeS001G020082P06AtanP6) / (13 : Rat))) = N3.frac (1426843227072946676512717810333853200918967478954785235684458427798905734719211211469094477452997007644421756438234961638715837781523312079587925415444054537) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((83281814787 : Int) * 549755813888 - (41640907393 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G020082P06AtanUp - q11EdgeS001G020082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1426843227072946676512717810333853200918967478954785235684458427798905734719211211469094477452997007644421756438234961638715837781523312079587925415444054537 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1426843227090112101738423849159852230120143403789068146247976936769908020515881727823481237994784017948681399485219141828213367240547415358942605690300236297 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G020082P06AtanDown * q11EdgeS001G020082P06AtanH0) + ((q11EdgeS001G020082P06AtanDown * q11EdgeS001G020082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G020082P06AtanUp - q11EdgeS001G020082P06AtanDown)) = N3.frac (1426843227090112101738423849159852230120143403789068146247976936769908020515881727823481237994784017948681399485219141828213367240547415358942605690300236297) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G020082P06AtanSeries.lo = N3.frac (1426843227072938833270368205218563740142066478026684757304156903346256996908096517875477322034648374925701012817354184767998769171476965370244253473590509047) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ffb19ce676653484
  have hBridge52 : q11EdgeS001G020082P06AtanSeries.hi = N3.frac (1426843227090112101738423849159852230120143403789068146247976936769908020515881727823481237994784017948681399485219141828213367240547415358942605690300236297) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b82be353d603f318
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1426843227072938833270368205218563740142066478026684757304156903346256996908096517875477322034648374925701012817354184767998769171476965370244253473590509047 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1426843227072938833270368205218563740142066478026684757304156903346256996908096517875477322034648374925701012817354184767998769171476965370244253473590509047 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G020082P06AtanDown * q11EdgeS001G020082P06AtanH0) - ((q11EdgeS001G020082P06AtanDown * q11EdgeS001G020082P06AtanP6) / (13 : Rat))) = q11EdgeS001G020082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1426843227090112101738423849159852230120143403789068146247976936769908020515881727823481237994784017948681399485219141828213367240547415358942605690300236297 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1426843227090112101738423849159852230120143403789068146247976936769908020515881727823481237994784017948681399485219141828213367240547415358942605690300236297 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G020082P06AtanDown * q11EdgeS001G020082P06AtanH0) + ((q11EdgeS001G020082P06AtanDown * q11EdgeS001G020082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G020082P06AtanUp - q11EdgeS001G020082P06AtanDown)) = q11EdgeS001G020082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a87de7f4fe0b5b48 : q11EdgeS001G020082P06AtanShifted.lo = N3.frac (1426843227072938833270368205218563740142066478026684757304156903346256996908096517875477322034648374925701012817354184767998769171476965370244253473590509047) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G020082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_904e3c7a97b74a6a : q11EdgeS001G020082P06AtanShifted.hi = N3.frac (1426843227090112101738423849159852230120143403789068146247976936769908020515881727823481237994784017948681399485219141828213367240547415358942605690300236297) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G020082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P06AtanShifted_exact : atanS q11EdgeS001G020082P06AtanReduced = q11EdgeS001G020082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G020082P06AtanReduced q11EdgeS001G020082P06AtanRatio q11EdgeS001G020082P06AtanIndex q11EdgeS001G020082P06AtanSeries q11EdgeS001G020082P06AtanShifted
    q11EdgeS001G020082P06AtanIndex_exact q11EdgeS001G020082P06AtanRatio_exact q11EdgeS001G020082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P06AtanSeries.lo = N3.frac (1426843227072938833270368205218563740142066478026684757304156903346256996908096517875477322034648374925701012817354184767998769171476965370244253473590509047) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ffb19ce676653484
  have hBridge5 : q11EdgeS001G020082P06AtanSeries.hi = N3.frac (1426843227090112101738423849159852230120143403789068146247976936769908020515881727823481237994784017948681399485219141828213367240547415358942605690300236297) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b82be353d603f318
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1426843227072938833270368205218563740142066478026684757304156903346256996908096517875477322034648374925701012817354184767998769171476965370244253473590509047 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1426843227072938833270368205218563740142066478026684757304156903346256996908096517875477322034648374925701012817354184767998769171476965370244253473590509047 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G020082P06AtanSeries.lo) = N3.frac (1426843227072938833270368205218563740142066478026684757304156903346256996908096517875477322034648374925701012817354184767998769171476965370244253473590509047) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1426843227090112101738423849159852230120143403789068146247976936769908020515881727823481237994784017948681399485219141828213367240547415358942605690300236297 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1426843227090112101738423849159852230120143403789068146247976936769908020515881727823481237994784017948681399485219141828213367240547415358942605690300236297 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G020082P06AtanSeries.hi) = N3.frac (1426843227090112101738423849159852230120143403789068146247976936769908020515881727823481237994784017948681399485219141828213367240547415358942605690300236297) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G020082P06AtanShifted.lo = N3.frac (1426843227072938833270368205218563740142066478026684757304156903346256996908096517875477322034648374925701012817354184767998769171476965370244253473590509047) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a87de7f4fe0b5b48
  have hBridge17 : q11EdgeS001G020082P06AtanShifted.hi = N3.frac (1426843227090112101738423849159852230120143403789068146247976936769908020515881727823481237994784017948681399485219141828213367240547415358942605690300236297) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_904e3c7a97b74a6a
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1426843227072938833270368205218563740142066478026684757304156903346256996908096517875477322034648374925701012817354184767998769171476965370244253473590509047 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1426843227072938833270368205218563740142066478026684757304156903346256996908096517875477322034648374925701012817354184767998769171476965370244253473590509047 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G020082P06AtanSeries.lo) = q11EdgeS001G020082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1426843227090112101738423849159852230120143403789068146247976936769908020515881727823481237994784017948681399485219141828213367240547415358942605690300236297 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1426843227090112101738423849159852230120143403789068146247976936769908020515881727823481237994784017948681399485219141828213367240547415358942605690300236297 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G020082P06AtanSeries.hi) = q11EdgeS001G020082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G020082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_fc9e367aa630568f : q11EdgeS001G020082P06AtanPositive.lo = N3.frac (538248332697664718029536743059308200736036884270549733120887459590359534012613990545569121838780818785748766666260391598069763728101914725535397003981149524815763421194971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G020082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a4aa4576b424de65 : q11EdgeS001G020082P06AtanPositive.hi = N3.frac (538248332697992272132671347839471103276631236399423307938225319004281220753696012642976915607662172637654574228239875828605005429389128122824842397776539617079095739618597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G020082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G020082P06AtanPositive_exact : atanP q11EdgeS001G020082P06AtanMagnitude = q11EdgeS001G020082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G020082P06AtanMagnitude q11EdgeS001G020082P06AtanReduced q11EdgeS001G020082P06AtanShifted q11EdgeS001G020082P06AtanPositive
    q11EdgeS001G020082P06AtanReduced_exact q11EdgeS001G020082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P06AtanMagnitude = N3.frac (2339866323838832422747) (177231698950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (177231698950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177231698949999999999 rfl
  have hInt7 : (1 : Int) * 177231698950000000000 < (2339866323838832422747 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2162634624888832422746 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G020082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G020082P06AtanShifted.lo = N3.frac (1426843227072938833270368205218563740142066478026684757304156903346256996908096517875477322034648374925701012817354184767998769171476965370244253473590509047) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a87de7f4fe0b5b48
  have hBridge24 : q11EdgeS001G020082P06AtanShifted.hi = N3.frac (1426843227090112101738423849159852230120143403789068146247976936769908020515881727823481237994784017948681399485219141828213367240547415358942605690300236297) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_904e3c7a97b74a6a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1426843227090112101738423849159852230120143403789068146247976936769908020515881727823481237994784017948681399485219141828213367240547415358942605690300236297 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (538248332697664718029536743059308200736036884270549733120887459590359534012613990545569121838780818785748766666260391598069763728101914725535397003981149524815763421194971 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G020082P06AtanShifted.hi) = N3.frac (538248332697664718029536743059308200736036884270549733120887459590359534012613990545569121838780818785748766666260391598069763728101914725535397003981149524815763421194971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1426843227072938833270368205218563740142066478026684757304156903346256996908096517875477322034648374925701012817354184767998769171476965370244253473590509047 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (538248332697992272132671347839471103276631236399423307938225319004281220753696012642976915607662172637654574228239875828605005429389128122824842397776539617079095739618597 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G020082P06AtanShifted.lo) = N3.frac (538248332697992272132671347839471103276631236399423307938225319004281220753696012642976915607662172637654574228239875828605005429389128122824842397776539617079095739618597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G020082P06AtanPositive.lo = N3.frac (538248332697664718029536743059308200736036884270549733120887459590359534012613990545569121838780818785748766666260391598069763728101914725535397003981149524815763421194971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fc9e367aa630568f
  have hBridge46 : q11EdgeS001G020082P06AtanPositive.hi = N3.frac (538248332697992272132671347839471103276631236399423307938225319004281220753696012642976915607662172637654574228239875828605005429389128122824842397776539617079095739618597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a4aa4576b424de65
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (538248332697664718029536743059308200736036884270549733120887459590359534012613990545569121838780818785748766666260391598069763728101914725535397003981149524815763421194971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (538248332697664718029536743059308200736036884270549733120887459590359534012613990545569121838780818785748766666260391598069763728101914725535397003981149524815763421194971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G020082P06AtanShifted.hi) = q11EdgeS001G020082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (538248332697992272132671347839471103276631236399423307938225319004281220753696012642976915607662172637654574228239875828605005429389128122824842397776539617079095739618597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (538248332697992272132671347839471103276631236399423307938225319004281220753696012642976915607662172637654574228239875828605005429389128122824842397776539617079095739618597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G020082P06AtanShifted.lo) = q11EdgeS001G020082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G020082P06AtanValue_exact : atanI q11EdgeS001G020082P06AtanArgument = q11EdgeS001G020082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G020082P06AtanArgument q11EdgeS001G020082P06AtanMagnitude q11EdgeS001G020082P06AtanPositive q11EdgeS001G020082P06AtanValue
    q11EdgeS001G020082P06AtanMagnitude_exact q11EdgeS001G020082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P06AtanArgument = N3.frac (2339866323838832422747) (177231698950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (177231698950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177231698949999999999 rfl
  have hInt7 : (0 : Int) * 177231698950000000000 ≤ (2339866323838832422747 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2339866323838832422747 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G020082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G020082P06AtanPositive.lo = N3.frac (538248332697664718029536743059308200736036884270549733120887459590359534012613990545569121838780818785748766666260391598069763728101914725535397003981149524815763421194971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fc9e367aa630568f
  have hBridge10 : q11EdgeS001G020082P06AtanPositive.hi = N3.frac (538248332697992272132671347839471103276631236399423307938225319004281220753696012642976915607662172637654574228239875828605005429389128122824842397776539617079095739618597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a4aa4576b424de65
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1643985733780 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (538248332697664718029536743059308200736036884270549733120887459590359534012613990545569121838780818785748766666260391598069763728101914725535397003981149524815763421194971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 236131150773191581787913289797520067945217729100332586749473106585763683943912833870441117743368433234291496341432563274901937988161613535380282417572945742201263275114496 rfl
  have hInt13 : (538248332697664718029536743059308200736036884270549733120887459590359534012613990545569121838780818785748766666260391598069763728101914725535397003981149524815763421194971 : Int) * 1099511627776 < ((1643985733780 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 123853907656207125572301871075524863235443015440707094506080750044827983192436202566856004592618756118398178186218665725611224416890650942371630485902254257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G020082P06AtanPositive.lo) = N3.frac (1643985733780) 1099511627776 := root129_rdn_cert (1643985733780 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1643985733782 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (538248332697992272132671347839471103276631236399423307938225319004281220753696012642976915607662172637654574228239875828605005429389128122824842397776539617079095739618597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 236295637466029960299041735782217164494472161282564576646398394429822784658008754324791303730983356181474536846507780990288332531902440213863060543457087210190240871350271 rfl
  have hInt17 : (538248332697992272132671347839471103276631236399423307938225319004281220753696012642976915607662172637654574228239875828605005429389128122824842397776539617079095739618597 : Int) * 1099511627776 ≤ (1643985733782 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 123689420963368747061173425090827766686188583258475104609155462200768882478340282112505818605003833171215137681143448010224829873149824263888852360018112789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G020082P06AtanPositive.hi) = N3.frac (1643985733782) 1099511627776 := root129_rup_cert (1643985733782 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G020082P06AtanValue.lo = N3.frac (410996433445) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G020082P06AtanValue.hi = N3.frac (821992866891) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1643985733780 : Int) * 274877906944 = (410996433445 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G020082P06AtanPositive.lo) = q11EdgeS001G020082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1643985733782 : Int) * 549755813888 = (821992866891 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G020082P06AtanPositive.hi) = q11EdgeS001G020082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G020082P06 : EV := ⟨⟨((-421098304271 : Rat) / 549755813888), ((-842196608539 : Rat) / 1099511627776)⟩, ⟨((747612008891 : Rat) / 2199023255552), ((747612008893 : Rat) / 2199023255552)⟩, ⟨((410996433445 : Rat) / 274877906944), ((821992866891 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G020082P06AtU_exact : edge q11EdgeS001G020082P06U q11EdgeS001G020082Y = q11EdgeS001G020082P06 := by
  refine q11Edge082_exact q11EdgeS001G020082P06U q11EdgeS001G020082Y q11EdgeS001G020082P06LogArgument q11EdgeS001G020082P06AtanArgument q11EdgeS001G020082P06LogValue q11EdgeS001G020082P06AtanValue q11EdgeS001G020082P06
    q11EdgeS001G020082P06LogArgument_exact q11EdgeS001G020082P06AtanArgument_exact q11EdgeS001G020082P06LogValue_exact q11EdgeS001G020082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G020082P06U = N3.frac (7019598971516497268241) (5010781627963400045000) := rfl
  have hBridge5 : q11EdgeS001G020082Y = N3.frac (106339019370000000) (1002156325592680009) := rfl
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
  have hInt17 : 0 < (5010781627963400045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5010781627963400044999 rfl
  have hInt18 : (0 : Int) * 5010781627963400045000 ≤ (7019598971516497268241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7019598971516497268241 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G020082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002156325592680009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002156325592680008 rfl
  have hInt22 : (0 : Int) * 1002156325592680009 ≤ (106339019370000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106339019370000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G020082P06LogValue.lo = N3.frac (747612008891) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G020082P06LogValue.hi = N3.frac (747612008893) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (747612008891 : Int) * (2199023255552 : Int) = (747612008891 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P06LogValue.lo) = N3.frac (747612008891) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (747612008893 : Int) * (2199023255552 : Int) = (747612008893 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P06LogValue.hi) = N3.frac (747612008893) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G020082P06AtanValue.lo = N3.frac (410996433445) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G020082P06AtanValue.hi = N3.frac (821992866891) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((747612008891 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1451411246661 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1451411246661) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11018825328384226446458843299840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7019598971516497268241 : Int) * (-1451411246661 : Int) * (11018825328384226446458843299840000 : Int) = (-10188324894309032729825670732593301 : Int) * 5010781627963400045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G020082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P06LogValue.lo) - (1 : Rat))) = N3.frac (-10188324894309032729825670732593301) (11018825328384226446458843299840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2152114321950044227823992832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (106339019370000000 : Int) * (410996433445 : Int) * (2152114321950044227823992832 : Int) = (341444982008662272106640625 : Int) * 1002156325592680009 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G020082Y * q11EdgeS001G020082P06AtanValue.lo) = N3.frac (341444982008662272106640625) (2152114321950044227823992832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11018825328384226446458843299840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2152114321950044227823992832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11018825328384226446458843299840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10188324894309032729825670732593301 : Int) * 2152114321950044227823992832 + (341444982008662272106640625 : Int) * 11018825328384226446458843299840000) * (11018825328384226446458843299840000 : Int) = (-8440126586424681896639670732593301 : Int) * 11018825328384226446458843299840000 * 2152114321950044227823992832 := rfl
  have hBridge57 : ((q11EdgeS001G020082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082P06AtanValue.lo)) = N3.frac (-8440126586424681896639670732593301) (11018825328384226446458843299840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((747612008893 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1451411246659 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1451411246659) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5010781627963400045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11018825328384226446458843299840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7019598971516497268241 : Int) * (-1451411246659 : Int) * (11018825328384226446458843299840000 : Int) = (-10188324894294993531882637738056819 : Int) * 5010781627963400045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G020082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P06LogValue.hi) - (1 : Rat))) = N3.frac (-10188324894294993531882637738056819) (11018825328384226446458843299840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002156325592680009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4304228643900088455647985664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (106339019370000000 : Int) * (821992866891 : Int) * (4304228643900088455647985664 : Int) = (682889964018155317802109375 : Int) * 1002156325592680009 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G020082Y * q11EdgeS001G020082P06AtanValue.hi) = N3.frac (682889964018155317802109375) (4304228643900088455647985664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11018825328384226446458843299840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4304228643900088455647985664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11018825328384226446458843299840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10188324894294993531882637738056819 : Int) * 4304228643900088455647985664 + (682889964018155317802109375 : Int) * 11018825328384226446458843299840000) * (11018825328384226446458843299840000 : Int) = (-8440126586408515918309237738056819 : Int) * 11018825328384226446458843299840000 * 4304228643900088455647985664 := rfl
  have hBridge77 : ((q11EdgeS001G020082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082P06AtanValue.hi)) = N3.frac (-8440126586408515918309237738056819) (11018825328384226446458843299840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11018825328384226446458843299840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-842196608542 : Int) * 11018825328384226446458843299840000 ≤ (-8440126586424681896639670732593301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6588625698498820979141210930151424 rfl
  have hInt80 : (-8440126586424681896639670732593301 : Int) * 1099511627776 < ((-842196608542 : Int)+1) * 11018825328384226446458843299840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4430199629885405467317632369688575 rfl
  have hBridge81 : (rdn ((q11EdgeS001G020082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082P06AtanValue.lo))) = N3.frac (-842196608542) 1099511627776 := root129_rdn_cert (-842196608542 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11018825328384226446458843299840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-842196608539 : Int)-1) * 11018825328384226446458843299840000 < (-8440126586408515918309237738056819 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2325656190416292707928962766995455 rfl
  have hInt84 : (-8440126586408515918309237738056819 : Int) * 1099511627776 ≤ (-842196608539 : Int) * 11018825328384226446458843299840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8693169137967933738529880532844544 rfl
  have hBridge85 : (rup ((q11EdgeS001G020082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082P06AtanValue.hi))) = N3.frac (-842196608539) 1099511627776 := root129_rup_cert (-842196608539 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G020082P06.g.lo = N3.frac (-421098304271) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-842196608542 : Int) * 549755813888 = (-421098304271 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G020082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082P06AtanValue.lo))) = q11EdgeS001G020082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G020082P06.g.hi = N3.frac (-842196608539) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-842196608539 : Int) * 1099511627776 = (-842196608539 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G020082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G020082Y * q11EdgeS001G020082P06AtanValue.hi))) = q11EdgeS001G020082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G020082P06.l.lo = N3.frac (747612008891) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (747612008891 : Int) * 2199023255552 = (747612008891 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P06LogValue.lo) = q11EdgeS001G020082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G020082P06.l.hi = N3.frac (747612008893) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (747612008893 : Int) * 2199023255552 = (747612008893 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G020082P06LogValue.hi) = q11EdgeS001G020082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G020082P06.a.lo = N3.frac (410996433445) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (410996433445 : Int) * 274877906944 = (410996433445 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G020082P06AtanValue.lo = q11EdgeS001G020082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G020082P06.a.hi = N3.frac (821992866891) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (821992866891 : Int) * 549755813888 = (821992866891 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G020082P06AtanValue.hi = q11EdgeS001G020082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G020082P06_exact : edge (q11EdgeS001G020082X - pinnedEdge 6) q11EdgeS001G020082Y = q11EdgeS001G020082P06 := by
  rw [q11EdgeS001G020082P06U_exact]
  exact q11EdgeS001G020082P06AtU_exact

end Li2Lean.P0.Q11Data
end
