/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G006.Coordinates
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
def q11EdgeS004G006082P07U : Rat := ((183075536161586946067 : Rat) / 169693549120461930625)
def q11EdgeS004G006082P07LogArgument : Rat := ((44532170056886031173273965588259566768489 : Rat) / 28795900613098626068807152979902312890625)
def q11EdgeS004G006082P07AtanArgument : Rat := ((183075536161586946067 : Rat) / 104954838459375000000)
theorem q11EdgeS004G006082P07U_exact : q11EdgeS004G006082X - pinnedEdge 7 = q11EdgeS004G006082P07U := by
  have hBridge1 : q11EdgeS004G006082X = N3.frac (2991846231376852944161) (1357548392963695445000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (169693549120461930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2991846231376852944161 : Int) * 32 - (36 : Int) * 1357548392963695445000) * (169693549120461930625 : Int) = (183075536161586946067 : Int) * 1357548392963695445000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G006082X - pinnedEdge 7) = N3.frac (183075536161586946067) (169693549120461930625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G006082P07U = N3.frac (183075536161586946067) (169693549120461930625) := rfl
  have hInt9 : (169693549120461930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (169693549120461930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (183075536161586946067 : Int) * 169693549120461930625 = (183075536161586946067 : Int) * 169693549120461930625 := rfl
  have hBridge12 : (q11EdgeS004G006082X - pinnedEdge 7) = q11EdgeS004G006082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G006082P07LogArgument_exact : q11EdgeS004G006082P07U ^ 2 + q11EdgeS004G006082Y ^ 2 = q11EdgeS004G006082P07LogArgument := by
  have hBridge1 : q11EdgeS004G006082P07U = N3.frac (183075536161586946067) (169693549120461930625) := rfl
  have hInt2 : (169693549120461930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (169693549120461930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (28795900613098626068807152979902312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (183075536161586946067 : Int) * (183075536161586946067 : Int) * (28795900613098626068807152979902312890625 : Int) = (33516651940852529549748574963259566768489 : Int) * 169693549120461930625 * 169693549120461930625 := rfl
  have hBridge6 : (q11EdgeS004G006082P07U * q11EdgeS004G006082P07U) = N3.frac (33516651940852529549748574963259566768489) (28795900613098626068807152979902312890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P07U ^ 2) = (q11EdgeS004G006082P07U * q11EdgeS004G006082P07U) := pow_two q11EdgeS004G006082P07U
  have hBridge8 : (q11EdgeS004G006082P07U ^ 2) = N3.frac (33516651940852529549748574963259566768489) (28795900613098626068807152979902312890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082Y = N3.frac (167927741535000000) (271509678592739089) := rfl
  have hInt10 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (73717505569532482736146311628549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (167927741535000000 : Int) * (167927741535000000 : Int) * (73717505569532482736146311628549921 : Int) = (28199726377045764156225000000000000 : Int) * 271509678592739089 * 271509678592739089 := rfl
  have hBridge14 : (q11EdgeS004G006082Y * q11EdgeS004G006082Y) = N3.frac (28199726377045764156225000000000000) (73717505569532482736146311628549921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G006082Y ^ 2) = (q11EdgeS004G006082Y * q11EdgeS004G006082Y) := pow_two q11EdgeS004G006082Y
  have hBridge16 : (q11EdgeS004G006082Y ^ 2) = N3.frac (28199726377045764156225000000000000) (73717505569532482736146311628549921) := hBridge15.trans hBridge14
  have hInt17 : (28795900613098626068807152979902312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (73717505569532482736146311628549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (28795900613098626068807152979902312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((33516651940852529549748574963259566768489 : Int) * 73717505569532482736146311628549921 + (28199726377045764156225000000000000 : Int) * 28795900613098626068807152979902312890625) * (28795900613098626068807152979902312890625 : Int) = (44532170056886031173273965588259566768489 : Int) * 28795900613098626068807152979902312890625 * 73717505569532482736146311628549921 := rfl
  have hBridge21 : ((q11EdgeS004G006082P07U ^ 2) + (q11EdgeS004G006082Y ^ 2)) = N3.frac (44532170056886031173273965588259566768489) (28795900613098626068807152979902312890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G006082P07LogArgument = N3.frac (44532170056886031173273965588259566768489) (28795900613098626068807152979902312890625) := rfl
  have hInt23 : (28795900613098626068807152979902312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (28795900613098626068807152979902312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44532170056886031173273965588259566768489 : Int) * 28795900613098626068807152979902312890625 = (44532170056886031173273965588259566768489 : Int) * 28795900613098626068807152979902312890625 := rfl
  have hBridge26 : ((q11EdgeS004G006082P07U ^ 2) + (q11EdgeS004G006082Y ^ 2)) = q11EdgeS004G006082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G006082P07AtanArgument_exact : q11EdgeS004G006082P07U / q11EdgeS004G006082Y = q11EdgeS004G006082P07AtanArgument := by
  have hBridge1 : q11EdgeS004G006082P07U = N3.frac (183075536161586946067) (169693549120461930625) := rfl
  have hBridge2 : q11EdgeS004G006082Y = N3.frac (167927741535000000) (271509678592739089) := rfl
  have hInt3 : (169693549120461930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (104954838459375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (167927741535000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (183075536161586946067 : Int) * 271509678592739089 * (104954838459375000000 : Int) = (183075536161586946067 : Int) * 169693549120461930625 * (167927741535000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G006082P07U / q11EdgeS004G006082Y) = N3.frac (183075536161586946067) (104954838459375000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G006082P07AtanArgument = N3.frac (183075536161586946067) (104954838459375000000) := rfl
  have hInt10 : (104954838459375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (104954838459375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (183075536161586946067 : Int) * 104954838459375000000 = (183075536161586946067 : Int) * 104954838459375000000 := rfl
  have hBridge13 : (q11EdgeS004G006082P07U / q11EdgeS004G006082Y) = q11EdgeS004G006082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G006082P07LogK : Int := 1
def q11EdgeS004G006082P07LogDown : Rat := ((850184188463 : Rat) / 1099511627776)
def q11EdgeS004G006082P07LogUp : Rat := ((53136511779 : Rat) / 68719476736)
def q11EdgeS004G006082P07LogY : Rat := ((-249327439313 : Rat) / 1949695816239)
theorem q11EdgeS004G006082P07LogK_exact : logRed q11EdgeS004G006082P07LogArgument = q11EdgeS004G006082P07LogK := by
  have hBridge1 : q11EdgeS004G006082P07LogArgument = N3.frac (44532170056886031173273965588259566768489) (28795900613098626068807152979902312890625) := rfl
  have hInt2 : (28795900613098626068807152979902312890625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7406031369148548906641272462791953216966 : Int) * 44532170056886031173273965588259566768489 + (11453249988907581783436994125181672062263 : Int) * 28795900613098626068807152979902312890625 = 1 := rfl
  have hBridge4 : q11EdgeS004G006082P07LogArgument.num = (44532170056886031173273965588259566768489 : Int) ∧ q11EdgeS004G006082P07LogArgument.den = (28795900613098626068807152979902312890625 : Nat) := N3.canonical hInt2 (-7406031369148548906641272462791953216966) (11453249988907581783436994125181672062263) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 44532170056886031173273965588259566768489 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (44532170056886031173273965588259566768489 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 44532170056886031173273965588259566768489 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 28795900613098626068807152979902312890625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (28795900613098626068807152979902312890625 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 28795900613098626068807152979902312890625 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (28795900613098626068807152979902312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (57591801226197252137614305959804625781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44532170056886031173273965588259566768489 : Int) * 1 * (57591801226197252137614305959804625781250 : Int) = (44532170056886031173273965588259566768489 : Int) * 28795900613098626068807152979902312890625 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G006082P07LogArgument / pow2z (1 : Int)) = N3.frac (44532170056886031173273965588259566768489) (57591801226197252137614305959804625781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (57591801226197252137614305959804625781250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57591801226197252137614305959804625781249 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (44532170056886031173273965588259566768489 : Int) * 3 ≤ (4 : Int) * 57591801226197252137614305959804625781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96770694734130915030635327074439802819533 rfl
  have hBridge42 : (q11EdgeS004G006082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (57591801226197252137614305959804625781250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57591801226197252137614305959804625781249 rfl
  have hInt45 : (2 : Int) * 57591801226197252137614305959804625781250 ≤ (44532170056886031173273965588259566768489 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18412907718263589244593284845169448742967 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G006082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G006082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G006082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 44532170056886031173273965588259566768489 : Int) - (Nat.log2 28795900613098626068807152979902312890625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G006082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G006082P07LogDown_exact : rdn (q11EdgeS004G006082P07LogArgument / pow2z q11EdgeS004G006082P07LogK) = q11EdgeS004G006082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G006082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G006082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G006082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P07LogArgument = N3.frac (44532170056886031173273965588259566768489) (28795900613098626068807152979902312890625) := rfl
  have hInt10 : (28795900613098626068807152979902312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57591801226197252137614305959804625781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44532170056886031173273965588259566768489 : Int) * 1 * (57591801226197252137614305959804625781250 : Int) = (44532170056886031173273965588259566768489 : Int) * 28795900613098626068807152979902312890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P07LogArgument / pow2z q11EdgeS004G006082P07LogK) = N3.frac (44532170056886031173273965588259566768489) (57591801226197252137614305959804625781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (57591801226197252137614305959804625781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (850184188463 : Int) * 57591801226197252137614305959804625781250 ≤ (44532170056886031173273965588259566768489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27487548864526301814405584560457922231714 rfl
  have hInt18 : (44532170056886031173273965588259566768489 : Int) * 1099511627776 < ((850184188463 : Int)+1) * 57591801226197252137614305959804625781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30104252361670950323208721399346703549535 rfl
  have hBridge19 : (rdn (q11EdgeS004G006082P07LogArgument / pow2z q11EdgeS004G006082P07LogK)) = N3.frac (850184188463) 1099511627776 := root129_rdn_cert (850184188463 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G006082P07LogDown = N3.frac (850184188463) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (850184188463 : Int) * 1099511627776 = (850184188463 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G006082P07LogArgument / pow2z q11EdgeS004G006082P07LogK)) = q11EdgeS004G006082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G006082P07LogUp_exact : rup (q11EdgeS004G006082P07LogArgument / pow2z q11EdgeS004G006082P07LogK) = q11EdgeS004G006082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G006082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G006082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G006082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P07LogArgument = N3.frac (44532170056886031173273965588259566768489) (28795900613098626068807152979902312890625) := rfl
  have hInt10 : (28795900613098626068807152979902312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57591801226197252137614305959804625781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44532170056886031173273965588259566768489 : Int) * 1 * (57591801226197252137614305959804625781250 : Int) = (44532170056886031173273965588259566768489 : Int) * 28795900613098626068807152979902312890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P07LogArgument / pow2z q11EdgeS004G006082P07LogK) = N3.frac (44532170056886031173273965588259566768489) (57591801226197252137614305959804625781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (57591801226197252137614305959804625781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((850184188464 : Int)-1) * 57591801226197252137614305959804625781250 < (44532170056886031173273965588259566768489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27487548864526301814405584560457922231713 rfl
  have hInt18 : (44532170056886031173273965588259566768489 : Int) * 1099511627776 ≤ (850184188464 : Int) * 57591801226197252137614305959804625781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30104252361670950323208721399346703549536 rfl
  have hBridge19 : (rup (q11EdgeS004G006082P07LogArgument / pow2z q11EdgeS004G006082P07LogK)) = N3.frac (850184188464) 1099511627776 := root129_rup_cert (850184188464 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G006082P07LogUp = N3.frac (53136511779) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (850184188464 : Int) * 68719476736 = (53136511779 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G006082P07LogArgument / pow2z q11EdgeS004G006082P07LogK)) = q11EdgeS004G006082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G006082P07LogY_exact : logCoordinate q11EdgeS004G006082P07LogDown = q11EdgeS004G006082P07LogY := by
  have hBridge1 : q11EdgeS004G006082P07LogDown = N3.frac (850184188463) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((850184188463 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-249327439313 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G006082P07LogDown - (1 : Rat)) = N3.frac (-249327439313) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((850184188463 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1949695816239 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G006082P07LogDown + (1 : Rat)) = N3.frac (1949695816239) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1949695816239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1949695816239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-249327439313 : Int) * 1099511627776 * (1949695816239 : Int) = (-249327439313 : Int) * 1099511627776 * (1949695816239 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G006082P07LogDown - (1 : Rat)) / (q11EdgeS004G006082P07LogDown + (1 : Rat))) = N3.frac (-249327439313) (1949695816239) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G006082P07LogDown = ((q11EdgeS004G006082P07LogDown - (1 : Rat)) / (q11EdgeS004G006082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G006082P07LogDown = N3.frac (-249327439313) (1949695816239) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G006082P07LogY = N3.frac (-249327439313) (1949695816239) := rfl
  have hInt23 : (1949695816239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1949695816239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-249327439313 : Int) * 1949695816239 = (-249327439313 : Int) * 1949695816239 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G006082P07LogDown = q11EdgeS004G006082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G006082P07LogH0 : Rat := ((307265402183644852710154902550445050834617335170382414498490959171037866570314790719067238431335460722293536567464010448840332 : Rat) / 305583096315699345121234046674122937192909188983195565400765591743301700233584568750744792153446104052565032714071862780596385)
def q11EdgeS004G006082P07LogH1 : Rat := ((27062306373157516689027789528883249864307223149092449841619146277752381196253958029131750805140497163 : Rat) / 80388811430483973941053980026705961409847934321869538468904786719183801329648116540159286368331869185)
def q11EdgeS004G006082P07LogH2 : Rat := ((4279569530075722846400143510221931456603393041626528915699655974092843391072 : Rat) / 21147638992863712080990669298885696247765566026450996302992946408422024325985)
def q11EdgeS004G006082P07LogH3 : Rat := ((160998626371171950196950953757982927835975545667575 : Rat) / 1112648954535730105222938333328577967286107986697357)
def q11EdgeS004G006082P07LogH4 : Rat := ((4708214342489762699818228 : Rat) / 41814451534458465017156331)
def q11EdgeS004G006082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G006082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G006082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G006082P07LogP1 : Rat := ((62164171994377697911969 : Rat) / 3801313775859860456105121)
def q11EdgeS004G006082P07LogP2 : Rat := ((3864384279746572491958973830105077742473456961 : Rat) / 14449986422541949418479718614656856718001402424641)
def q11EdgeS004G006082P07LogP3 : Rat := ((240226249018535312995632939573094385333903819918557191233574888266209 : Rat) / 54928932448996654755819920256845964279910561107664925462319341320576686561)
def q11EdgeS004G006082P07LogP4 : Rat := ((14933465861552435843677595249810790736384823480463565277816210424423979401016285617919355521 : Rat) / 208802107611646685561179168900534964700903725511349450568583861608269613843241861143270873683978881)
def q11EdgeS004G006082P07LogP5 : Rat := ((928326540289713352510393227248518251909648729214324126524845029414800505936134745846705103423529744384511872130849 : Rat) / 793722328092725571743465056296423213488075815540767702339650887644939481126193685066869590008950919617052033023563279949601)
def q11EdgeS004G006082P07LogP6 : Rat := ((57708650717515338430307266736822330359662507209798237761622788435211661556023376857450816090590792269015215066794826946410018790051231681 : Rat) / 3017187619986437636217813989984376027816341321561257866917351068824991279415181437656399147411012986564761598019094631769031894459564568429638006721)
theorem q11EdgeS004G006082P07LogH6_exact : hsum (q11EdgeS004G006082P07LogY ^ 2) 6 0 = q11EdgeS004G006082P07LogH6 := by
  have hBridge1 : q11EdgeS004G006082P07LogY = N3.frac (-249327439313) (1949695816239) := rfl
  have hInt2 : (1949695816239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1949695816239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3801313775859860456105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-249327439313 : Int) * (-249327439313 : Int) * (3801313775859860456105121 : Int) = (62164171994377697911969 : Int) * 1949695816239 * 1949695816239 := rfl
  have hBridge6 : (q11EdgeS004G006082P07LogY * q11EdgeS004G006082P07LogY) = N3.frac (62164171994377697911969) (3801313775859860456105121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P07LogY ^ 2) = (q11EdgeS004G006082P07LogY * q11EdgeS004G006082P07LogY) := pow_two q11EdgeS004G006082P07LogY
  have hBridge8 : (q11EdgeS004G006082P07LogY ^ 2) = N3.frac (62164171994377697911969) (3801313775859860456105121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G006082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G006082P07LogH5_exact : hsum (q11EdgeS004G006082P07LogY ^ 2) 5 1 = q11EdgeS004G006082P07LogH5 := by
  have hBridge1 : q11EdgeS004G006082P07LogY = N3.frac (-249327439313) (1949695816239) := rfl
  have hInt2 : (1949695816239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1949695816239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3801313775859860456105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-249327439313 : Int) * (-249327439313 : Int) * (3801313775859860456105121 : Int) = (62164171994377697911969 : Int) * 1949695816239 * 1949695816239 := rfl
  have hBridge6 : (q11EdgeS004G006082P07LogY * q11EdgeS004G006082P07LogY) = N3.frac (62164171994377697911969) (3801313775859860456105121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P07LogY ^ 2) = (q11EdgeS004G006082P07LogY * q11EdgeS004G006082P07LogY) := pow_two q11EdgeS004G006082P07LogY
  have hBridge8 : (q11EdgeS004G006082P07LogY ^ 2) = N3.frac (62164171994377697911969) (3801313775859860456105121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3801313775859860456105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (62164171994377697911969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3801313775859860456105121 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G006082P07LogY ^ 2) * q11EdgeS004G006082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G006082P07LogY ^ 2) * q11EdgeS004G006082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G006082P07LogY ^ 2) * q11EdgeS004G006082P07LogH6)) = q11EdgeS004G006082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082P07LogY ^ 2) 5 0 q11EdgeS004G006082P07LogH6 q11EdgeS004G006082P07LogH5 q11EdgeS004G006082P07LogH6_exact hBridge32
theorem q11EdgeS004G006082P07LogH4_exact : hsum (q11EdgeS004G006082P07LogY ^ 2) 4 2 = q11EdgeS004G006082P07LogH4 := by
  have hBridge1 : q11EdgeS004G006082P07LogY = N3.frac (-249327439313) (1949695816239) := rfl
  have hInt2 : (1949695816239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1949695816239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3801313775859860456105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-249327439313 : Int) * (-249327439313 : Int) * (3801313775859860456105121 : Int) = (62164171994377697911969 : Int) * 1949695816239 * 1949695816239 := rfl
  have hBridge6 : (q11EdgeS004G006082P07LogY * q11EdgeS004G006082P07LogY) = N3.frac (62164171994377697911969) (3801313775859860456105121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P07LogY ^ 2) = (q11EdgeS004G006082P07LogY * q11EdgeS004G006082P07LogY) := pow_two q11EdgeS004G006082P07LogY
  have hBridge8 : (q11EdgeS004G006082P07LogY ^ 2) = N3.frac (62164171994377697911969) (3801313775859860456105121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P07LogH4 = N3.frac (4708214342489762699818228) (41814451534458465017156331) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3801313775859860456105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41814451534458465017156331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (62164171994377697911969 : Int) * (1 : Int) * (41814451534458465017156331 : Int) = (62164171994377697911969 : Int) * 3801313775859860456105121 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G006082P07LogY ^ 2) * q11EdgeS004G006082P07LogH5) = N3.frac (62164171994377697911969) (41814451534458465017156331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41814451534458465017156331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (41814451534458465017156331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41814451534458465017156331 + (62164171994377697911969 : Int) * 9) * (41814451534458465017156331 : Int) = (4708214342489762699818228 : Int) * 9 * 41814451534458465017156331 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G006082P07LogY ^ 2) * q11EdgeS004G006082P07LogH5)) = N3.frac (4708214342489762699818228) (41814451534458465017156331) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41814451534458465017156331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41814451534458465017156331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4708214342489762699818228 : Int) * 41814451534458465017156331 = (4708214342489762699818228 : Int) * 41814451534458465017156331 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G006082P07LogY ^ 2) * q11EdgeS004G006082P07LogH5)) = q11EdgeS004G006082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082P07LogY ^ 2) 4 1 q11EdgeS004G006082P07LogH5 q11EdgeS004G006082P07LogH4 q11EdgeS004G006082P07LogH5_exact hBridge32
theorem q11EdgeS004G006082P07LogH3_exact : hsum (q11EdgeS004G006082P07LogY ^ 2) 3 3 = q11EdgeS004G006082P07LogH3 := by
  have hBridge1 : q11EdgeS004G006082P07LogY = N3.frac (-249327439313) (1949695816239) := rfl
  have hInt2 : (1949695816239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1949695816239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3801313775859860456105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-249327439313 : Int) * (-249327439313 : Int) * (3801313775859860456105121 : Int) = (62164171994377697911969 : Int) * 1949695816239 * 1949695816239 := rfl
  have hBridge6 : (q11EdgeS004G006082P07LogY * q11EdgeS004G006082P07LogY) = N3.frac (62164171994377697911969) (3801313775859860456105121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P07LogY ^ 2) = (q11EdgeS004G006082P07LogY * q11EdgeS004G006082P07LogY) := pow_two q11EdgeS004G006082P07LogY
  have hBridge8 : (q11EdgeS004G006082P07LogY ^ 2) = N3.frac (62164171994377697911969) (3801313775859860456105121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P07LogH3 = N3.frac (160998626371171950196950953757982927835975545667575) (1112648954535730105222938333328577967286107986697357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082P07LogH4 = N3.frac (4708214342489762699818228) (41814451534458465017156331) := rfl
  have hInt19 : (3801313775859860456105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (41814451534458465017156331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (158949850647961443603276904761225423898015426671051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (62164171994377697911969 : Int) * (4708214342489762699818228 : Int) * (158949850647961443603276904761225423898015426671051 : Int) = (292682246172929513382006999536786276851445570932 : Int) * 3801313775859860456105121 * 41814451534458465017156331 := rfl
  have hBridge23 : ((q11EdgeS004G006082P07LogY ^ 2) * q11EdgeS004G006082P07LogH4) = N3.frac (292682246172929513382006999536786276851445570932) (158949850647961443603276904761225423898015426671051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (158949850647961443603276904761225423898015426671051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1112648954535730105222938333328577967286107986697357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 158949850647961443603276904761225423898015426671051 + (292682246172929513382006999536786276851445570932 : Int) * 7) * (1112648954535730105222938333328577967286107986697357 : Int) = (160998626371171950196950953757982927835975545667575 : Int) * 7 * 158949850647961443603276904761225423898015426671051 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G006082P07LogY ^ 2) * q11EdgeS004G006082P07LogH4)) = N3.frac (160998626371171950196950953757982927835975545667575) (1112648954535730105222938333328577967286107986697357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1112648954535730105222938333328577967286107986697357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1112648954535730105222938333328577967286107986697357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (160998626371171950196950953757982927835975545667575 : Int) * 1112648954535730105222938333328577967286107986697357 = (160998626371171950196950953757982927835975545667575 : Int) * 1112648954535730105222938333328577967286107986697357 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G006082P07LogY ^ 2) * q11EdgeS004G006082P07LogH4)) = q11EdgeS004G006082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082P07LogY ^ 2) 3 2 q11EdgeS004G006082P07LogH4 q11EdgeS004G006082P07LogH3 q11EdgeS004G006082P07LogH4_exact hBridge32
theorem q11EdgeS004G006082P07LogH2_exact : hsum (q11EdgeS004G006082P07LogY ^ 2) 2 4 = q11EdgeS004G006082P07LogH2 := by
  have hBridge1 : q11EdgeS004G006082P07LogY = N3.frac (-249327439313) (1949695816239) := rfl
  have hInt2 : (1949695816239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1949695816239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3801313775859860456105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-249327439313 : Int) * (-249327439313 : Int) * (3801313775859860456105121 : Int) = (62164171994377697911969 : Int) * 1949695816239 * 1949695816239 := rfl
  have hBridge6 : (q11EdgeS004G006082P07LogY * q11EdgeS004G006082P07LogY) = N3.frac (62164171994377697911969) (3801313775859860456105121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P07LogY ^ 2) = (q11EdgeS004G006082P07LogY * q11EdgeS004G006082P07LogY) := pow_two q11EdgeS004G006082P07LogY
  have hBridge8 : (q11EdgeS004G006082P07LogY ^ 2) = N3.frac (62164171994377697911969) (3801313775859860456105121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P07LogH2 = N3.frac (4279569530075722846400143510221931456603393041626528915699655974092843391072) (21147638992863712080990669298885696247765566026450996302992946408422024325985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082P07LogH3 = N3.frac (160998626371171950196950953757982927835975545667575) (1112648954535730105222938333328577967286107986697357) := rfl
  have hInt19 : (3801313775859860456105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1112648954535730105222938333328577967286107986697357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4229527798572742416198133859777139249553113205290199260598589281684404865197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (62164171994377697911969 : Int) * (160998626371171950196950953757982927835975545667575 : Int) * (4229527798572742416198133859777139249553113205290199260598589281684404865197 : Int) = (10008346300596086040401930088958441410055967267265931020213338481687705175 : Int) * 3801313775859860456105121 * 1112648954535730105222938333328577967286107986697357 := rfl
  have hBridge23 : ((q11EdgeS004G006082P07LogY ^ 2) * q11EdgeS004G006082P07LogH3) = N3.frac (10008346300596086040401930088958441410055967267265931020213338481687705175) (4229527798572742416198133859777139249553113205290199260598589281684404865197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4229527798572742416198133859777139249553113205290199260598589281684404865197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21147638992863712080990669298885696247765566026450996302992946408422024325985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4229527798572742416198133859777139249553113205290199260598589281684404865197 + (10008346300596086040401930088958441410055967267265931020213338481687705175 : Int) * 5) * (21147638992863712080990669298885696247765566026450996302992946408422024325985 : Int) = (4279569530075722846400143510221931456603393041626528915699655974092843391072 : Int) * 5 * 4229527798572742416198133859777139249553113205290199260598589281684404865197 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G006082P07LogY ^ 2) * q11EdgeS004G006082P07LogH3)) = N3.frac (4279569530075722846400143510221931456603393041626528915699655974092843391072) (21147638992863712080990669298885696247765566026450996302992946408422024325985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21147638992863712080990669298885696247765566026450996302992946408422024325985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21147638992863712080990669298885696247765566026450996302992946408422024325985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4279569530075722846400143510221931456603393041626528915699655974092843391072 : Int) * 21147638992863712080990669298885696247765566026450996302992946408422024325985 = (4279569530075722846400143510221931456603393041626528915699655974092843391072 : Int) * 21147638992863712080990669298885696247765566026450996302992946408422024325985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G006082P07LogY ^ 2) * q11EdgeS004G006082P07LogH3)) = q11EdgeS004G006082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082P07LogY ^ 2) 2 3 q11EdgeS004G006082P07LogH3 q11EdgeS004G006082P07LogH2 q11EdgeS004G006082P07LogH3_exact hBridge32
theorem q11EdgeS004G006082P07LogH1_exact : hsum (q11EdgeS004G006082P07LogY ^ 2) 1 5 = q11EdgeS004G006082P07LogH1 := by
  have hBridge1 : q11EdgeS004G006082P07LogY = N3.frac (-249327439313) (1949695816239) := rfl
  have hInt2 : (1949695816239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1949695816239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3801313775859860456105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-249327439313 : Int) * (-249327439313 : Int) * (3801313775859860456105121 : Int) = (62164171994377697911969 : Int) * 1949695816239 * 1949695816239 := rfl
  have hBridge6 : (q11EdgeS004G006082P07LogY * q11EdgeS004G006082P07LogY) = N3.frac (62164171994377697911969) (3801313775859860456105121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P07LogY ^ 2) = (q11EdgeS004G006082P07LogY * q11EdgeS004G006082P07LogY) := pow_two q11EdgeS004G006082P07LogY
  have hBridge8 : (q11EdgeS004G006082P07LogY ^ 2) = N3.frac (62164171994377697911969) (3801313775859860456105121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P07LogH1 = N3.frac (27062306373157516689027789528883249864307223149092449841619146277752381196253958029131750805140497163) (80388811430483973941053980026705961409847934321869538468904786719183801329648116540159286368331869185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082P07LogH2 = N3.frac (4279569530075722846400143510221931456603393041626528915699655974092843391072) (21147638992863712080990669298885696247765566026450996302992946408422024325985) := rfl
  have hInt19 : (3801313775859860456105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21147638992863712080990669298885696247765566026450996302992946408422024325985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (80388811430483973941053980026705961409847934321869538468904786719183801329648116540159286368331869185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (62164171994377697911969 : Int) * (4279569530075722846400143510221931456603393041626528915699655974092843391072 : Int) * (80388811430483973941053980026705961409847934321869538468904786719183801329648116540159286368331869185 : Int) = (266035896329525375343129519981262727691245041802603685317550704691114086371252515745322015696540768 : Int) * 3801313775859860456105121 * 21147638992863712080990669298885696247765566026450996302992946408422024325985 := rfl
  have hBridge23 : ((q11EdgeS004G006082P07LogY ^ 2) * q11EdgeS004G006082P07LogH2) = N3.frac (266035896329525375343129519981262727691245041802603685317550704691114086371252515745322015696540768) (80388811430483973941053980026705961409847934321869538468904786719183801329648116540159286368331869185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (80388811430483973941053980026705961409847934321869538468904786719183801329648116540159286368331869185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (80388811430483973941053980026705961409847934321869538468904786719183801329648116540159286368331869185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 80388811430483973941053980026705961409847934321869538468904786719183801329648116540159286368331869185 + (266035896329525375343129519981262727691245041802603685317550704691114086371252515745322015696540768 : Int) * 3) * (80388811430483973941053980026705961409847934321869538468904786719183801329648116540159286368331869185 : Int) = (27062306373157516689027789528883249864307223149092449841619146277752381196253958029131750805140497163 : Int) * 3 * 80388811430483973941053980026705961409847934321869538468904786719183801329648116540159286368331869185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G006082P07LogY ^ 2) * q11EdgeS004G006082P07LogH2)) = N3.frac (27062306373157516689027789528883249864307223149092449841619146277752381196253958029131750805140497163) (80388811430483973941053980026705961409847934321869538468904786719183801329648116540159286368331869185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (80388811430483973941053980026705961409847934321869538468904786719183801329648116540159286368331869185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (80388811430483973941053980026705961409847934321869538468904786719183801329648116540159286368331869185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27062306373157516689027789528883249864307223149092449841619146277752381196253958029131750805140497163 : Int) * 80388811430483973941053980026705961409847934321869538468904786719183801329648116540159286368331869185 = (27062306373157516689027789528883249864307223149092449841619146277752381196253958029131750805140497163 : Int) * 80388811430483973941053980026705961409847934321869538468904786719183801329648116540159286368331869185 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G006082P07LogY ^ 2) * q11EdgeS004G006082P07LogH2)) = q11EdgeS004G006082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082P07LogY ^ 2) 1 4 q11EdgeS004G006082P07LogH2 q11EdgeS004G006082P07LogH1 q11EdgeS004G006082P07LogH2_exact hBridge32
theorem q11EdgeS004G006082P07LogH0_exact : hsum (q11EdgeS004G006082P07LogY ^ 2) 0 6 = q11EdgeS004G006082P07LogH0 := by
  have hBridge1 : q11EdgeS004G006082P07LogY = N3.frac (-249327439313) (1949695816239) := rfl
  have hInt2 : (1949695816239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1949695816239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3801313775859860456105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-249327439313 : Int) * (-249327439313 : Int) * (3801313775859860456105121 : Int) = (62164171994377697911969 : Int) * 1949695816239 * 1949695816239 := rfl
  have hBridge6 : (q11EdgeS004G006082P07LogY * q11EdgeS004G006082P07LogY) = N3.frac (62164171994377697911969) (3801313775859860456105121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P07LogY ^ 2) = (q11EdgeS004G006082P07LogY * q11EdgeS004G006082P07LogY) := pow_two q11EdgeS004G006082P07LogY
  have hBridge8 : (q11EdgeS004G006082P07LogY ^ 2) = N3.frac (62164171994377697911969) (3801313775859860456105121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P07LogH0 = N3.frac (307265402183644852710154902550445050834617335170382414498490959171037866570314790719067238431335460722293536567464010448840332) (305583096315699345121234046674122937192909188983195565400765591743301700233584568750744792153446104052565032714071862780596385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082P07LogH1 = N3.frac (27062306373157516689027789528883249864307223149092449841619146277752381196253958029131750805140497163) (80388811430483973941053980026705961409847934321869538468904786719183801329648116540159286368331869185) := rfl
  have hInt19 : (3801313775859860456105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (80388811430483973941053980026705961409847934321869538468904786719183801329648116540159286368331869185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (305583096315699345121234046674122937192909188983195565400765591743301700233584568750744792153446104052565032714071862780596385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (62164171994377697911969 : Int) * (27062306373157516689027789528883249864307223149092449841619146277752381196253958029131750805140497163 : Int) * (305583096315699345121234046674122937192909188983195565400765591743301700233584568750744792153446104052565032714071862780596385 : Int) = (1682305867945507588920855876322113641708146187186849097725367427736166336730221968322446277889356669728503853392147668243947 : Int) * 3801313775859860456105121 * 80388811430483973941053980026705961409847934321869538468904786719183801329648116540159286368331869185 := rfl
  have hBridge23 : ((q11EdgeS004G006082P07LogY ^ 2) * q11EdgeS004G006082P07LogH1) = N3.frac (1682305867945507588920855876322113641708146187186849097725367427736166336730221968322446277889356669728503853392147668243947) (305583096315699345121234046674122937192909188983195565400765591743301700233584568750744792153446104052565032714071862780596385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (305583096315699345121234046674122937192909188983195565400765591743301700233584568750744792153446104052565032714071862780596385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (305583096315699345121234046674122937192909188983195565400765591743301700233584568750744792153446104052565032714071862780596385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 305583096315699345121234046674122937192909188983195565400765591743301700233584568750744792153446104052565032714071862780596385 + (1682305867945507588920855876322113641708146187186849097725367427736166336730221968322446277889356669728503853392147668243947 : Int) * 1) * (305583096315699345121234046674122937192909188983195565400765591743301700233584568750744792153446104052565032714071862780596385 : Int) = (307265402183644852710154902550445050834617335170382414498490959171037866570314790719067238431335460722293536567464010448840332 : Int) * 1 * 305583096315699345121234046674122937192909188983195565400765591743301700233584568750744792153446104052565032714071862780596385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G006082P07LogY ^ 2) * q11EdgeS004G006082P07LogH1)) = N3.frac (307265402183644852710154902550445050834617335170382414498490959171037866570314790719067238431335460722293536567464010448840332) (305583096315699345121234046674122937192909188983195565400765591743301700233584568750744792153446104052565032714071862780596385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (305583096315699345121234046674122937192909188983195565400765591743301700233584568750744792153446104052565032714071862780596385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (305583096315699345121234046674122937192909188983195565400765591743301700233584568750744792153446104052565032714071862780596385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (307265402183644852710154902550445050834617335170382414498490959171037866570314790719067238431335460722293536567464010448840332 : Int) * 305583096315699345121234046674122937192909188983195565400765591743301700233584568750744792153446104052565032714071862780596385 = (307265402183644852710154902550445050834617335170382414498490959171037866570314790719067238431335460722293536567464010448840332 : Int) * 305583096315699345121234046674122937192909188983195565400765591743301700233584568750744792153446104052565032714071862780596385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G006082P07LogY ^ 2) * q11EdgeS004G006082P07LogH1)) = q11EdgeS004G006082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082P07LogY ^ 2) 0 5 q11EdgeS004G006082P07LogH1 q11EdgeS004G006082P07LogH0 q11EdgeS004G006082P07LogH1_exact hBridge32
theorem q11EdgeS004G006082P07LogP0_exact : (q11EdgeS004G006082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G006082P07LogP0 := by
  have hBridge1 : q11EdgeS004G006082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G006082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G006082P07LogP1_exact : (q11EdgeS004G006082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G006082P07LogP1 := by
  have hBridge1 : q11EdgeS004G006082P07LogP1 = N3.frac (62164171994377697911969) (3801313775859860456105121) := rfl
  have hBridge2 : q11EdgeS004G006082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G006082P07LogY = N3.frac (-249327439313) (1949695816239) := rfl
  have hInt4 : (1949695816239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1949695816239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3801313775859860456105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-249327439313 : Int) * (-249327439313 : Int) * (3801313775859860456105121 : Int) = (62164171994377697911969 : Int) * 1949695816239 * 1949695816239 := rfl
  have hBridge8 : (q11EdgeS004G006082P07LogY * q11EdgeS004G006082P07LogY) = N3.frac (62164171994377697911969) (3801313775859860456105121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P07LogY ^ 2) = (q11EdgeS004G006082P07LogY * q11EdgeS004G006082P07LogY) := pow_two q11EdgeS004G006082P07LogY
  have hBridge10 : (q11EdgeS004G006082P07LogY ^ 2) = N3.frac (62164171994377697911969) (3801313775859860456105121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3801313775859860456105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3801313775859860456105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (62164171994377697911969 : Int) * (3801313775859860456105121 : Int) = (62164171994377697911969 : Int) * 1 * 3801313775859860456105121 := rfl
  have hBridge15 : (q11EdgeS004G006082P07LogP0 * (q11EdgeS004G006082P07LogY ^ 2)) = N3.frac (62164171994377697911969) (3801313775859860456105121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3801313775859860456105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3801313775859860456105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62164171994377697911969 : Int) * 3801313775859860456105121 = (62164171994377697911969 : Int) * 3801313775859860456105121 := rfl
  have hBridge19 : (q11EdgeS004G006082P07LogP0 * (q11EdgeS004G006082P07LogY ^ 2)) = q11EdgeS004G006082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P07LogY ^ 2) 0 q11EdgeS004G006082P07LogP0 q11EdgeS004G006082P07LogP1 q11EdgeS004G006082P07LogP0_exact hBridge19
theorem q11EdgeS004G006082P07LogP2_exact : (q11EdgeS004G006082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G006082P07LogP2 := by
  have hBridge1 : q11EdgeS004G006082P07LogP2 = N3.frac (3864384279746572491958973830105077742473456961) (14449986422541949418479718614656856718001402424641) := rfl
  have hBridge2 : q11EdgeS004G006082P07LogP1 = N3.frac (62164171994377697911969) (3801313775859860456105121) := rfl
  have hBridge3 : q11EdgeS004G006082P07LogY = N3.frac (-249327439313) (1949695816239) := rfl
  have hInt4 : (1949695816239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1949695816239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3801313775859860456105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-249327439313 : Int) * (-249327439313 : Int) * (3801313775859860456105121 : Int) = (62164171994377697911969 : Int) * 1949695816239 * 1949695816239 := rfl
  have hBridge8 : (q11EdgeS004G006082P07LogY * q11EdgeS004G006082P07LogY) = N3.frac (62164171994377697911969) (3801313775859860456105121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P07LogY ^ 2) = (q11EdgeS004G006082P07LogY * q11EdgeS004G006082P07LogY) := pow_two q11EdgeS004G006082P07LogY
  have hBridge10 : (q11EdgeS004G006082P07LogY ^ 2) = N3.frac (62164171994377697911969) (3801313775859860456105121) := hBridge9.trans hBridge8
  have hInt11 : (3801313775859860456105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3801313775859860456105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14449986422541949418479718614656856718001402424641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (62164171994377697911969 : Int) * (62164171994377697911969 : Int) * (14449986422541949418479718614656856718001402424641 : Int) = (3864384279746572491958973830105077742473456961 : Int) * 3801313775859860456105121 * 3801313775859860456105121 := rfl
  have hBridge15 : (q11EdgeS004G006082P07LogP1 * (q11EdgeS004G006082P07LogY ^ 2)) = N3.frac (3864384279746572491958973830105077742473456961) (14449986422541949418479718614656856718001402424641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14449986422541949418479718614656856718001402424641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14449986422541949418479718614656856718001402424641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3864384279746572491958973830105077742473456961 : Int) * 14449986422541949418479718614656856718001402424641 = (3864384279746572491958973830105077742473456961 : Int) * 14449986422541949418479718614656856718001402424641 := rfl
  have hBridge19 : (q11EdgeS004G006082P07LogP1 * (q11EdgeS004G006082P07LogY ^ 2)) = q11EdgeS004G006082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P07LogY ^ 2) 1 q11EdgeS004G006082P07LogP1 q11EdgeS004G006082P07LogP2 q11EdgeS004G006082P07LogP1_exact hBridge19
theorem q11EdgeS004G006082P07LogP3_exact : (q11EdgeS004G006082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G006082P07LogP3 := by
  have hBridge1 : q11EdgeS004G006082P07LogP3 = N3.frac (240226249018535312995632939573094385333903819918557191233574888266209) (54928932448996654755819920256845964279910561107664925462319341320576686561) := rfl
  have hBridge2 : q11EdgeS004G006082P07LogP2 = N3.frac (3864384279746572491958973830105077742473456961) (14449986422541949418479718614656856718001402424641) := rfl
  have hBridge3 : q11EdgeS004G006082P07LogY = N3.frac (-249327439313) (1949695816239) := rfl
  have hInt4 : (1949695816239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1949695816239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3801313775859860456105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-249327439313 : Int) * (-249327439313 : Int) * (3801313775859860456105121 : Int) = (62164171994377697911969 : Int) * 1949695816239 * 1949695816239 := rfl
  have hBridge8 : (q11EdgeS004G006082P07LogY * q11EdgeS004G006082P07LogY) = N3.frac (62164171994377697911969) (3801313775859860456105121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P07LogY ^ 2) = (q11EdgeS004G006082P07LogY * q11EdgeS004G006082P07LogY) := pow_two q11EdgeS004G006082P07LogY
  have hBridge10 : (q11EdgeS004G006082P07LogY ^ 2) = N3.frac (62164171994377697911969) (3801313775859860456105121) := hBridge9.trans hBridge8
  have hInt11 : (14449986422541949418479718614656856718001402424641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3801313775859860456105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (54928932448996654755819920256845964279910561107664925462319341320576686561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3864384279746572491958973830105077742473456961 : Int) * (62164171994377697911969 : Int) * (54928932448996654755819920256845964279910561107664925462319341320576686561 : Int) = (240226249018535312995632939573094385333903819918557191233574888266209 : Int) * 14449986422541949418479718614656856718001402424641 * 3801313775859860456105121 := rfl
  have hBridge15 : (q11EdgeS004G006082P07LogP2 * (q11EdgeS004G006082P07LogY ^ 2)) = N3.frac (240226249018535312995632939573094385333903819918557191233574888266209) (54928932448996654755819920256845964279910561107664925462319341320576686561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (54928932448996654755819920256845964279910561107664925462319341320576686561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (54928932448996654755819920256845964279910561107664925462319341320576686561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (240226249018535312995632939573094385333903819918557191233574888266209 : Int) * 54928932448996654755819920256845964279910561107664925462319341320576686561 = (240226249018535312995632939573094385333903819918557191233574888266209 : Int) * 54928932448996654755819920256845964279910561107664925462319341320576686561 := rfl
  have hBridge19 : (q11EdgeS004G006082P07LogP2 * (q11EdgeS004G006082P07LogY ^ 2)) = q11EdgeS004G006082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P07LogY ^ 2) 2 q11EdgeS004G006082P07LogP2 q11EdgeS004G006082P07LogP3 q11EdgeS004G006082P07LogP2_exact hBridge19
theorem q11EdgeS004G006082P07LogP4_exact : (q11EdgeS004G006082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G006082P07LogP4 := by
  have hBridge1 : q11EdgeS004G006082P07LogP4 = N3.frac (14933465861552435843677595249810790736384823480463565277816210424423979401016285617919355521) (208802107611646685561179168900534964700903725511349450568583861608269613843241861143270873683978881) := rfl
  have hBridge2 : q11EdgeS004G006082P07LogP3 = N3.frac (240226249018535312995632939573094385333903819918557191233574888266209) (54928932448996654755819920256845964279910561107664925462319341320576686561) := rfl
  have hBridge3 : q11EdgeS004G006082P07LogY = N3.frac (-249327439313) (1949695816239) := rfl
  have hInt4 : (1949695816239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1949695816239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3801313775859860456105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-249327439313 : Int) * (-249327439313 : Int) * (3801313775859860456105121 : Int) = (62164171994377697911969 : Int) * 1949695816239 * 1949695816239 := rfl
  have hBridge8 : (q11EdgeS004G006082P07LogY * q11EdgeS004G006082P07LogY) = N3.frac (62164171994377697911969) (3801313775859860456105121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P07LogY ^ 2) = (q11EdgeS004G006082P07LogY * q11EdgeS004G006082P07LogY) := pow_two q11EdgeS004G006082P07LogY
  have hBridge10 : (q11EdgeS004G006082P07LogY ^ 2) = N3.frac (62164171994377697911969) (3801313775859860456105121) := hBridge9.trans hBridge8
  have hInt11 : (54928932448996654755819920256845964279910561107664925462319341320576686561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3801313775859860456105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (208802107611646685561179168900534964700903725511349450568583861608269613843241861143270873683978881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (240226249018535312995632939573094385333903819918557191233574888266209 : Int) * (62164171994377697911969 : Int) * (208802107611646685561179168900534964700903725511349450568583861608269613843241861143270873683978881 : Int) = (14933465861552435843677595249810790736384823480463565277816210424423979401016285617919355521 : Int) * 54928932448996654755819920256845964279910561107664925462319341320576686561 * 3801313775859860456105121 := rfl
  have hBridge15 : (q11EdgeS004G006082P07LogP3 * (q11EdgeS004G006082P07LogY ^ 2)) = N3.frac (14933465861552435843677595249810790736384823480463565277816210424423979401016285617919355521) (208802107611646685561179168900534964700903725511349450568583861608269613843241861143270873683978881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (208802107611646685561179168900534964700903725511349450568583861608269613843241861143270873683978881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (208802107611646685561179168900534964700903725511349450568583861608269613843241861143270873683978881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14933465861552435843677595249810790736384823480463565277816210424423979401016285617919355521 : Int) * 208802107611646685561179168900534964700903725511349450568583861608269613843241861143270873683978881 = (14933465861552435843677595249810790736384823480463565277816210424423979401016285617919355521 : Int) * 208802107611646685561179168900534964700903725511349450568583861608269613843241861143270873683978881 := rfl
  have hBridge19 : (q11EdgeS004G006082P07LogP3 * (q11EdgeS004G006082P07LogY ^ 2)) = q11EdgeS004G006082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P07LogY ^ 2) 3 q11EdgeS004G006082P07LogP3 q11EdgeS004G006082P07LogP4 q11EdgeS004G006082P07LogP3_exact hBridge19
theorem q11EdgeS004G006082P07LogP5_exact : (q11EdgeS004G006082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G006082P07LogP5 := by
  have hBridge1 : q11EdgeS004G006082P07LogP5 = N3.frac (928326540289713352510393227248518251909648729214324126524845029414800505936134745846705103423529744384511872130849) (793722328092725571743465056296423213488075815540767702339650887644939481126193685066869590008950919617052033023563279949601) := rfl
  have hBridge2 : q11EdgeS004G006082P07LogP4 = N3.frac (14933465861552435843677595249810790736384823480463565277816210424423979401016285617919355521) (208802107611646685561179168900534964700903725511349450568583861608269613843241861143270873683978881) := rfl
  have hBridge3 : q11EdgeS004G006082P07LogY = N3.frac (-249327439313) (1949695816239) := rfl
  have hInt4 : (1949695816239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1949695816239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3801313775859860456105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-249327439313 : Int) * (-249327439313 : Int) * (3801313775859860456105121 : Int) = (62164171994377697911969 : Int) * 1949695816239 * 1949695816239 := rfl
  have hBridge8 : (q11EdgeS004G006082P07LogY * q11EdgeS004G006082P07LogY) = N3.frac (62164171994377697911969) (3801313775859860456105121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P07LogY ^ 2) = (q11EdgeS004G006082P07LogY * q11EdgeS004G006082P07LogY) := pow_two q11EdgeS004G006082P07LogY
  have hBridge10 : (q11EdgeS004G006082P07LogY ^ 2) = N3.frac (62164171994377697911969) (3801313775859860456105121) := hBridge9.trans hBridge8
  have hInt11 : (208802107611646685561179168900534964700903725511349450568583861608269613843241861143270873683978881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3801313775859860456105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (793722328092725571743465056296423213488075815540767702339650887644939481126193685066869590008950919617052033023563279949601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14933465861552435843677595249810790736384823480463565277816210424423979401016285617919355521 : Int) * (62164171994377697911969 : Int) * (793722328092725571743465056296423213488075815540767702339650887644939481126193685066869590008950919617052033023563279949601 : Int) = (928326540289713352510393227248518251909648729214324126524845029414800505936134745846705103423529744384511872130849 : Int) * 208802107611646685561179168900534964700903725511349450568583861608269613843241861143270873683978881 * 3801313775859860456105121 := rfl
  have hBridge15 : (q11EdgeS004G006082P07LogP4 * (q11EdgeS004G006082P07LogY ^ 2)) = N3.frac (928326540289713352510393227248518251909648729214324126524845029414800505936134745846705103423529744384511872130849) (793722328092725571743465056296423213488075815540767702339650887644939481126193685066869590008950919617052033023563279949601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (793722328092725571743465056296423213488075815540767702339650887644939481126193685066869590008950919617052033023563279949601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (793722328092725571743465056296423213488075815540767702339650887644939481126193685066869590008950919617052033023563279949601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (928326540289713352510393227248518251909648729214324126524845029414800505936134745846705103423529744384511872130849 : Int) * 793722328092725571743465056296423213488075815540767702339650887644939481126193685066869590008950919617052033023563279949601 = (928326540289713352510393227248518251909648729214324126524845029414800505936134745846705103423529744384511872130849 : Int) * 793722328092725571743465056296423213488075815540767702339650887644939481126193685066869590008950919617052033023563279949601 := rfl
  have hBridge19 : (q11EdgeS004G006082P07LogP4 * (q11EdgeS004G006082P07LogY ^ 2)) = q11EdgeS004G006082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P07LogY ^ 2) 4 q11EdgeS004G006082P07LogP4 q11EdgeS004G006082P07LogP5 q11EdgeS004G006082P07LogP4_exact hBridge19
theorem q11EdgeS004G006082P07LogP6_exact : (q11EdgeS004G006082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G006082P07LogP6 := by
  have hBridge1 : q11EdgeS004G006082P07LogP6 = N3.frac (57708650717515338430307266736822330359662507209798237761622788435211661556023376857450816090590792269015215066794826946410018790051231681) (3017187619986437636217813989984376027816341321561257866917351068824991279415181437656399147411012986564761598019094631769031894459564568429638006721) := rfl
  have hBridge2 : q11EdgeS004G006082P07LogP5 = N3.frac (928326540289713352510393227248518251909648729214324126524845029414800505936134745846705103423529744384511872130849) (793722328092725571743465056296423213488075815540767702339650887644939481126193685066869590008950919617052033023563279949601) := rfl
  have hBridge3 : q11EdgeS004G006082P07LogY = N3.frac (-249327439313) (1949695816239) := rfl
  have hInt4 : (1949695816239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1949695816239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3801313775859860456105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-249327439313 : Int) * (-249327439313 : Int) * (3801313775859860456105121 : Int) = (62164171994377697911969 : Int) * 1949695816239 * 1949695816239 := rfl
  have hBridge8 : (q11EdgeS004G006082P07LogY * q11EdgeS004G006082P07LogY) = N3.frac (62164171994377697911969) (3801313775859860456105121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P07LogY ^ 2) = (q11EdgeS004G006082P07LogY * q11EdgeS004G006082P07LogY) := pow_two q11EdgeS004G006082P07LogY
  have hBridge10 : (q11EdgeS004G006082P07LogY ^ 2) = N3.frac (62164171994377697911969) (3801313775859860456105121) := hBridge9.trans hBridge8
  have hInt11 : (793722328092725571743465056296423213488075815540767702339650887644939481126193685066869590008950919617052033023563279949601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3801313775859860456105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3017187619986437636217813989984376027816341321561257866917351068824991279415181437656399147411012986564761598019094631769031894459564568429638006721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (928326540289713352510393227248518251909648729214324126524845029414800505936134745846705103423529744384511872130849 : Int) * (62164171994377697911969 : Int) * (3017187619986437636217813989984376027816341321561257866917351068824991279415181437656399147411012986564761598019094631769031894459564568429638006721 : Int) = (57708650717515338430307266736822330359662507209798237761622788435211661556023376857450816090590792269015215066794826946410018790051231681 : Int) * 793722328092725571743465056296423213488075815540767702339650887644939481126193685066869590008950919617052033023563279949601 * 3801313775859860456105121 := rfl
  have hBridge15 : (q11EdgeS004G006082P07LogP5 * (q11EdgeS004G006082P07LogY ^ 2)) = N3.frac (57708650717515338430307266736822330359662507209798237761622788435211661556023376857450816090590792269015215066794826946410018790051231681) (3017187619986437636217813989984376027816341321561257866917351068824991279415181437656399147411012986564761598019094631769031894459564568429638006721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3017187619986437636217813989984376027816341321561257866917351068824991279415181437656399147411012986564761598019094631769031894459564568429638006721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3017187619986437636217813989984376027816341321561257866917351068824991279415181437656399147411012986564761598019094631769031894459564568429638006721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (57708650717515338430307266736822330359662507209798237761622788435211661556023376857450816090590792269015215066794826946410018790051231681 : Int) * 3017187619986437636217813989984376027816341321561257866917351068824991279415181437656399147411012986564761598019094631769031894459564568429638006721 = (57708650717515338430307266736822330359662507209798237761622788435211661556023376857450816090590792269015215066794826946410018790051231681 : Int) * 3017187619986437636217813989984376027816341321561257866917351068824991279415181437656399147411012986564761598019094631769031894459564568429638006721 := rfl
  have hBridge19 : (q11EdgeS004G006082P07LogP5 * (q11EdgeS004G006082P07LogY ^ 2)) = q11EdgeS004G006082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P07LogY ^ 2) 5 q11EdgeS004G006082P07LogP5 q11EdgeS004G006082P07LogP6 q11EdgeS004G006082P07LogP5_exact hBridge19
def q11EdgeS004G006082P07LogPositive : QI := ⟨((239681887411 : Rat) / 549755813888), ((119840943709 : Rat) / 274877906944)⟩
theorem q11EdgeS004G006082P07LogPositive_exact : logPos q11EdgeS004G006082P07LogArgument q11EdgeS004G006082P07LogK = q11EdgeS004G006082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G006082P07LogArgument q11EdgeS004G006082P07LogK q11EdgeS004G006082P07LogDown q11EdgeS004G006082P07LogUp q11EdgeS004G006082P07LogY q11EdgeS004G006082P07LogH0 q11EdgeS004G006082P07LogP6 q11EdgeS004G006082P07LogPositive
    q11EdgeS004G006082P07LogDown_exact q11EdgeS004G006082P07LogUp_exact q11EdgeS004G006082P07LogY_exact q11EdgeS004G006082P07LogH0_exact q11EdgeS004G006082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082P07LogDown = N3.frac (850184188463) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G006082P07LogUp = N3.frac (53136511779) (68719476736) := rfl
  have hBridge6 : q11EdgeS004G006082P07LogY = N3.frac (-249327439313) (1949695816239) := rfl
  have hBridge7 : q11EdgeS004G006082P07LogH0 = N3.frac (307265402183644852710154902550445050834617335170382414498490959171037866570314790719067238431335460722293536567464010448840332) (305583096315699345121234046674122937192909188983195565400765591743301700233584568750744792153446104052565032714071862780596385) := rfl
  have hBridge8 : q11EdgeS004G006082P07LogP6 = N3.frac (57708650717515338430307266736822330359662507209798237761622788435211661556023376857450816090590792269015215066794826946410018790051231681) (3017187619986437636217813989984376027816341321561257866917351068824991279415181437656399147411012986564761598019094631769031894459564568429638006721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (850184188463 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 850184188462 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G006082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1949695816239 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1949695816238 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-249327439313 : Int) * 1 < (0 : Int) * 1949695816239 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 249327439312 rfl
  have hBridge16 : q11EdgeS004G006082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G006082P07LogY) = N3.frac (249327439313) (1949695816239) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-249327439313) (1949695816239))
  have hInt18 : (1949695816239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (305583096315699345121234046674122937192909188983195565400765591743301700233584568750744792153446104052565032714071862780596385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (595794084400078388316262177041261143269761212617594984338610777549462447397755162731318180076791504377460307219092078005318073023787696015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-249327439313 : Int) * (307265402183644852710154902550445050834617335170382414498490959171037866570314790719067238431335460722293536567464010448840332 : Int) * (595794084400078388316262177041261143269761212617594984338610777549462447397755162731318180076791504377460307219092078005318073023787696015 : Int) = (-76609695915927249695235970044475517333109253634271301965874915952796104464535152430314532521955293400782536884696529395494835767956771916 : Int) * 1949695816239 * 305583096315699345121234046674122937192909188983195565400765591743301700233584568750744792153446104052565032714071862780596385 := rfl
  have hBridge22 : (q11EdgeS004G006082P07LogY * q11EdgeS004G006082P07LogH0) = N3.frac (-76609695915927249695235970044475517333109253634271301965874915952796104464535152430314532521955293400782536884696529395494835767956771916) (595794084400078388316262177041261143269761212617594984338610777549462447397755162731318180076791504377460307219092078005318073023787696015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (595794084400078388316262177041261143269761212617594984338610777549462447397755162731318180076791504377460307219092078005318073023787696015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (595794084400078388316262177041261143269761212617594984338610777549462447397755162731318180076791504377460307219092078005318073023787696015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-76609695915927249695235970044475517333109253634271301965874915952796104464535152430314532521955293400782536884696529395494835767956771916 : Int) * (595794084400078388316262177041261143269761212617594984338610777549462447397755162731318180076791504377460307219092078005318073023787696015 : Int) = (-153219391831854499390471940088951034666218507268542603931749831905592208929070304860629065043910586801565073769393058790989671535913543832 : Int) * 1 * 595794084400078388316262177041261143269761212617594984338610777549462447397755162731318180076791504377460307219092078005318073023787696015 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G006082P07LogY * q11EdgeS004G006082P07LogH0)) = N3.frac (-153219391831854499390471940088951034666218507268542603931749831905592208929070304860629065043910586801565073769393058790989671535913543832) (595794084400078388316262177041261143269761212617594984338610777549462447397755162731318180076791504377460307219092078005318073023787696015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1949695816239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3017187619986437636217813989984376027816341321561257866917351068824991279415181437656399147411012986564761598019094631769031894459564568429638006721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5882598079495663277255560595994861390410486161724000626678984826884460439161439091659774626933098648458212004484280713594705779991165243024946843953197062942319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (249327439313 : Int) * (57708650717515338430307266736822330359662507209798237761622788435211661556023376857450816090590792269015215066794826946410018790051231681 : Int) * (5882598079495663277255560595994861390410486161724000626678984826884460439161439091659774626933098648458212004484280713594705779991165243024946843953197062942319 : Int) = (14388350109606419448629091727267973115211991229512395084485350743978073778919313643035397000709099669769480604839930456903381063091688155105430475153 : Int) * 1949695816239 * 3017187619986437636217813989984376027816341321561257866917351068824991279415181437656399147411012986564761598019094631769031894459564568429638006721 := rfl
  have hBridge32 : ((-q11EdgeS004G006082P07LogY) * q11EdgeS004G006082P07LogP6) = N3.frac (14388350109606419448629091727267973115211991229512395084485350743978073778919313643035397000709099669769480604839930456903381063091688155105430475153) (5882598079495663277255560595994861390410486161724000626678984826884460439161439091659774626933098648458212004484280713594705779991165243024946843953197062942319) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1949695816239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1949695816239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3801313775859860456105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-249327439313 : Int) * (-249327439313 : Int) * (3801313775859860456105121 : Int) = (62164171994377697911969 : Int) * 1949695816239 * 1949695816239 := rfl
  have hBridge37 : (q11EdgeS004G006082P07LogY * q11EdgeS004G006082P07LogY) = N3.frac (62164171994377697911969) (3801313775859860456105121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G006082P07LogY ^ 2) = (q11EdgeS004G006082P07LogY * q11EdgeS004G006082P07LogY) := pow_two q11EdgeS004G006082P07LogY
  have hBridge39 : (q11EdgeS004G006082P07LogY ^ 2) = N3.frac (62164171994377697911969) (3801313775859860456105121) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3801313775859860456105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3801313775859860456105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3801313775859860456105121 - (62164171994377697911969 : Int) * 1) * (3801313775859860456105121 : Int) = (3739149603865482758193152 : Int) * 1 * 3801313775859860456105121 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G006082P07LogY ^ 2)) = N3.frac (3739149603865482758193152) (3801313775859860456105121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5882598079495663277255560595994861390410486161724000626678984826884460439161439091659774626933098648458212004484280713594705779991165243024946843953197062942319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3801313775859860456105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5786397960181691185255519469231025518372133522491165249732595144305078418461634257440211949584490233161130394816342934740395947593757586154618969452515455664128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3739149603865482758193152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (14388350109606419448629091727267973115211991229512395084485350743978073778919313643035397000709099669769480604839930456903381063091688155105430475153 : Int) * 3801313775859860456105121 * (5786397960181691185255519469231025518372133522491165249732595144305078418461634257440211949584490233161130394816342934740395947593757586154618969452515455664128 : Int) = (14388350109606419448629091727267973115211991229512395084485350743978073778919313643035397000709099669769480604839930456903381063091688155105430475153 : Int) * 5882598079495663277255560595994861390410486161724000626678984826884460439161439091659774626933098648458212004484280713594705779991165243024946843953197062942319 * (3739149603865482758193152 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G006082P07LogY) * q11EdgeS004G006082P07LogP6) / ((1 : Rat) - (q11EdgeS004G006082P07LogY ^ 2))) = N3.frac (14388350109606419448629091727267973115211991229512395084485350743978073778919313643035397000709099669769480604839930456903381063091688155105430475153) (5786397960181691185255519469231025518372133522491165249732595144305078418461634257440211949584490233161130394816342934740395947593757586154618969452515455664128) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5786397960181691185255519469231025518372133522491165249732595144305078418461634257440211949584490233161130394816342934740395947593757586154618969452515455664128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2893198980090845592627759734615512759186066761245582624866297572152539209230817128720105974792245116580565197408171467370197973796878793077309484726257727832064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (14388350109606419448629091727267973115211991229512395084485350743978073778919313643035397000709099669769480604839930456903381063091688155105430475153 : Int) * (2893198980090845592627759734615512759186066761245582624866297572152539209230817128720105974792245116580565197408171467370197973796878793077309484726257727832064 : Int) = (14388350109606419448629091727267973115211991229512395084485350743978073778919313643035397000709099669769480604839930456903381063091688155105430475153 : Int) * 1 * 5786397960181691185255519469231025518372133522491165249732595144305078418461634257440211949584490233161130394816342934740395947593757586154618969452515455664128 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G006082P07LogY) * q11EdgeS004G006082P07LogP6) / ((1 : Rat) - (q11EdgeS004G006082P07LogY ^ 2)))) = N3.frac (14388350109606419448629091727267973115211991229512395084485350743978073778919313643035397000709099669769480604839930456903381063091688155105430475153) (2893198980090845592627759734615512759186066761245582624866297572152539209230817128720105974792245116580565197408171467370197973796878793077309484726257727832064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G006082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G006082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G006082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G006082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((53136511779 : Int) * 1099511627776 - (850184188463 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G006082P07LogUp - q11EdgeS004G006082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (850184188463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (850184188463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (850184188463 : Int) = (1 : Int) * 1099511627776 * (850184188463 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G006082P07LogUp - q11EdgeS004G006082P07LogDown) / q11EdgeS004G006082P07LogDown) = N3.frac (1) (850184188463) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (595794084400078388316262177041261143269761212617594984338610777549462447397755162731318180076791504377460307219092078005318073023787696015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2893198980090845592627759734615512759186066761245582624866297572152539209230817128720105974792245116580565197408171467370197973796878793077309484726257727832064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1113881607334975553161687497826972412286635703079549310573524565278727595553864594557240800295014369883517601002146014937526219911798335334764151619609225215344640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-153219391831854499390471940088951034666218507268542603931749831905592208929070304860629065043910586801565073769393058790989671535913543832 : Int) * 2893198980090845592627759734615512759186066761245582624866297572152539209230817128720105974792245116580565197408171467370197973796878793077309484726257727832064 - (14388350109606419448629091727267973115211991229512395084485350743978073778919313643035397000709099669769480604839930456903381063091688155105430475153 : Int) * 595794084400078388316262177041261143269761212617594984338610777549462447397755162731318180076791504377460307219092078005318073023787696015) * (1113881607334975553161687497826972412286635703079549310573524565278727595553864594557240800295014369883517601002146014937526219911798335334764151619609225215344640 : Int) = (-286455114141833982792677288049983390242345525622535199237991951943725795444101543263975475280041270125360221525496312909657547194807412821170142788604601470053137 : Int) * 595794084400078388316262177041261143269761212617594984338610777549462447397755162731318180076791504377460307219092078005318073023787696015 * 2893198980090845592627759734615512759186066761245582624866297572152539209230817128720105974792245116580565197408171467370197973796878793077309484726257727832064 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G006082P07LogY * q11EdgeS004G006082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G006082P07LogY) * q11EdgeS004G006082P07LogP6) / ((1 : Rat) - (q11EdgeS004G006082P07LogY ^ 2))))) = N3.frac (-286455114141833982792677288049983390242345525622535199237991951943725795444101543263975475280041270125360221525496312909657547194807412821170142788604601470053137) (1113881607334975553161687497826972412286635703079549310573524565278727595553864594557240800295014369883517601002146014937526219911798335334764151619609225215344640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G006082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1113881607334975553161687497826972412286635703079549310573524565278727595553864594557240800295014369883517601002146014937526219911798335334764151619609225215344640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (106228028043267779651802778036782494763053484256701403672554451492188224368463954406475143460751950252868423557486154073479291907481988461948790704689905664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-286455114141833982792677288049983390242345525622535199237991951943725795444101543263975475280041270125360221525496312909657547194807412821170142788604601470053137 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1113881607334975553161687497826972412286635703079549310573524565278727595553864594557240800295014369883517601002146014937526219911798335334764151619609225215344640) * (106228028043267779651802778036782494763053484256701403672554451492188224368463954406475143460751950252868423557486154073479291907481988461948790704689905664000000000000000000000 : Int) = (46313169618605081417405573653344202410938067071965679389174305116076602347897317590301940719114929433617158729209320128826029579956252591884449977831840786486576294131182947263 : Int) * 1113881607334975553161687497826972412286635703079549310573524565278727595553864594557240800295014369883517601002146014937526219911798335334764151619609225215344640 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G006082P07LogY * q11EdgeS004G006082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G006082P07LogY) * q11EdgeS004G006082P07LogP6) / ((1 : Rat) - (q11EdgeS004G006082P07LogY ^ 2))))) + ((q11EdgeS004G006082P07LogK : Rat) * L2.lo)) = N3.frac (46313169618605081417405573653344202410938067071965679389174305116076602347897317590301940719114929433617158729209320128826029579956252591884449977831840786486576294131182947263) (106228028043267779651802778036782494763053484256701403672554451492188224368463954406475143460751950252868423557486154073479291907481988461948790704689905664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (595794084400078388316262177041261143269761212617594984338610777549462447397755162731318180076791504377460307219092078005318073023787696015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2893198980090845592627759734615512759186066761245582624866297572152539209230817128720105974792245116580565197408171467370197973796878793077309484726257727832064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (371293869111658517720562499275657470762211901026516436857841521759575865184621531519080266765004789961172533667382004979175406637266111778254717206536408405114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-153219391831854499390471940088951034666218507268542603931749831905592208929070304860629065043910586801565073769393058790989671535913543832 : Int) * 2893198980090845592627759734615512759186066761245582624866297572152539209230817128720105974792245116580565197408171467370197973796878793077309484726257727832064 + (14388350109606419448629091727267973115211991229512395084485350743978073778919313643035397000709099669769480604839930456903381063091688155105430475153 : Int) * 595794084400078388316262177041261143269761212617594984338610777549462447397755162731318180076791504377460307219092078005318073023787696015) * (371293869111658517720562499275657470762211901026516436857841521759575865184621531519080266765004789961172533667382004979175406637266111778254717206536408405114880 : Int) = (-95485038043584984402760115024846329870783062107940655330422469242890691790412808818069201258301338144938071593257937614643600247663936467529847636391140001395109 : Int) * 595794084400078388316262177041261143269761212617594984338610777549462447397755162731318180076791504377460307219092078005318073023787696015 * 2893198980090845592627759734615512759186066761245582624866297572152539209230817128720105974792245116580565197408171467370197973796878793077309484726257727832064 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G006082P07LogY * q11EdgeS004G006082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G006082P07LogY) * q11EdgeS004G006082P07LogP6) / ((1 : Rat) - (q11EdgeS004G006082P07LogY ^ 2))))) = N3.frac (-95485038043584984402760115024846329870783062107940655330422469242890691790412808818069201258301338144938071593257937614643600247663936467529847636391140001395109) (371293869111658517720562499275657470762211901026516436857841521759575865184621531519080266765004789961172533667382004979175406637266111778254717206536408405114880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (371293869111658517720562499275657470762211901026516436857841521759575865184621531519080266765004789961172533667382004979175406637266111778254717206536408405114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (850184188463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (371293869111658517720562499275657470762211901026516436857841521759575865184621531519080266765004789961172533667382004979175406637266111778254717206536408405114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-95485038043584984402760115024846329870783062107940655330422469242890691790412808818069201258301338144938071593257937614643600247663936467529847636391140001395109 : Int) * 850184188463 + (1 : Int) * 371293869111658517720562499275657470762211901026516436857841521759575865184621531519080266765004789961172533667382004979175406637266111778254717206536408405114880) * (371293869111658517720562499275657470762211901026516436857841521759575865184621531519080266765004789961172533667382004979175406637266111778254717206536408405114880 : Int) = (-95485038043148262720388087213406588506669316417839032731779802915525065681886204490141140888765991863397794980152984806700071597962300706426503340381477789053349 : Int) * 371293869111658517720562499275657470762211901026516436857841521759575865184621531519080266765004789961172533667382004979175406637266111778254717206536408405114880 * 850184188463 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G006082P07LogY * q11EdgeS004G006082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G006082P07LogY) * q11EdgeS004G006082P07LogP6) / ((1 : Rat) - (q11EdgeS004G006082P07LogY ^ 2))))) + ((q11EdgeS004G006082P07LogUp - q11EdgeS004G006082P07LogDown) / q11EdgeS004G006082P07LogDown)) = N3.frac (-95485038043148262720388087213406588506669316417839032731779802915525065681886204490141140888765991863397794980152984806700071597962300706426503340381477789053349) (371293869111658517720562499275657470762211901026516436857841521759575865184621531519080266765004789961172533667382004979175406637266111778254717206536408405114880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G006082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (371293869111658517720562499275657470762211901026516436857841521759575865184621531519080266765004789961172533667382004979175406637266111778254717206536408405114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (35409342681089259883934259345594164921017828085567134557518150497396074789487984802158381153583983417622807852495384691159763969160662820649596901563301888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-95485038043148262720388087213406588506669316417839032731779802915525065681886204490141140888765991863397794980152984806700071597962300706426503340381477789053349 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 371293869111658517720562499275657470762211901026516436857841521759575865184621531519080266765004789961172533667382004979175406637266111778254717206536408405114880) * (35409342681089259883934259345594164921017828085567134557518150497396074789487984802158381153583983417622807852495384691159763969160662820649596901563301888000000000000000000000 : Int) = (15437723206595535696538339487978270980454038303609845344758591350370456108872230251773683488342403462332710765257717561514526301391751985381649309378368672801250978901182878059 : Int) * 371293869111658517720562499275657470762211901026516436857841521759575865184621531519080266765004789961172533667382004979175406637266111778254717206536408405114880 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G006082P07LogY * q11EdgeS004G006082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G006082P07LogY) * q11EdgeS004G006082P07LogP6) / ((1 : Rat) - (q11EdgeS004G006082P07LogY ^ 2))))) + ((q11EdgeS004G006082P07LogUp - q11EdgeS004G006082P07LogDown) / q11EdgeS004G006082P07LogDown)) + ((q11EdgeS004G006082P07LogK : Rat) * L2.hi)) = N3.frac (15437723206595535696538339487978270980454038303609845344758591350370456108872230251773683488342403462332710765257717561514526301391751985381649309378368672801250978901182878059) (35409342681089259883934259345594164921017828085567134557518150497396074789487984802158381153583983417622807852495384691159763969160662820649596901563301888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (106228028043267779651802778036782494763053484256701403672554451492188224368463954406475143460751950252868423557486154073479291907481988461948790704689905664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (479363774822 : Int) * 106228028043267779651802778036782494763053484256701403672554451492188224368463954406475143460751950252868423557486154073479291907481988461948790704689905664000000000000000000000 ≤ (46313169618605081417405573653344202410938067071965679389174305116076602347897317590301940719114929433617158729209320128826029579956252591884449977831840786486576294131182947263 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 100344965701911129185292085875173121048116566615057704136031796039674916487699382745868383766410980152194238613664475358622056077468379770155740298205173325390718025594293977088 rfl
  have hInt115 : (46313169618605081417405573653344202410938067071965679389174305116076602347897317590301940719114929433617158729209320128826029579956252591884449977831840786486576294131182947263 : Int) * 1099511627776 < ((479363774822 : Int)+1) * 106228028043267779651802778036782494763053484256701403672554451492188224368463954406475143460751950252868423557486154073479291907481988461948790704689905664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5883062341356650466510692161609373714936917641643699536522655452513307880764571660606759694340970100674184943821678714857235830013608691793050406484732338609281974405706022911 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G006082P07LogY * q11EdgeS004G006082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G006082P07LogY) * q11EdgeS004G006082P07LogP6) / ((1 : Rat) - (q11EdgeS004G006082P07LogY ^ 2))))) + ((q11EdgeS004G006082P07LogK : Rat) * L2.lo))) = N3.frac (479363774822) 1099511627776 := root129_rdn_cert (479363774822 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (35409342681089259883934259345594164921017828085567134557518150497396074789487984802158381153583983417622807852495384691159763969160662820649596901563301888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((479363774836 : Int)-1) * 35409342681089259883934259345594164921017828085567134557518150497396074789487984802158381153583983417622807852495384691159763969160662820649596901563301888000000000000000000000 < (15437723206595535696538339487978270980454038303609845344758591350370456108872230251773683488342403462332710765257717561514526301391751985381649309378368672801250978901182878059 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6160605416523087935191386548397433324171748528856633947198887684730588091400798112029770645863681235044184237483115188332143410227631199692056376785813060753018106511605366783 rfl
  have hInt119 : (15437723206595535696538339487978270980454038303609845344758591350370456108872230251773683488342403462332710765257717561514526301391751985381649309378368672801250978901182878059 : Int) * 1099511627776 ≤ (479363774836 : Int) * 35409342681089259883934259345594164921017828085567134557518150497396074789487984802158381153583983417622807852495384691159763969160662820649596901563301888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29248737264566171948742872797196731596846079556710500610319262812665486698087186690128610507720302182578623615012269502827620558933031620957540524777488827246981893488394633216 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G006082P07LogY * q11EdgeS004G006082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G006082P07LogY) * q11EdgeS004G006082P07LogP6) / ((1 : Rat) - (q11EdgeS004G006082P07LogY ^ 2))))) + ((q11EdgeS004G006082P07LogUp - q11EdgeS004G006082P07LogDown) / q11EdgeS004G006082P07LogDown)) + ((q11EdgeS004G006082P07LogK : Rat) * L2.hi))) = N3.frac (479363774836) 1099511627776 := root129_rup_cert (479363774836 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G006082P07LogPositive.lo = N3.frac (239681887411) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G006082P07LogPositive.hi = N3.frac (119840943709) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (479363774822 : Int) * 549755813888 = (239681887411 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G006082P07LogY * q11EdgeS004G006082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G006082P07LogY) * q11EdgeS004G006082P07LogP6) / ((1 : Rat) - (q11EdgeS004G006082P07LogY ^ 2))))) + ((q11EdgeS004G006082P07LogK : Rat) * L2.lo))) = q11EdgeS004G006082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (479363774836 : Int) * 274877906944 = (119840943709 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G006082P07LogY * q11EdgeS004G006082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G006082P07LogY) * q11EdgeS004G006082P07LogP6) / ((1 : Rat) - (q11EdgeS004G006082P07LogY ^ 2))))) + ((q11EdgeS004G006082P07LogUp - q11EdgeS004G006082P07LogDown) / q11EdgeS004G006082P07LogDown)) + ((q11EdgeS004G006082P07LogK : Rat) * L2.hi))) = q11EdgeS004G006082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G006082P07LogValue : QI := ⟨((239681887411 : Rat) / 549755813888), ((119840943709 : Rat) / 274877906944)⟩
theorem q11EdgeS004G006082P07LogValue_exact : logI q11EdgeS004G006082P07LogArgument = q11EdgeS004G006082P07LogValue := by
  refine q11LogI082_exact q11EdgeS004G006082P07LogArgument q11EdgeS004G006082P07LogK q11EdgeS004G006082P07LogPositive q11EdgeS004G006082P07LogValue q11EdgeS004G006082P07LogK_exact q11EdgeS004G006082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082P07LogArgument = N3.frac (44532170056886031173273965588259566768489) (28795900613098626068807152979902312890625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (28795900613098626068807152979902312890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28795900613098626068807152979902312890624 rfl
  have hInt7 : (0 : Int) * 28795900613098626068807152979902312890625 < (44532170056886031173273965588259566768489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44532170056886031173273965588259566768488 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G006082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G006082P07LogPositive.lo = N3.frac (239681887411) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G006082P07LogPositive.hi = N3.frac (119840943709) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G006082P07LogValue.lo = N3.frac (239681887411) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G006082P07LogValue.hi = N3.frac (119840943709) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (239681887411 : Int) * 549755813888 = (239681887411 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G006082P07LogPositive.lo = q11EdgeS004G006082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (119840943709 : Int) * 274877906944 = (119840943709 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G006082P07LogPositive.hi = q11EdgeS004G006082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G006082P07AtanMagnitude : Rat := ((183075536161586946067 : Rat) / 104954838459375000000)
def q11EdgeS004G006082P07AtanReduced : Rat := ((104954838459375000000 : Rat) / 183075536161586946067)
def q11EdgeS004G006082P07AtanRatio : Rat := ((26834140757163053933 : Rat) / 471105910782548892134)
def q11EdgeS004G006082P07AtanDown : Rat := ((62628061139 : Rat) / 1099511627776)
def q11EdgeS004G006082P07AtanUp : Rat := ((15657015285 : Rat) / 274877906944)
def q11EdgeS004G006082P07AtanIndex : Nat := 2
theorem q11EdgeS004G006082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G006082P07AtanArgument = q11EdgeS004G006082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS004G006082P07AtanArgument = N3.frac (183075536161586946067) (104954838459375000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (104954838459375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104954838459374999999 rfl
  have hInt5 : (0 : Int) * 104954838459375000000 ≤ (183075536161586946067 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 183075536161586946067 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G006082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G006082P07AtanMagnitude = N3.frac (183075536161586946067) (104954838459375000000) := rfl
  have hInt8 : (104954838459375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (104954838459375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (183075536161586946067 : Int) * 104954838459375000000 = (183075536161586946067 : Int) * 104954838459375000000 := rfl
  have hBridge11 : q11EdgeS004G006082P07AtanArgument = q11EdgeS004G006082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G006082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS004G006082P07AtanMagnitude = q11EdgeS004G006082P07AtanReduced := by
  have hBridge1 : q11EdgeS004G006082P07AtanMagnitude = N3.frac (183075536161586946067) (104954838459375000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (104954838459375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104954838459374999999 rfl
  have hInt5 : (1 : Int) * 104954838459375000000 < (183075536161586946067 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78120697702211946066 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G006082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (104954838459375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (183075536161586946067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (183075536161586946067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 104954838459375000000 * (183075536161586946067 : Int) = (104954838459375000000 : Int) * 1 * (183075536161586946067 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G006082P07AtanMagnitude) = N3.frac (104954838459375000000) (183075536161586946067) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G006082P07AtanReduced = N3.frac (104954838459375000000) (183075536161586946067) := rfl
  have hInt14 : (183075536161586946067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (183075536161586946067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (104954838459375000000 : Int) * 183075536161586946067 = (104954838459375000000 : Int) * 183075536161586946067 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G006082P07AtanMagnitude) = q11EdgeS004G006082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G006082P07AtanIndex_exact : atIdx q11EdgeS004G006082P07AtanReduced = q11EdgeS004G006082P07AtanIndex := by
  have hBridge1 : q11EdgeS004G006082P07AtanReduced = N3.frac (104954838459375000000) (183075536161586946067) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (183075536161586946067 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183075536161586946066 rfl
  have hInt12 : (1 : Int) * 183075536161586946067 ≤ (104954838459375000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 656563171513413053933 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G006082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (183075536161586946067 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183075536161586946066 rfl
  have hInt24 : (3 : Int) * 183075536161586946067 ≤ (104954838459375000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 290412099190239161799 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G006082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (183075536161586946067 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183075536161586946066 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (104954838459375000000 : Int) * 8 < (5 : Int) * 183075536161586946067 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75738973132934730334 rfl
  have hBridge37 : q11EdgeS004G006082P07AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G006082P07AtanIndex]
theorem q11EdgeS004G006082P07AtanRatio_exact : (q11EdgeS004G006082P07AtanReduced - (q11EdgeS004G006082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS004G006082P07AtanReduced * ((q11EdgeS004G006082P07AtanIndex : Rat) / 4)) = q11EdgeS004G006082P07AtanRatio := by
  have hBridge1 : q11EdgeS004G006082P07AtanReduced = N3.frac (104954838459375000000) (183075536161586946067) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G006082P07AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G006082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G006082P07AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G006082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (183075536161586946067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (366151072323173892134 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((104954838459375000000 : Int) * 2 - (1 : Int) * 183075536161586946067) * (366151072323173892134 : Int) = (26834140757163053933 : Int) * 183075536161586946067 * 2 := rfl
  have hBridge16 : (q11EdgeS004G006082P07AtanReduced - ((q11EdgeS004G006082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (26834140757163053933) (366151072323173892134) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (183075536161586946067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (183075536161586946067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (104954838459375000000 : Int) * (1 : Int) * (183075536161586946067 : Int) = (52477419229687500000 : Int) * 183075536161586946067 * 2 := rfl
  have hBridge22 : (q11EdgeS004G006082P07AtanReduced * ((q11EdgeS004G006082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (52477419229687500000) (183075536161586946067) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (183075536161586946067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (183075536161586946067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 183075536161586946067 + (52477419229687500000 : Int) * 1) * (183075536161586946067 : Int) = (235552955391274446067 : Int) * 1 * 183075536161586946067 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G006082P07AtanReduced * ((q11EdgeS004G006082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (235552955391274446067) (183075536161586946067) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (366151072323173892134 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (183075536161586946067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (471105910782548892134 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (235552955391274446067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (26834140757163053933 : Int) * 183075536161586946067 * (471105910782548892134 : Int) = (26834140757163053933 : Int) * 366151072323173892134 * (235552955391274446067 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G006082P07AtanReduced - ((q11EdgeS004G006082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G006082P07AtanReduced * ((q11EdgeS004G006082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (26834140757163053933) (471105910782548892134) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G006082P07AtanRatio = N3.frac (26834140757163053933) (471105910782548892134) := rfl
  have hInt35 : (471105910782548892134 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (471105910782548892134 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (26834140757163053933 : Int) * 471105910782548892134 = (26834140757163053933 : Int) * 471105910782548892134 := rfl
  have hBridge38 : ((q11EdgeS004G006082P07AtanReduced - ((q11EdgeS004G006082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G006082P07AtanReduced * ((q11EdgeS004G006082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G006082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G006082P07AtanDown_exact : rdn q11EdgeS004G006082P07AtanRatio = q11EdgeS004G006082P07AtanDown := by
  have hBridge1 : q11EdgeS004G006082P07AtanRatio = N3.frac (26834140757163053933) (471105910782548892134) := rfl
  have hInt2 : 0 < (471105910782548892134 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (62628061139 : Int) * 471105910782548892134 ≤ (26834140757163053933 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 444903210895240662382 rfl
  have hInt4 : (26834140757163053933 : Int) * 1099511627776 < ((62628061139 : Int)+1) * 471105910782548892134 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26202699887308229751 rfl
  have hBridge5 : (rdn q11EdgeS004G006082P07AtanRatio) = N3.frac (62628061139) 1099511627776 := root129_rdn_cert (62628061139 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G006082P07AtanDown = N3.frac (62628061139) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (62628061139 : Int) * 1099511627776 = (62628061139 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G006082P07AtanRatio) = q11EdgeS004G006082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G006082P07AtanUp_exact : rup q11EdgeS004G006082P07AtanRatio = q11EdgeS004G006082P07AtanUp := by
  have hBridge1 : q11EdgeS004G006082P07AtanRatio = N3.frac (26834140757163053933) (471105910782548892134) := rfl
  have hInt2 : 0 < (471105910782548892134 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((62628061140 : Int)-1) * 471105910782548892134 < (26834140757163053933 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 444903210895240662381 rfl
  have hInt4 : (26834140757163053933 : Int) * 1099511627776 ≤ (62628061140 : Int) * 471105910782548892134 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26202699887308229752 rfl
  have hBridge5 : (rup q11EdgeS004G006082P07AtanRatio) = N3.frac (62628061140) 1099511627776 := root129_rup_cert (62628061140 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G006082P07AtanUp = N3.frac (15657015285) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (62628061140 : Int) * 274877906944 = (15657015285 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G006082P07AtanRatio) = q11EdgeS004G006082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G006082P07AtanH0 : Rat := ((1276834016536389554943257443318147300853358684286726563212148487008098879925873044106776444094496308756316220584418662495339 : Rat) / (495 * 2 ^ 400))
def q11EdgeS004G006082P07AtanH1 : Rat := ((351753371091843530774312644724521180272743090044971766013357866431952542456833418452886721227245261 : Rat) / (495 * 2 ^ 320))
def q11EdgeS004G006082P07AtanH2 : Rat := ((174513516335618964887563608993004787511052074790593248113322035548959335099 : Rat) / (495 * 2 ^ 240))
def q11EdgeS004G006082P07AtanH3 : Rat := ((144324517448681887105897893250681554486823018132015 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G006082P07AtanH4 : Rat := ((13262883549382648023972047 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G006082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G006082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G006082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G006082P07AtanP1 : Rat := ((3922274042030321977321 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G006082P07AtanP2 : Rat := ((15384233660784879973097461425272655238337041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G006082P07AtanP3 : Rat := ((60341180344225648448729115222047226729204488949768029606956247161 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G006082P07AtanP4 : Rat := ((236674645329626549402987757610631786561082642205624867971158212171279478632255112635681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G006082P07AtanP5 : Rat := ((928302817783127191505510133720365880524529117120482906491116774939793035558148334731357732917027419817390601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G006082P07AtanP6 : Rat := ((3641058045334363745814265675656628482045038511939934858108352065452298142759795260466959399618903734357035615075517305764920559921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G006082P07AtanH6_exact : hsum (-q11EdgeS004G006082P07AtanDown ^ 2) 6 0 = q11EdgeS004G006082P07AtanH6 := by
  have hBridge1 : q11EdgeS004G006082P07AtanDown = N3.frac (62628061139) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62628061139 : Int) * (62628061139 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3922274042030321977321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082P07AtanDown * q11EdgeS004G006082P07AtanDown) = N3.frac (3922274042030321977321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P07AtanDown ^ 2) = (q11EdgeS004G006082P07AtanDown * q11EdgeS004G006082P07AtanDown) := pow_two q11EdgeS004G006082P07AtanDown
  have hBridge8 : (q11EdgeS004G006082P07AtanDown ^ 2) = N3.frac (3922274042030321977321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P07AtanDown ^ 2)) = N3.frac (-3922274042030321977321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3922274042030321977321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G006082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G006082P07AtanH5_exact : hsum (-q11EdgeS004G006082P07AtanDown ^ 2) 5 1 = q11EdgeS004G006082P07AtanH5 := by
  have hBridge1 : q11EdgeS004G006082P07AtanDown = N3.frac (62628061139) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62628061139 : Int) * (62628061139 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3922274042030321977321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082P07AtanDown * q11EdgeS004G006082P07AtanDown) = N3.frac (3922274042030321977321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P07AtanDown ^ 2) = (q11EdgeS004G006082P07AtanDown * q11EdgeS004G006082P07AtanDown) := pow_two q11EdgeS004G006082P07AtanDown
  have hBridge8 : (q11EdgeS004G006082P07AtanDown ^ 2) = N3.frac (3922274042030321977321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P07AtanDown ^ 2)) = N3.frac (-3922274042030321977321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3922274042030321977321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3922274042030321977321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G006082P07AtanDown ^ 2)) * q11EdgeS004G006082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G006082P07AtanDown ^ 2)) * q11EdgeS004G006082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G006082P07AtanDown ^ 2)) * q11EdgeS004G006082P07AtanH6)) = q11EdgeS004G006082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082P07AtanDown ^ 2) 5 0 q11EdgeS004G006082P07AtanH6 q11EdgeS004G006082P07AtanH5 q11EdgeS004G006082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1cfa37d397f3d2e8 : q11EdgeS004G006082P07AtanH4 = N3.frac (13262883549382648023972047) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G006082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P07AtanH4_exact : hsum (-q11EdgeS004G006082P07AtanDown ^ 2) 4 2 = q11EdgeS004G006082P07AtanH4 := by
  have hBridge1 : q11EdgeS004G006082P07AtanDown = N3.frac (62628061139) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62628061139 : Int) * (62628061139 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3922274042030321977321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082P07AtanDown * q11EdgeS004G006082P07AtanDown) = N3.frac (3922274042030321977321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P07AtanDown ^ 2) = (q11EdgeS004G006082P07AtanDown * q11EdgeS004G006082P07AtanDown) := pow_two q11EdgeS004G006082P07AtanDown
  have hBridge8 : (q11EdgeS004G006082P07AtanDown ^ 2) = N3.frac (3922274042030321977321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P07AtanDown ^ 2)) = N3.frac (-3922274042030321977321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3922274042030321977321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P07AtanH4 = N3.frac (13262883549382648023972047) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1cfa37d397f3d2e8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3922274042030321977321 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3922274042030321977321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G006082P07AtanDown ^ 2)) * q11EdgeS004G006082P07AtanH5) = N3.frac (-3922274042030321977321) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3922274042030321977321 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13262883549382648023972047 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G006082P07AtanDown ^ 2)) * q11EdgeS004G006082P07AtanH5)) = N3.frac (13262883549382648023972047) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13262883549382648023972047 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13262883549382648023972047 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G006082P07AtanDown ^ 2)) * q11EdgeS004G006082P07AtanH5)) = q11EdgeS004G006082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082P07AtanDown ^ 2) 4 1 q11EdgeS004G006082P07AtanH5 q11EdgeS004G006082P07AtanH4 q11EdgeS004G006082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1f7f1b289244c134 : q11EdgeS004G006082P07AtanH3 = N3.frac (144324517448681887105897893250681554486823018132015) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G006082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P07AtanH3_exact : hsum (-q11EdgeS004G006082P07AtanDown ^ 2) 3 3 = q11EdgeS004G006082P07AtanH3 := by
  have hBridge1 : q11EdgeS004G006082P07AtanDown = N3.frac (62628061139) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62628061139 : Int) * (62628061139 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3922274042030321977321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082P07AtanDown * q11EdgeS004G006082P07AtanDown) = N3.frac (3922274042030321977321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P07AtanDown ^ 2) = (q11EdgeS004G006082P07AtanDown * q11EdgeS004G006082P07AtanDown) := pow_two q11EdgeS004G006082P07AtanDown
  have hBridge8 : (q11EdgeS004G006082P07AtanDown ^ 2) = N3.frac (3922274042030321977321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P07AtanDown ^ 2)) = N3.frac (-3922274042030321977321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3922274042030321977321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P07AtanH3 = N3.frac (144324517448681887105897893250681554486823018132015) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1f7f1b289244c134
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082P07AtanH4 = N3.frac (13262883549382648023972047) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1cfa37d397f3d2e8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3922274042030321977321 : Int) * (13262883549382648023972047 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-52020663868214542323843598318637779873471946087 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082P07AtanDown ^ 2)) * q11EdgeS004G006082P07AtanH4) = N3.frac (-52020663868214542323843598318637779873471946087) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-52020663868214542323843598318637779873471946087 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144324517448681887105897893250681554486823018132015 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G006082P07AtanDown ^ 2)) * q11EdgeS004G006082P07AtanH4)) = N3.frac (144324517448681887105897893250681554486823018132015) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144324517448681887105897893250681554486823018132015 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144324517448681887105897893250681554486823018132015 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G006082P07AtanDown ^ 2)) * q11EdgeS004G006082P07AtanH4)) = q11EdgeS004G006082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082P07AtanDown ^ 2) 3 2 q11EdgeS004G006082P07AtanH4 q11EdgeS004G006082P07AtanH3 q11EdgeS004G006082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_591730f450921748 : q11EdgeS004G006082P07AtanH2 = N3.frac (174513516335618964887563608993004787511052074790593248113322035548959335099) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G006082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P07AtanH2_exact : hsum (-q11EdgeS004G006082P07AtanDown ^ 2) 2 4 = q11EdgeS004G006082P07AtanH2 := by
  have hBridge1 : q11EdgeS004G006082P07AtanDown = N3.frac (62628061139) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62628061139 : Int) * (62628061139 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3922274042030321977321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082P07AtanDown * q11EdgeS004G006082P07AtanDown) = N3.frac (3922274042030321977321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P07AtanDown ^ 2) = (q11EdgeS004G006082P07AtanDown * q11EdgeS004G006082P07AtanDown) := pow_two q11EdgeS004G006082P07AtanDown
  have hBridge8 : (q11EdgeS004G006082P07AtanDown ^ 2) = N3.frac (3922274042030321977321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P07AtanDown ^ 2)) = N3.frac (-3922274042030321977321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3922274042030321977321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P07AtanH2 = N3.frac (174513516335618964887563608993004787511052074790593248113322035548959335099) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_591730f450921748
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082P07AtanH3 = N3.frac (144324517448681887105897893250681554486823018132015) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1f7f1b289244c134
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3922274042030321977321 : Int) * (144324517448681887105897893250681554486823018132015 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-80868615488216748236568716108829111173766200018605748143395675802004545 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082P07AtanDown ^ 2)) * q11EdgeS004G006082P07AtanH3) = N3.frac (-80868615488216748236568716108829111173766200018605748143395675802004545) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-80868615488216748236568716108829111173766200018605748143395675802004545 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174513516335618964887563608993004787511052074790593248113322035548959335099 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G006082P07AtanDown ^ 2)) * q11EdgeS004G006082P07AtanH3)) = N3.frac (174513516335618964887563608993004787511052074790593248113322035548959335099) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174513516335618964887563608993004787511052074790593248113322035548959335099 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174513516335618964887563608993004787511052074790593248113322035548959335099 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G006082P07AtanDown ^ 2)) * q11EdgeS004G006082P07AtanH3)) = q11EdgeS004G006082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082P07AtanDown ^ 2) 2 3 q11EdgeS004G006082P07AtanH3 q11EdgeS004G006082P07AtanH2 q11EdgeS004G006082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bcd5d912b07cba50 : q11EdgeS004G006082P07AtanH1 = N3.frac (351753371091843530774312644724521180272743090044971766013357866431952542456833418452886721227245261) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G006082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P07AtanH1_exact : hsum (-q11EdgeS004G006082P07AtanDown ^ 2) 1 5 = q11EdgeS004G006082P07AtanH1 := by
  have hBridge1 : q11EdgeS004G006082P07AtanDown = N3.frac (62628061139) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62628061139 : Int) * (62628061139 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3922274042030321977321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082P07AtanDown * q11EdgeS004G006082P07AtanDown) = N3.frac (3922274042030321977321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P07AtanDown ^ 2) = (q11EdgeS004G006082P07AtanDown * q11EdgeS004G006082P07AtanDown) := pow_two q11EdgeS004G006082P07AtanDown
  have hBridge8 : (q11EdgeS004G006082P07AtanDown ^ 2) = N3.frac (3922274042030321977321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P07AtanDown ^ 2)) = N3.frac (-3922274042030321977321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3922274042030321977321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P07AtanH1 = N3.frac (351753371091843530774312644724521180272743090044971766013357866431952542456833418452886721227245261) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bcd5d912b07cba50
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082P07AtanH2 = N3.frac (174513516335618964887563608993004787511052074790593248113322035548959335099) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_591730f450921748
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-3922274042030321977321 : Int) * (174513516335618964887563608993004787511052074790593248113322035548959335099 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-684489835106632820865936793454918636703156143875941027903998858713712296972272300902023117289779 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082P07AtanDown ^ 2)) * q11EdgeS004G006082P07AtanH2) = N3.frac (-684489835106632820865936793454918636703156143875941027903998858713712296972272300902023117289779) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-684489835106632820865936793454918636703156143875941027903998858713712296972272300902023117289779 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (351753371091843530774312644724521180272743090044971766013357866431952542456833418452886721227245261 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G006082P07AtanDown ^ 2)) * q11EdgeS004G006082P07AtanH2)) = N3.frac (351753371091843530774312644724521180272743090044971766013357866431952542456833418452886721227245261) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (351753371091843530774312644724521180272743090044971766013357866431952542456833418452886721227245261 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (351753371091843530774312644724521180272743090044971766013357866431952542456833418452886721227245261 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G006082P07AtanDown ^ 2)) * q11EdgeS004G006082P07AtanH2)) = q11EdgeS004G006082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082P07AtanDown ^ 2) 1 4 q11EdgeS004G006082P07AtanH2 q11EdgeS004G006082P07AtanH1 q11EdgeS004G006082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b2febc143015f0d1 : q11EdgeS004G006082P07AtanH0 = N3.frac (1276834016536389554943257443318147300853358684286726563212148487008098879925873044106776444094496308756316220584418662495339) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G006082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P07AtanH0_exact : hsum (-q11EdgeS004G006082P07AtanDown ^ 2) 0 6 = q11EdgeS004G006082P07AtanH0 := by
  have hBridge1 : q11EdgeS004G006082P07AtanDown = N3.frac (62628061139) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62628061139 : Int) * (62628061139 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3922274042030321977321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082P07AtanDown * q11EdgeS004G006082P07AtanDown) = N3.frac (3922274042030321977321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P07AtanDown ^ 2) = (q11EdgeS004G006082P07AtanDown * q11EdgeS004G006082P07AtanDown) := pow_two q11EdgeS004G006082P07AtanDown
  have hBridge8 : (q11EdgeS004G006082P07AtanDown ^ 2) = N3.frac (3922274042030321977321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P07AtanDown ^ 2)) = N3.frac (-3922274042030321977321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3922274042030321977321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P07AtanH0 = N3.frac (1276834016536389554943257443318147300853358684286726563212148487008098879925873044106776444094496308756316220584418662495339) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b2febc143015f0d1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082P07AtanH1 = N3.frac (351753371091843530774312644724521180272743090044971766013357866431952542456833418452886721227245261) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bcd5d912b07cba50
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-3922274042030321977321 : Int) * (351753371091843530774312644724521180272743090044971766013357866431952542456833418452886721227245261 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-1379673116630196936422546823343576939845683163739075639027894479521692972463347234898005779171917804455849542091346725781 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082P07AtanDown ^ 2)) * q11EdgeS004G006082P07AtanH1) = N3.frac (-1379673116630196936422546823343576939845683163739075639027894479521692972463347234898005779171917804455849542091346725781) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-1379673116630196936422546823343576939845683163739075639027894479521692972463347234898005779171917804455849542091346725781 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1276834016536389554943257443318147300853358684286726563212148487008098879925873044106776444094496308756316220584418662495339 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G006082P07AtanDown ^ 2)) * q11EdgeS004G006082P07AtanH1)) = N3.frac (1276834016536389554943257443318147300853358684286726563212148487008098879925873044106776444094496308756316220584418662495339) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1276834016536389554943257443318147300853358684286726563212148487008098879925873044106776444094496308756316220584418662495339 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1276834016536389554943257443318147300853358684286726563212148487008098879925873044106776444094496308756316220584418662495339 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G006082P07AtanDown ^ 2)) * q11EdgeS004G006082P07AtanH1)) = q11EdgeS004G006082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082P07AtanDown ^ 2) 0 5 q11EdgeS004G006082P07AtanH1 q11EdgeS004G006082P07AtanH0 q11EdgeS004G006082P07AtanH1_exact hBridge33
theorem q11EdgeS004G006082P07AtanP0_exact : (q11EdgeS004G006082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G006082P07AtanP0 := by
  have hBridge1 : q11EdgeS004G006082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G006082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b2ddc2b707bde474 : q11EdgeS004G006082P07AtanP1 = N3.frac (3922274042030321977321) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G006082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P07AtanP1_exact : (q11EdgeS004G006082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G006082P07AtanP1 := by
  have hBridge1 : q11EdgeS004G006082P07AtanP1 = N3.frac (3922274042030321977321) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b2ddc2b707bde474
  have hBridge2 : q11EdgeS004G006082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G006082P07AtanDown = N3.frac (62628061139) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62628061139 : Int) * (62628061139 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3922274042030321977321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G006082P07AtanDown * q11EdgeS004G006082P07AtanDown) = N3.frac (3922274042030321977321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P07AtanDown ^ 2) = (q11EdgeS004G006082P07AtanDown * q11EdgeS004G006082P07AtanDown) := pow_two q11EdgeS004G006082P07AtanDown
  have hBridge10 : (q11EdgeS004G006082P07AtanDown ^ 2) = N3.frac (3922274042030321977321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3922274042030321977321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3922274042030321977321 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P07AtanP0 * (q11EdgeS004G006082P07AtanDown ^ 2)) = N3.frac (3922274042030321977321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3922274042030321977321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3922274042030321977321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082P07AtanP0 * (q11EdgeS004G006082P07AtanDown ^ 2)) = q11EdgeS004G006082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P07AtanDown ^ 2) 0 q11EdgeS004G006082P07AtanP0 q11EdgeS004G006082P07AtanP1 q11EdgeS004G006082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_69a6351976fafdef : q11EdgeS004G006082P07AtanP2 = N3.frac (15384233660784879973097461425272655238337041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G006082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P07AtanP2_exact : (q11EdgeS004G006082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G006082P07AtanP2 := by
  have hBridge1 : q11EdgeS004G006082P07AtanP2 = N3.frac (15384233660784879973097461425272655238337041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_69a6351976fafdef
  have hBridge2 : q11EdgeS004G006082P07AtanP1 = N3.frac (3922274042030321977321) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b2ddc2b707bde474
  have hBridge3 : q11EdgeS004G006082P07AtanDown = N3.frac (62628061139) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62628061139 : Int) * (62628061139 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3922274042030321977321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G006082P07AtanDown * q11EdgeS004G006082P07AtanDown) = N3.frac (3922274042030321977321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P07AtanDown ^ 2) = (q11EdgeS004G006082P07AtanDown * q11EdgeS004G006082P07AtanDown) := pow_two q11EdgeS004G006082P07AtanDown
  have hBridge10 : (q11EdgeS004G006082P07AtanDown ^ 2) = N3.frac (3922274042030321977321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3922274042030321977321 : Int) * (3922274042030321977321 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (15384233660784879973097461425272655238337041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P07AtanP1 * (q11EdgeS004G006082P07AtanDown ^ 2)) = N3.frac (15384233660784879973097461425272655238337041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15384233660784879973097461425272655238337041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (15384233660784879973097461425272655238337041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082P07AtanP1 * (q11EdgeS004G006082P07AtanDown ^ 2)) = q11EdgeS004G006082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P07AtanDown ^ 2) 1 q11EdgeS004G006082P07AtanP1 q11EdgeS004G006082P07AtanP2 q11EdgeS004G006082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7aefa9e18e95cfbc : q11EdgeS004G006082P07AtanP3 = N3.frac (60341180344225648448729115222047226729204488949768029606956247161) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G006082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P07AtanP3_exact : (q11EdgeS004G006082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G006082P07AtanP3 := by
  have hBridge1 : q11EdgeS004G006082P07AtanP3 = N3.frac (60341180344225648448729115222047226729204488949768029606956247161) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7aefa9e18e95cfbc
  have hBridge2 : q11EdgeS004G006082P07AtanP2 = N3.frac (15384233660784879973097461425272655238337041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_69a6351976fafdef
  have hBridge3 : q11EdgeS004G006082P07AtanDown = N3.frac (62628061139) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62628061139 : Int) * (62628061139 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3922274042030321977321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G006082P07AtanDown * q11EdgeS004G006082P07AtanDown) = N3.frac (3922274042030321977321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P07AtanDown ^ 2) = (q11EdgeS004G006082P07AtanDown * q11EdgeS004G006082P07AtanDown) := pow_two q11EdgeS004G006082P07AtanDown
  have hBridge10 : (q11EdgeS004G006082P07AtanDown ^ 2) = N3.frac (3922274042030321977321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15384233660784879973097461425272655238337041 : Int) * (3922274042030321977321 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (60341180344225648448729115222047226729204488949768029606956247161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P07AtanP2 * (q11EdgeS004G006082P07AtanDown ^ 2)) = N3.frac (60341180344225648448729115222047226729204488949768029606956247161) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (60341180344225648448729115222047226729204488949768029606956247161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (60341180344225648448729115222047226729204488949768029606956247161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082P07AtanP2 * (q11EdgeS004G006082P07AtanDown ^ 2)) = q11EdgeS004G006082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P07AtanDown ^ 2) 2 q11EdgeS004G006082P07AtanP2 q11EdgeS004G006082P07AtanP3 q11EdgeS004G006082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_401405657119cc92 : q11EdgeS004G006082P07AtanP4 = N3.frac (236674645329626549402987757610631786561082642205624867971158212171279478632255112635681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G006082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P07AtanP4_exact : (q11EdgeS004G006082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G006082P07AtanP4 := by
  have hBridge1 : q11EdgeS004G006082P07AtanP4 = N3.frac (236674645329626549402987757610631786561082642205624867971158212171279478632255112635681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_401405657119cc92
  have hBridge2 : q11EdgeS004G006082P07AtanP3 = N3.frac (60341180344225648448729115222047226729204488949768029606956247161) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7aefa9e18e95cfbc
  have hBridge3 : q11EdgeS004G006082P07AtanDown = N3.frac (62628061139) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62628061139 : Int) * (62628061139 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3922274042030321977321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G006082P07AtanDown * q11EdgeS004G006082P07AtanDown) = N3.frac (3922274042030321977321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P07AtanDown ^ 2) = (q11EdgeS004G006082P07AtanDown * q11EdgeS004G006082P07AtanDown) := pow_two q11EdgeS004G006082P07AtanDown
  have hBridge10 : (q11EdgeS004G006082P07AtanDown ^ 2) = N3.frac (3922274042030321977321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (60341180344225648448729115222047226729204488949768029606956247161 : Int) * (3922274042030321977321 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (236674645329626549402987757610631786561082642205624867971158212171279478632255112635681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P07AtanP3 * (q11EdgeS004G006082P07AtanDown ^ 2)) = N3.frac (236674645329626549402987757610631786561082642205624867971158212171279478632255112635681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (236674645329626549402987757610631786561082642205624867971158212171279478632255112635681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (236674645329626549402987757610631786561082642205624867971158212171279478632255112635681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082P07AtanP3 * (q11EdgeS004G006082P07AtanDown ^ 2)) = q11EdgeS004G006082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P07AtanDown ^ 2) 3 q11EdgeS004G006082P07AtanP3 q11EdgeS004G006082P07AtanP4 q11EdgeS004G006082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_552308f5c0d651c2 : q11EdgeS004G006082P07AtanP5 = N3.frac (928302817783127191505510133720365880524529117120482906491116774939793035558148334731357732917027419817390601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G006082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P07AtanP5_exact : (q11EdgeS004G006082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G006082P07AtanP5 := by
  have hBridge1 : q11EdgeS004G006082P07AtanP5 = N3.frac (928302817783127191505510133720365880524529117120482906491116774939793035558148334731357732917027419817390601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_552308f5c0d651c2
  have hBridge2 : q11EdgeS004G006082P07AtanP4 = N3.frac (236674645329626549402987757610631786561082642205624867971158212171279478632255112635681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_401405657119cc92
  have hBridge3 : q11EdgeS004G006082P07AtanDown = N3.frac (62628061139) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62628061139 : Int) * (62628061139 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3922274042030321977321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G006082P07AtanDown * q11EdgeS004G006082P07AtanDown) = N3.frac (3922274042030321977321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P07AtanDown ^ 2) = (q11EdgeS004G006082P07AtanDown * q11EdgeS004G006082P07AtanDown) := pow_two q11EdgeS004G006082P07AtanDown
  have hBridge10 : (q11EdgeS004G006082P07AtanDown ^ 2) = N3.frac (3922274042030321977321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (236674645329626549402987757610631786561082642205624867971158212171279478632255112635681 : Int) * (3922274042030321977321 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (928302817783127191505510133720365880524529117120482906491116774939793035558148334731357732917027419817390601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P07AtanP4 * (q11EdgeS004G006082P07AtanDown ^ 2)) = N3.frac (928302817783127191505510133720365880524529117120482906491116774939793035558148334731357732917027419817390601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (928302817783127191505510133720365880524529117120482906491116774939793035558148334731357732917027419817390601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (928302817783127191505510133720365880524529117120482906491116774939793035558148334731357732917027419817390601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082P07AtanP4 * (q11EdgeS004G006082P07AtanDown ^ 2)) = q11EdgeS004G006082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P07AtanDown ^ 2) 4 q11EdgeS004G006082P07AtanP4 q11EdgeS004G006082P07AtanP5 q11EdgeS004G006082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b639f8550296d936 : q11EdgeS004G006082P07AtanP6 = N3.frac (3641058045334363745814265675656628482045038511939934858108352065452298142759795260466959399618903734357035615075517305764920559921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G006082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P07AtanP6_exact : (q11EdgeS004G006082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G006082P07AtanP6 := by
  have hBridge1 : q11EdgeS004G006082P07AtanP6 = N3.frac (3641058045334363745814265675656628482045038511939934858108352065452298142759795260466959399618903734357035615075517305764920559921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b639f8550296d936
  have hBridge2 : q11EdgeS004G006082P07AtanP5 = N3.frac (928302817783127191505510133720365880524529117120482906491116774939793035558148334731357732917027419817390601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_552308f5c0d651c2
  have hBridge3 : q11EdgeS004G006082P07AtanDown = N3.frac (62628061139) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62628061139 : Int) * (62628061139 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3922274042030321977321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G006082P07AtanDown * q11EdgeS004G006082P07AtanDown) = N3.frac (3922274042030321977321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P07AtanDown ^ 2) = (q11EdgeS004G006082P07AtanDown * q11EdgeS004G006082P07AtanDown) := pow_two q11EdgeS004G006082P07AtanDown
  have hBridge10 : (q11EdgeS004G006082P07AtanDown ^ 2) = N3.frac (3922274042030321977321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (928302817783127191505510133720365880524529117120482906491116774939793035558148334731357732917027419817390601 : Int) * (3922274042030321977321 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3641058045334363745814265675656628482045038511939934858108352065452298142759795260466959399618903734357035615075517305764920559921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P07AtanP5 * (q11EdgeS004G006082P07AtanDown ^ 2)) = N3.frac (3641058045334363745814265675656628482045038511939934858108352065452298142759795260466959399618903734357035615075517305764920559921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3641058045334363745814265675656628482045038511939934858108352065452298142759795260466959399618903734357035615075517305764920559921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3641058045334363745814265675656628482045038511939934858108352065452298142759795260466959399618903734357035615075517305764920559921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082P07AtanP5 * (q11EdgeS004G006082P07AtanDown ^ 2)) = q11EdgeS004G006082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P07AtanDown ^ 2) 5 q11EdgeS004G006082P07AtanP5 q11EdgeS004G006082P07AtanP6 q11EdgeS004G006082P07AtanP5_exact hBridge19
def q11EdgeS004G006082P07AtanSeries : QI := ⟨((1256742831372036059683582901372746047302590916029412211872980698563486271729363756874101155085254320124107446724513363846726003740751312542379238750202417783443 : Rat) / (6435 * 2 ^ 520)), ((1256742831392124737356948126491569332291987153885252259605211108529248518158844435280029541939170175908012356634728861861655197551551768488897427194544394984813 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS004G006082P07AtanShifted : QI := ⟨((1096492111464201271833815363590183418781424422767778981049019082092179846795942703315279030268444623486773839421270254639990631642963459819479404466383053892510923125353447459 : Rat) / (613689422607421875 * 2 ^ 520)), ((219298422293223415486137399645036605969788731745879183935801642385156041754212027078649103478892206369481714248733949915683685500130139809493198177683865293250509151590973433 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS004G006082P07AtanPositive : QI := ⟨((442455091377076496798804561151117635656766491509318717718134995519775876936779448710168209312533146530137623636918995638894292084433634344995481021705133110849059983613198343 : Rat) / (122737884521484375 * 2 ^ 520)), ((2212275456887298289601426574671493625818119131357753327492921153215623307619177165605656844178614181391659771529053069758532234186035835481436148053498324380136007088186228701 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS004G006082P07AtanValue : QI := ⟨((577381213487 : Rat) / 549755813888), ((36086325843 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_0fbce725e783b6a7 : q11EdgeS004G006082P07AtanSeries.lo = N3.frac (1256742831372036059683582901372746047302590916029412211872980698563486271729363756874101155085254320124107446724513363846726003740751312542379238750202417783443) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G006082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_98f22e0a0fe5301c : q11EdgeS004G006082P07AtanSeries.hi = N3.frac (1256742831392124737356948126491569332291987153885252259605211108529248518158844435280029541939170175908012356634728861861655197551551768488897427194544394984813) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G006082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P07AtanSeries_exact : atser q11EdgeS004G006082P07AtanRatio = q11EdgeS004G006082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G006082P07AtanRatio q11EdgeS004G006082P07AtanDown q11EdgeS004G006082P07AtanUp q11EdgeS004G006082P07AtanH0 q11EdgeS004G006082P07AtanP6 q11EdgeS004G006082P07AtanSeries
    q11EdgeS004G006082P07AtanDown_exact q11EdgeS004G006082P07AtanUp_exact q11EdgeS004G006082P07AtanH0_exact q11EdgeS004G006082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082P07AtanDown = N3.frac (62628061139) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G006082P07AtanUp = N3.frac (15657015285) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G006082P07AtanH0 = N3.frac (1276834016536389554943257443318147300853358684286726563212148487008098879925873044106776444094496308756316220584418662495339) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b2febc143015f0d1
  have hBridge7 : q11EdgeS004G006082P07AtanP6 = N3.frac (3641058045334363745814265675656628482045038511939934858108352065452298142759795260466959399618903734357035615075517305764920559921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b639f8550296d936
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (62628061139 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62628061139 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G006082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (62628061139 : Int) * (1276834016536389554943257443318147300853358684286726563212148487008098879925873044106776444094496308756316220584418662495339 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (79965638851995942065307326835945756186051974553005709807025783671889563840154996794271238784955130318200393315178382305530697194531121 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G006082P07AtanDown * q11EdgeS004G006082P07AtanH0) = N3.frac (79965638851995942065307326835945756186051974553005709807025783671889563840154996794271238784955130318200393315178382305530697194531121) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (62628061139 : Int) * (3641058045334363745814265675656628482045038511939934858108352065452298142759795260466959399618903734357035615075517305764920559921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (228032405873848366370520886073412472544125435677383821789287163041683457772816607763647162968763436375467841355749967927498001988210501010019 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G006082P07AtanDown * q11EdgeS004G006082P07AtanP6) = N3.frac (228032405873848366370520886073412472544125435677383821789287163041683457772816607763647162968763436375467841355749967927498001988210501010019) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (228032405873848366370520886073412472544125435677383821789287163041683457772816607763647162968763436375467841355749967927498001988210501010019 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (228032405873848366370520886073412472544125435677383821789287163041683457772816607763647162968763436375467841355749967927498001988210501010019 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G006082P07AtanDown * q11EdgeS004G006082P07AtanP6) / (13 : Rat)) = N3.frac (228032405873848366370520886073412472544125435677383821789287163041683457772816607763647162968763436375467841355749967927498001988210501010019) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((79965638851995942065307326835945756186051974553005709807025783671889563840154996794271238784955130318200393315178382305530697194531121 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (228032405873848366370520886073412472544125435677383821789287163041683457772816607763647162968763436375467841355749967927498001988210501010019 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1256742831372036059683582901372746047302590916029412211872980698563486271729363756874101155085254320124107446724513363846726003740751312542379238750202417783443 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G006082P07AtanDown * q11EdgeS004G006082P07AtanH0) - ((q11EdgeS004G006082P07AtanDown * q11EdgeS004G006082P07AtanP6) / (13 : Rat))) = N3.frac (1256742831372036059683582901372746047302590916029412211872980698563486271729363756874101155085254320124107446724513363846726003740751312542379238750202417783443) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((79965638851995942065307326835945756186051974553005709807025783671889563840154996794271238784955130318200393315178382305530697194531121 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (228032405873848366370520886073412472544125435677383821789287163041683457772816607763647162968763436375467841355749967927498001988210501010019 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1256742831372036285435664716482628754118268128707760030557162019173469843123655168140724350173696006134798785800315375559888945933219560765401207078598417702253 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G006082P07AtanDown * q11EdgeS004G006082P07AtanH0) + ((q11EdgeS004G006082P07AtanDown * q11EdgeS004G006082P07AtanP6) / (13 : Rat))) = N3.frac (1256742831372036285435664716482628754118268128707760030557162019173469843123655168140724350173696006134798785800315375559888945933219560765401207078598417702253) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((15657015285 : Int) * 1099511627776 - (62628061139 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G006082P07AtanUp - q11EdgeS004G006082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((1256742831372036285435664716482628754118268128707760030557162019173469843123655168140724350173696006134798785800315375559888945933219560765401207078598417702253 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1256742831392124737356948126491569332291987153885252259605211108529248518158844435280029541939170175908012356634728861861655197551551768488897427194544394984813 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G006082P07AtanDown * q11EdgeS004G006082P07AtanH0) + ((q11EdgeS004G006082P07AtanDown * q11EdgeS004G006082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G006082P07AtanUp - q11EdgeS004G006082P07AtanDown)) = N3.frac (1256742831392124737356948126491569332291987153885252259605211108529248518158844435280029541939170175908012356634728861861655197551551768488897427194544394984813) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G006082P07AtanSeries.lo = N3.frac (1256742831372036059683582901372746047302590916029412211872980698563486271729363756874101155085254320124107446724513363846726003740751312542379238750202417783443) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0fbce725e783b6a7
  have hBridge52 : q11EdgeS004G006082P07AtanSeries.hi = N3.frac (1256742831392124737356948126491569332291987153885252259605211108529248518158844435280029541939170175908012356634728861861655197551551768488897427194544394984813) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_98f22e0a0fe5301c
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (1256742831372036059683582901372746047302590916029412211872980698563486271729363756874101155085254320124107446724513363846726003740751312542379238750202417783443 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1256742831372036059683582901372746047302590916029412211872980698563486271729363756874101155085254320124107446724513363846726003740751312542379238750202417783443 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G006082P07AtanDown * q11EdgeS004G006082P07AtanH0) - ((q11EdgeS004G006082P07AtanDown * q11EdgeS004G006082P07AtanP6) / (13 : Rat))) = q11EdgeS004G006082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (1256742831392124737356948126491569332291987153885252259605211108529248518158844435280029541939170175908012356634728861861655197551551768488897427194544394984813 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1256742831392124737356948126491569332291987153885252259605211108529248518158844435280029541939170175908012356634728861861655197551551768488897427194544394984813 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G006082P07AtanDown * q11EdgeS004G006082P07AtanH0) + ((q11EdgeS004G006082P07AtanDown * q11EdgeS004G006082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G006082P07AtanUp - q11EdgeS004G006082P07AtanDown)) = q11EdgeS004G006082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4e6b95c9d077413d : q11EdgeS004G006082P07AtanShifted.lo = N3.frac (1096492111464201271833815363590183418781424422767778981049019082092179846795942703315279030268444623486773839421270254639990631642963459819479404466383053892510923125353447459) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G006082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_47e7caba0dc6da7c : q11EdgeS004G006082P07AtanShifted.hi = N3.frac (219298422293223415486137399645036605969788731745879183935801642385156041754212027078649103478892206369481714248733949915683685500130139809493198177683865293250509151590973433) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G006082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P07AtanShifted_exact : atanS q11EdgeS004G006082P07AtanReduced = q11EdgeS004G006082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G006082P07AtanReduced q11EdgeS004G006082P07AtanRatio q11EdgeS004G006082P07AtanIndex q11EdgeS004G006082P07AtanSeries q11EdgeS004G006082P07AtanShifted
    q11EdgeS004G006082P07AtanIndex_exact q11EdgeS004G006082P07AtanRatio_exact q11EdgeS004G006082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G006082P07AtanSeries.lo = N3.frac (1256742831372036059683582901372746047302590916029412211872980698563486271729363756874101155085254320124107446724513363846726003740751312542379238750202417783443) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0fbce725e783b6a7
  have hBridge9 : q11EdgeS004G006082P07AtanSeries.hi = N3.frac (1256742831392124737356948126491569332291987153885252259605211108529248518158844435280029541939170175908012356634728861861655197551551768488897427194544394984813) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_98f22e0a0fe5301c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((463647609000806116214 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1256742831372036059683582901372746047302590916029412211872980698563486271729363756874101155085254320124107446724513363846726003740751312542379238750202417783443 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (1096492111464201271833815363590183418781424422767778981049019082092179846795942703315279030268444623486773839421270254639990631642963459819479404466383053892510923125353447459 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G006082P07AtanSeries.lo) = N3.frac (1096492111464201271833815363590183418781424422767778981049019082092179846795942703315279030268444623486773839421270254639990631642963459819479404466383053892510923125353447459) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt18 : ((463647609000806116215 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1256742831392124737356948126491569332291987153885252259605211108529248518158844435280029541939170175908012356634728861861655197551551768488897427194544394984813 : Int) * 1000000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (219298422293223415486137399645036605969788731745879183935801642385156041754212027078649103478892206369481714248733949915683685500130139809493198177683865293250509151590973433 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G006082P07AtanSeries.hi) = N3.frac (219298422293223415486137399645036605969788731745879183935801642385156041754212027078649103478892206369481714248733949915683685500130139809493198177683865293250509151590973433) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G006082P07AtanShifted.lo = N3.frac (1096492111464201271833815363590183418781424422767778981049019082092179846795942703315279030268444623486773839421270254639990631642963459819479404466383053892510923125353447459) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4e6b95c9d077413d
  have hBridge21 : q11EdgeS004G006082P07AtanShifted.hi = N3.frac (219298422293223415486137399645036605969788731745879183935801642385156041754212027078649103478892206369481714248733949915683685500130139809493198177683865293250509151590973433) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_47e7caba0dc6da7c
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (1096492111464201271833815363590183418781424422767778981049019082092179846795942703315279030268444623486773839421270254639990631642963459819479404466383053892510923125353447459 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (1096492111464201271833815363590183418781424422767778981049019082092179846795942703315279030268444623486773839421270254639990631642963459819479404466383053892510923125353447459 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G006082P07AtanSeries.lo) = q11EdgeS004G006082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt27 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt28 : (219298422293223415486137399645036605969788731745879183935801642385156041754212027078649103478892206369481714248733949915683685500130139809493198177683865293250509151590973433 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (219298422293223415486137399645036605969788731745879183935801642385156041754212027078649103478892206369481714248733949915683685500130139809493198177683865293250509151590973433 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G006082P07AtanSeries.hi) = q11EdgeS004G006082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G006082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_25117019e2d11e5f : q11EdgeS004G006082P07AtanPositive.lo = N3.frac (442455091377076496798804561151117635656766491509318717718134995519775876936779448710168209312533146530137623636918995638894292084433634344995481021705133110849059983613198343) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G006082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_998daecbfb4225de : q11EdgeS004G006082P07AtanPositive.hi = N3.frac (2212275456887298289601426574671493625818119131357753327492921153215623307619177165605656844178614181391659771529053069758532234186035835481436148053498324380136007088186228701) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G006082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P07AtanPositive_exact : atanP q11EdgeS004G006082P07AtanMagnitude = q11EdgeS004G006082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G006082P07AtanMagnitude q11EdgeS004G006082P07AtanReduced q11EdgeS004G006082P07AtanShifted q11EdgeS004G006082P07AtanPositive
    q11EdgeS004G006082P07AtanReduced_exact q11EdgeS004G006082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082P07AtanMagnitude = N3.frac (183075536161586946067) (104954838459375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (104954838459375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104954838459374999999 rfl
  have hInt7 : (1 : Int) * 104954838459375000000 < (183075536161586946067 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78120697702211946066 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G006082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G006082P07AtanShifted.lo = N3.frac (1096492111464201271833815363590183418781424422767778981049019082092179846795942703315279030268444623486773839421270254639990631642963459819479404466383053892510923125353447459) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4e6b95c9d077413d
  have hBridge24 : q11EdgeS004G006082P07AtanShifted.hi = N3.frac (219298422293223415486137399645036605969788731745879183935801642385156041754212027078649103478892206369481714248733949915683685500130139809493198177683865293250509151590973433) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_47e7caba0dc6da7c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) - (219298422293223415486137399645036605969788731745879183935801642385156041754212027078649103478892206369481714248733949915683685500130139809493198177683865293250509151590973433 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (442455091377076496798804561151117635656766491509318717718134995519775876936779448710168209312533146530137623636918995638894292084433634344995481021705133110849059983613198343 : Int) * 100000000000000000000 * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G006082P07AtanShifted.hi) = N3.frac (442455091377076496798804561151117635656766491509318717718134995519775876936779448710168209312533146530137623636918995638894292084433634344995481021705133110849059983613198343) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (1096492111464201271833815363590183418781424422767778981049019082092179846795942703315279030268444623486773839421270254639990631642963459819479404466383053892510923125353447459 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2212275456887298289601426574671493625818119131357753327492921153215623307619177165605656844178614181391659771529053069758532234186035835481436148053498324380136007088186228701 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G006082P07AtanShifted.lo) = N3.frac (2212275456887298289601426574671493625818119131357753327492921153215623307619177165605656844178614181391659771529053069758532234186035835481436148053498324380136007088186228701) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G006082P07AtanPositive.lo = N3.frac (442455091377076496798804561151117635656766491509318717718134995519775876936779448710168209312533146530137623636918995638894292084433634344995481021705133110849059983613198343) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_25117019e2d11e5f
  have hBridge46 : q11EdgeS004G006082P07AtanPositive.hi = N3.frac (2212275456887298289601426574671493625818119131357753327492921153215623307619177165605656844178614181391659771529053069758532234186035835481436148053498324380136007088186228701) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_998daecbfb4225de
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (442455091377076496798804561151117635656766491509318717718134995519775876936779448710168209312533146530137623636918995638894292084433634344995481021705133110849059983613198343 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (442455091377076496798804561151117635656766491509318717718134995519775876936779448710168209312533146530137623636918995638894292084433634344995481021705133110849059983613198343 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G006082P07AtanShifted.hi) = q11EdgeS004G006082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (2212275456887298289601426574671493625818119131357753327492921153215623307619177165605656844178614181391659771529053069758532234186035835481436148053498324380136007088186228701 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2212275456887298289601426574671493625818119131357753327492921153215623307619177165605656844178614181391659771529053069758532234186035835481436148053498324380136007088186228701 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G006082P07AtanShifted.lo) = q11EdgeS004G006082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G006082P07AtanValue_exact : atanI q11EdgeS004G006082P07AtanArgument = q11EdgeS004G006082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G006082P07AtanArgument q11EdgeS004G006082P07AtanMagnitude q11EdgeS004G006082P07AtanPositive q11EdgeS004G006082P07AtanValue
    q11EdgeS004G006082P07AtanMagnitude_exact q11EdgeS004G006082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082P07AtanArgument = N3.frac (183075536161586946067) (104954838459375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (104954838459375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104954838459374999999 rfl
  have hInt7 : (0 : Int) * 104954838459375000000 ≤ (183075536161586946067 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 183075536161586946067 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G006082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G006082P07AtanPositive.lo = N3.frac (442455091377076496798804561151117635656766491509318717718134995519775876936779448710168209312533146530137623636918995638894292084433634344995481021705133110849059983613198343) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_25117019e2d11e5f
  have hBridge10 : q11EdgeS004G006082P07AtanPositive.hi = N3.frac (2212275456887298289601426574671493625818119131357753327492921153215623307619177165605656844178614181391659771529053069758532234186035835481436148053498324380136007088186228701) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_998daecbfb4225de
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1154762426974 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (442455091377076496798804561151117635656766491509318717718134995519775876936779448710168209312533146530137623636918995638894292084433634344995481021705133110849059983613198343 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 392680986288471099208623955444057935571868254333475076240887440160230617555610478704037217049766169856141991249826962165757907918969544838094395930432159222011596069475975168 rfl
  have hInt13 : (442455091377076496798804561151117635656766491509318717718134995519775876936779448710168209312533146530137623636918995638894292084433634344995481021705133110849059983613198343 : Int) * 1099511627776 < ((1154762426974 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 28604384947762359462073558537654075318413576992267362165612158913741802041671136509439643832577695169177124997390018973128352998485905247868985570320531977988403930524024831 rfl
  have hBridge14 : (rdn q11EdgeS004G006082P07AtanPositive.lo) = N3.frac (1154762426974) 1099511627776 := root129_rdn_cert (1154762426974 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1154762426976 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (2212275456887298289601426574671493625818119131357753327492921153215623307619177165605656844178614181391659771529053069758532234186035835481436148053498324380136007088186228701 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1963428617160094560694181682641035916540926269802507084208810632956817986492564654004060754124951876793225059227965046834567465321761762574299173618181753800714298463119998975 rfl
  have hInt17 : (2212275456887298289601426574671493625818119131357753327492921153215623307619177165605656844178614181391659771529053069758532234186035835481436148053498324380136007088186228701 : Int) * 1099511627776 ≤ (1154762426976 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 142998239021072732659305887267524137910482886826205107823687362413044111493843422063323550286767448333370522008119858859863839265515487855517733885581702199285701536880001024 rfl
  have hBridge18 : (rup q11EdgeS004G006082P07AtanPositive.hi) = N3.frac (1154762426976) 1099511627776 := root129_rup_cert (1154762426976 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G006082P07AtanValue.lo = N3.frac (577381213487) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G006082P07AtanValue.hi = N3.frac (36086325843) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1154762426974 : Int) * 549755813888 = (577381213487 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G006082P07AtanPositive.lo) = q11EdgeS004G006082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1154762426976 : Int) * 34359738368 = (36086325843 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G006082P07AtanPositive.hi) = q11EdgeS004G006082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G006082P07 : EV := ⟨⟨((-106709674383 : Rat) / 549755813888), ((-53354837189 : Rat) / 274877906944)⟩, ⟨((239681887411 : Rat) / 1099511627776), ((119840943709 : Rat) / 549755813888)⟩, ⟨((577381213487 : Rat) / 549755813888), ((36086325843 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS004G006082P07AtU_exact : edge q11EdgeS004G006082P07U q11EdgeS004G006082Y = q11EdgeS004G006082P07 := by
  refine q11Edge082_exact q11EdgeS004G006082P07U q11EdgeS004G006082Y q11EdgeS004G006082P07LogArgument q11EdgeS004G006082P07AtanArgument q11EdgeS004G006082P07LogValue q11EdgeS004G006082P07AtanValue q11EdgeS004G006082P07
    q11EdgeS004G006082P07LogArgument_exact q11EdgeS004G006082P07AtanArgument_exact q11EdgeS004G006082P07LogValue_exact q11EdgeS004G006082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082P07U = N3.frac (183075536161586946067) (169693549120461930625) := rfl
  have hBridge5 : q11EdgeS004G006082Y = N3.frac (167927741535000000) (271509678592739089) := rfl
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
  have hInt17 : 0 < (169693549120461930625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 169693549120461930624 rfl
  have hInt18 : (0 : Int) * 169693549120461930625 ≤ (183075536161586946067 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 183075536161586946067 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G006082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (271509678592739089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 271509678592739088 rfl
  have hInt22 : (0 : Int) * 271509678592739089 ≤ (167927741535000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 167927741535000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G006082P07LogValue.lo = N3.frac (239681887411) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G006082P07LogValue.hi = N3.frac (119840943709) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (239681887411 : Int) * (1099511627776 : Int) = (239681887411 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P07LogValue.lo) = N3.frac (239681887411) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (119840943709 : Int) * (549755813888 : Int) = (119840943709 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P07LogValue.hi) = N3.frac (119840943709) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G006082P07AtanValue.lo = N3.frac (577381213487) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G006082P07AtanValue.hi = N3.frac (36086325843) (34359738368) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((239681887411 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-859829740365 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P07LogValue.lo) - (1 : Rat)) = N3.frac (-859829740365) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (169693549120461930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (37316006083305142090106667008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (183075536161586946067 : Int) * (-859829740365 : Int) * (37316006083305142090106667008000 : Int) = (-31482758145000094504632373578891 : Int) * 169693549120461930625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G006082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P07LogValue.lo) - (1 : Rat))) = N3.frac (-31482758145000094504632373578891) (37316006083305142090106667008000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2332250380206571380631666688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (167927741535000000 : Int) * (577381213487 : Int) * (2332250380206571380631666688 : Int) = (1514973799775149876289765625 : Int) * 271509678592739089 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G006082Y * q11EdgeS004G006082P07AtanValue.lo) = N3.frac (1514973799775149876289765625) (2332250380206571380631666688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (37316006083305142090106667008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2332250380206571380631666688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (37316006083305142090106667008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-31482758145000094504632373578891 : Int) * 2332250380206571380631666688 + (1514973799775149876289765625 : Int) * 37316006083305142090106667008000) * (37316006083305142090106667008000 : Int) = (-7243177348597696483996123578891 : Int) * 37316006083305142090106667008000 * 2332250380206571380631666688 := rfl
  have hBridge57 : ((q11EdgeS004G006082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082P07AtanValue.lo)) = N3.frac (-7243177348597696483996123578891) (37316006083305142090106667008000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((119840943709 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-429914870179 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P07LogValue.hi) - (1 : Rat)) = N3.frac (-429914870179) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (169693549120461930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (93290015208262855225266667520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (183075536161586946067 : Int) * (-429914870179 : Int) * (93290015208262855225266667520000 : Int) = (-78706895361859471885015379635993 : Int) * 169693549120461930625 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G006082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P07LogValue.hi) - (1 : Rat))) = N3.frac (-78706895361859471885015379635993) (93290015208262855225266667520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (145765648762910711289479168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (167927741535000000 : Int) * (36086325843 : Int) * (145765648762910711289479168 : Int) = (94685862486110859203203125 : Int) * 271509678592739089 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS004G006082Y * q11EdgeS004G006082P07AtanValue.hi) = N3.frac (94685862486110859203203125) (145765648762910711289479168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (93290015208262855225266667520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (145765648762910711289479168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (93290015208262855225266667520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-78706895361859471885015379635993 : Int) * 145765648762910711289479168 + (94685862486110859203203125 : Int) * 93290015208262855225266667520000) * (93290015208262855225266667520000 : Int) = (-18107943370748521994965379635993 : Int) * 93290015208262855225266667520000 * 145765648762910711289479168 := rfl
  have hBridge77 : ((q11EdgeS004G006082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082P07AtanValue.hi)) = N3.frac (-18107943370748521994965379635993) (93290015208262855225266667520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (37316006083305142090106667008000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-213419348766 : Int) * 37316006083305142090106667008000 ≤ (-7243177348597696483996123578891 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20172717647091194821679549251584 rfl
  have hInt80 : (-7243177348597696483996123578891 : Int) * 1099511627776 < ((-213419348766 : Int)+1) * 37316006083305142090106667008000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17143288436213947268427117756415 rfl
  have hBridge81 : (rdn ((q11EdgeS004G006082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082P07AtanValue.lo))) = N3.frac (-213419348766) 1099511627776 := root129_rdn_cert (-213419348766 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (93290015208262855225266667520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-213419348756 : Int)-1) * 93290015208262855225266667520000 < (-18107943370748521994965379635993 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30748605219263273441578484498431 rfl
  have hInt84 : (-18107943370748521994965379635993 : Int) * 1099511627776 ≤ (-213419348756 : Int) * 93290015208262855225266667520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62541409988999581783688183021568 rfl
  have hBridge85 : (rup ((q11EdgeS004G006082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082P07AtanValue.hi))) = N3.frac (-213419348756) 1099511627776 := root129_rup_cert (-213419348756 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G006082P07.g.lo = N3.frac (-106709674383) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-213419348766 : Int) * 549755813888 = (-106709674383 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G006082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082P07AtanValue.lo))) = q11EdgeS004G006082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G006082P07.g.hi = N3.frac (-53354837189) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-213419348756 : Int) * 274877906944 = (-53354837189 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G006082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082P07AtanValue.hi))) = q11EdgeS004G006082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G006082P07.l.lo = N3.frac (239681887411) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (239681887411 : Int) * 1099511627776 = (239681887411 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P07LogValue.lo) = q11EdgeS004G006082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G006082P07.l.hi = N3.frac (119840943709) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (119840943709 : Int) * 549755813888 = (119840943709 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P07LogValue.hi) = q11EdgeS004G006082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G006082P07.a.lo = N3.frac (577381213487) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (577381213487 : Int) * 549755813888 = (577381213487 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G006082P07AtanValue.lo = q11EdgeS004G006082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G006082P07.a.hi = N3.frac (36086325843) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (36086325843 : Int) * 34359738368 = (36086325843 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS004G006082P07AtanValue.hi = q11EdgeS004G006082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G006082P07_exact : edge (q11EdgeS004G006082X - pinnedEdge 7) q11EdgeS004G006082Y = q11EdgeS004G006082P07 := by
  rw [q11EdgeS004G006082P07U_exact]
  exact q11EdgeS004G006082P07AtU_exact

end Li2Lean.P0.Q11Data
end
