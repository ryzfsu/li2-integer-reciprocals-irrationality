/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G004.Coordinates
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
def q11EdgeS001G004082P05U : Rat := ((239094497740624855493 : Rat) / 156432161782457222500)
def q11EdgeS001G004082P05LogArgument : Rat := ((57315440506620401708157283116027132273049 : Rat) / 24471021239932870023704950042414506250000)
def q11EdgeS001G004082P05AtanArgument : Rat := ((239094497740624855493 : Rat) / 12217268793750000000)
theorem q11EdgeS001G004082P05U_exact : q11EdgeS001G004082X - pinnedEdge 5 = q11EdgeS001G004082P05U := by
  have hBridge1 : q11EdgeS001G004082X = N3.frac (751945278600549850361) (312864323564914445000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156432161782457222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751945278600549850361 : Int) * 32 - (28 : Int) * 312864323564914445000) * (156432161782457222500 : Int) = (239094497740624855493 : Int) * 312864323564914445000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G004082X - pinnedEdge 5) = N3.frac (239094497740624855493) (156432161782457222500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G004082P05U = N3.frac (239094497740624855493) (156432161782457222500) := rfl
  have hInt9 : (156432161782457222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (156432161782457222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (239094497740624855493 : Int) * 156432161782457222500 = (239094497740624855493 : Int) * 156432161782457222500 := rfl
  have hBridge12 : (q11EdgeS001G004082X - pinnedEdge 5) = q11EdgeS001G004082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G004082P05LogArgument_exact : q11EdgeS001G004082P05U ^ 2 + q11EdgeS001G004082Y ^ 2 = q11EdgeS001G004082P05LogArgument := by
  have hBridge1 : q11EdgeS001G004082P05U = N3.frac (239094497740624855493) (156432161782457222500) := rfl
  have hInt2 : (156432161782457222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (156432161782457222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24471021239932870023704950042414506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239094497740624855493 : Int) * (239094497740624855493 : Int) * (24471021239932870023704950042414506250000 : Int) = (57166178849841664128118220616027132273049 : Int) * 156432161782457222500 * 156432161782457222500 := rfl
  have hBridge6 : (q11EdgeS001G004082P05U * q11EdgeS001G004082P05U) = N3.frac (57166178849841664128118220616027132273049) (24471021239932870023704950042414506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P05U ^ 2) = (q11EdgeS001G004082P05U * q11EdgeS001G004082P05U) := pow_two q11EdgeS001G004082P05U
  have hBridge8 : (q11EdgeS001G004082P05U ^ 2) = N3.frac (57166178849841664128118220616027132273049) (24471021239932870023704950042414506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082Y = N3.frac (4886907517500000) (62572864712982889) := rfl
  have hInt10 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3915363398389259203792792006786321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4886907517500000 : Int) * (4886907517500000 : Int) * (3915363398389259203792792006786321 : Int) = (23881865084598012806250000000000 : Int) * 62572864712982889 * 62572864712982889 := rfl
  have hBridge14 : (q11EdgeS001G004082Y * q11EdgeS001G004082Y) = N3.frac (23881865084598012806250000000000) (3915363398389259203792792006786321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G004082Y ^ 2) = (q11EdgeS001G004082Y * q11EdgeS001G004082Y) := pow_two q11EdgeS001G004082Y
  have hBridge16 : (q11EdgeS001G004082Y ^ 2) = N3.frac (23881865084598012806250000000000) (3915363398389259203792792006786321) := hBridge15.trans hBridge14
  have hInt17 : (24471021239932870023704950042414506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3915363398389259203792792006786321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24471021239932870023704950042414506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((57166178849841664128118220616027132273049 : Int) * 3915363398389259203792792006786321 + (23881865084598012806250000000000 : Int) * 24471021239932870023704950042414506250000) * (24471021239932870023704950042414506250000 : Int) = (57315440506620401708157283116027132273049 : Int) * 24471021239932870023704950042414506250000 * 3915363398389259203792792006786321 := rfl
  have hBridge21 : ((q11EdgeS001G004082P05U ^ 2) + (q11EdgeS001G004082Y ^ 2)) = N3.frac (57315440506620401708157283116027132273049) (24471021239932870023704950042414506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G004082P05LogArgument = N3.frac (57315440506620401708157283116027132273049) (24471021239932870023704950042414506250000) := rfl
  have hInt23 : (24471021239932870023704950042414506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24471021239932870023704950042414506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57315440506620401708157283116027132273049 : Int) * 24471021239932870023704950042414506250000 = (57315440506620401708157283116027132273049 : Int) * 24471021239932870023704950042414506250000 := rfl
  have hBridge26 : ((q11EdgeS001G004082P05U ^ 2) + (q11EdgeS001G004082Y ^ 2)) = q11EdgeS001G004082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G004082P05AtanArgument_exact : q11EdgeS001G004082P05U / q11EdgeS001G004082Y = q11EdgeS001G004082P05AtanArgument := by
  have hBridge1 : q11EdgeS001G004082P05U = N3.frac (239094497740624855493) (156432161782457222500) := rfl
  have hBridge2 : q11EdgeS001G004082Y = N3.frac (4886907517500000) (62572864712982889) := rfl
  have hInt3 : (156432161782457222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12217268793750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4886907517500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (239094497740624855493 : Int) * 62572864712982889 * (12217268793750000000 : Int) = (239094497740624855493 : Int) * 156432161782457222500 * (4886907517500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G004082P05U / q11EdgeS001G004082Y) = N3.frac (239094497740624855493) (12217268793750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G004082P05AtanArgument = N3.frac (239094497740624855493) (12217268793750000000) := rfl
  have hInt10 : (12217268793750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12217268793750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (239094497740624855493 : Int) * 12217268793750000000 = (239094497740624855493 : Int) * 12217268793750000000 := rfl
  have hBridge13 : (q11EdgeS001G004082P05U / q11EdgeS001G004082Y) = q11EdgeS001G004082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G004082P05LogK : Int := 1
def q11EdgeS001G004082P05LogDown : Rat := ((1287624915001 : Rat) / 1099511627776)
def q11EdgeS001G004082P05LogUp : Rat := ((643812457501 : Rat) / 549755813888)
def q11EdgeS001G004082P05LogY : Rat := ((188113287225 : Rat) / 2387136542777)
theorem q11EdgeS001G004082P05LogK_exact : logRed q11EdgeS001G004082P05LogArgument = q11EdgeS001G004082P05LogK := by
  have hBridge1 : q11EdgeS001G004082P05LogArgument = N3.frac (57315440506620401708157283116027132273049) (24471021239932870023704950042414506250000) := rfl
  have hInt2 : (24471021239932870023704950042414506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-4559597711183631717421967383557792450551 : Int) * 57315440506620401708157283116027132273049 + (10679380675907782560572091713068456946490 : Int) * 24471021239932870023704950042414506250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G004082P05LogArgument.num = (57315440506620401708157283116027132273049 : Int) ∧ q11EdgeS001G004082P05LogArgument.den = (24471021239932870023704950042414506250000 : Nat) := N3.canonical hInt2 (-4559597711183631717421967383557792450551) (10679380675907782560572091713068456946490) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 57315440506620401708157283116027132273049 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (57315440506620401708157283116027132273049 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 57315440506620401708157283116027132273049 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24471021239932870023704950042414506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24471021239932870023704950042414506250000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24471021239932870023704950042414506250000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (24471021239932870023704950042414506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (48942042479865740047409900084829012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57315440506620401708157283116027132273049 : Int) * 1 * (48942042479865740047409900084829012500000 : Int) = (57315440506620401708157283116027132273049 : Int) * 24471021239932870023704950042414506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G004082P05LogArgument / pow2z (1 : Int)) = N3.frac (57315440506620401708157283116027132273049) (48942042479865740047409900084829012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (48942042479865740047409900084829012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48942042479865740047409900084829012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (57315440506620401708157283116027132273049 : Int) * 3 ≤ (4 : Int) * 48942042479865740047409900084829012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23821848399601755065167750991234653180853 rfl
  have hBridge42 : (q11EdgeS001G004082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (48942042479865740047409900084829012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48942042479865740047409900084829012499999 rfl
  have hInt45 : (2 : Int) * 48942042479865740047409900084829012500000 ≤ (57315440506620401708157283116027132273049 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74062236560129725029652049178423371819147 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G004082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G004082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G004082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 57315440506620401708157283116027132273049 : Int) - (Nat.log2 24471021239932870023704950042414506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G004082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G004082P05LogDown_exact : rdn (q11EdgeS001G004082P05LogArgument / pow2z q11EdgeS001G004082P05LogK) = q11EdgeS001G004082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G004082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G004082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G004082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P05LogArgument = N3.frac (57315440506620401708157283116027132273049) (24471021239932870023704950042414506250000) := rfl
  have hInt10 : (24471021239932870023704950042414506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48942042479865740047409900084829012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57315440506620401708157283116027132273049 : Int) * 1 * (48942042479865740047409900084829012500000 : Int) = (57315440506620401708157283116027132273049 : Int) * 24471021239932870023704950042414506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P05LogArgument / pow2z q11EdgeS001G004082P05LogK) = N3.frac (57315440506620401708157283116027132273049) (48942042479865740047409900084829012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (48942042479865740047409900084829012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1287624915001 : Int) * 48942042479865740047409900084829012500000 ≤ (57315440506620401708157283116027132273049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20229204228890949398813769790102372109024 rfl
  have hInt18 : (57315440506620401708157283116027132273049 : Int) * 1099511627776 < ((1287624915001 : Int)+1) * 48942042479865740047409900084829012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28712838250974790648596130294726640390975 rfl
  have hBridge19 : (rdn (q11EdgeS001G004082P05LogArgument / pow2z q11EdgeS001G004082P05LogK)) = N3.frac (1287624915001) 1099511627776 := root129_rdn_cert (1287624915001 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G004082P05LogDown = N3.frac (1287624915001) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1287624915001 : Int) * 1099511627776 = (1287624915001 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G004082P05LogArgument / pow2z q11EdgeS001G004082P05LogK)) = q11EdgeS001G004082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G004082P05LogUp_exact : rup (q11EdgeS001G004082P05LogArgument / pow2z q11EdgeS001G004082P05LogK) = q11EdgeS001G004082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G004082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G004082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G004082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P05LogArgument = N3.frac (57315440506620401708157283116027132273049) (24471021239932870023704950042414506250000) := rfl
  have hInt10 : (24471021239932870023704950042414506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48942042479865740047409900084829012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57315440506620401708157283116027132273049 : Int) * 1 * (48942042479865740047409900084829012500000 : Int) = (57315440506620401708157283116027132273049 : Int) * 24471021239932870023704950042414506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P05LogArgument / pow2z q11EdgeS001G004082P05LogK) = N3.frac (57315440506620401708157283116027132273049) (48942042479865740047409900084829012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (48942042479865740047409900084829012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1287624915002 : Int)-1) * 48942042479865740047409900084829012500000 < (57315440506620401708157283116027132273049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20229204228890949398813769790102372109023 rfl
  have hInt18 : (57315440506620401708157283116027132273049 : Int) * 1099511627776 ≤ (1287624915002 : Int) * 48942042479865740047409900084829012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28712838250974790648596130294726640390976 rfl
  have hBridge19 : (rup (q11EdgeS001G004082P05LogArgument / pow2z q11EdgeS001G004082P05LogK)) = N3.frac (1287624915002) 1099511627776 := root129_rup_cert (1287624915002 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G004082P05LogUp = N3.frac (643812457501) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1287624915002 : Int) * 549755813888 = (643812457501 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G004082P05LogArgument / pow2z q11EdgeS001G004082P05LogK)) = q11EdgeS001G004082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G004082P05LogY_exact : logCoordinate q11EdgeS001G004082P05LogDown = q11EdgeS001G004082P05LogY := by
  have hBridge1 : q11EdgeS001G004082P05LogDown = N3.frac (1287624915001) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1287624915001 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (188113287225 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G004082P05LogDown - (1 : Rat)) = N3.frac (188113287225) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1287624915001 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2387136542777 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G004082P05LogDown + (1 : Rat)) = N3.frac (2387136542777) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2387136542777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2387136542777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (188113287225 : Int) * 1099511627776 * (2387136542777 : Int) = (188113287225 : Int) * 1099511627776 * (2387136542777 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G004082P05LogDown - (1 : Rat)) / (q11EdgeS001G004082P05LogDown + (1 : Rat))) = N3.frac (188113287225) (2387136542777) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G004082P05LogDown = ((q11EdgeS001G004082P05LogDown - (1 : Rat)) / (q11EdgeS001G004082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G004082P05LogDown = N3.frac (188113287225) (2387136542777) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G004082P05LogY = N3.frac (188113287225) (2387136542777) := rfl
  have hInt23 : (2387136542777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2387136542777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (188113287225 : Int) * 2387136542777 = (188113287225 : Int) * 2387136542777 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G004082P05LogDown = q11EdgeS001G004082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G004082P05LogH0 : Rat := ((66231821516613921723377339299299042106341879981214979119355936260763315018382484277636853909834076672920588797407272845181764 : Rat) / 66094496140385510636666814662503014440364284413318862693722994948669030051387438485342938675337355629630841906572774215346139)
def q11EdgeS001G004082P05LogH1 : Rat := ((11642147758703504124727382149790030767445043833249038750123286920100676488596571772441707892072581291 : Rat) / 34796216848545433466397888856123718901394386394874914981024402962058842909440680539876234926074011873)
def q11EdgeS001G004082P05LogH2 : Rat := ((2044502643931804402195719504318106344994549957935182251920720804327339641504 : Rat) / 10177151886690742343088913784323922457680547083626583916448701480666786441895)
def q11EdgeS001G004082P05LogH3 : Rat := ((51275139910055635396275488311253277583287722550193 : Rat) / 357192005012243505249567883970868981663921125943851)
def q11EdgeS001G004082P05LogH4 : Rat := ((63001109091949965593394644 : Rat) / 564143666512271467136301171)
def q11EdgeS001G004082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G004082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G004082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G004082P05LogP1 : Rat := ((35386608830595348200625 : Rat) / 5698420873861327950871729)
def q11EdgeS001G004082P05LogP2 : Rat := ((1252212084529568676686676912517487425250390625 : Rat) / 32472000455658500477233443997351725605811011449441)
def q11EdgeS001G004082P05LogP3 : Rat := ((44311539208192243541857735487121233538557454529043102998672119140625 : Rat) / 185039125212558951692525705169525862866919037884119707571794572375759753489)
def q11EdgeS001G004082P05LogP4 : Rat := ((1568035104641887648790334806644095373708004200148170742135456357629778624613476715087890625 : Rat) / 1054430813592285862618117844124961178830132921056815605485587968547237663922444864844734391699212481)
def q11EdgeS001G004082P05LogP5 : Rat := ((55487444880604122338617381884159025803644680746158293326716348810697176961220615657209265315152130222320556640625 : Rat) / 6008590558216864603333346787500274040033116764847169335792999540788093641035221680485721697757941420875531082415706746849649)
def q11EdgeS001G004082P05LogP6 : Rat := ((1963512506999158481749064627970717044882533254078088856461988746043458244216220428649067540094149342032932516985649986326694488525390625 : Rat) / 34239477859429069909385758993779561001860621909112111181868847862111191670693122329194540750427165128736909225125587498551774429331915758114047673121)
theorem q11EdgeS001G004082P05LogH6_exact : hsum (q11EdgeS001G004082P05LogY ^ 2) 6 0 = q11EdgeS001G004082P05LogH6 := by
  have hBridge1 : q11EdgeS001G004082P05LogY = N3.frac (188113287225) (2387136542777) := rfl
  have hInt2 : (2387136542777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387136542777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5698420873861327950871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188113287225 : Int) * (188113287225 : Int) * (5698420873861327950871729 : Int) = (35386608830595348200625 : Int) * 2387136542777 * 2387136542777 := rfl
  have hBridge6 : (q11EdgeS001G004082P05LogY * q11EdgeS001G004082P05LogY) = N3.frac (35386608830595348200625) (5698420873861327950871729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P05LogY ^ 2) = (q11EdgeS001G004082P05LogY * q11EdgeS001G004082P05LogY) := pow_two q11EdgeS001G004082P05LogY
  have hBridge8 : (q11EdgeS001G004082P05LogY ^ 2) = N3.frac (35386608830595348200625) (5698420873861327950871729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G004082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G004082P05LogH5_exact : hsum (q11EdgeS001G004082P05LogY ^ 2) 5 1 = q11EdgeS001G004082P05LogH5 := by
  have hBridge1 : q11EdgeS001G004082P05LogY = N3.frac (188113287225) (2387136542777) := rfl
  have hInt2 : (2387136542777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387136542777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5698420873861327950871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188113287225 : Int) * (188113287225 : Int) * (5698420873861327950871729 : Int) = (35386608830595348200625 : Int) * 2387136542777 * 2387136542777 := rfl
  have hBridge6 : (q11EdgeS001G004082P05LogY * q11EdgeS001G004082P05LogY) = N3.frac (35386608830595348200625) (5698420873861327950871729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P05LogY ^ 2) = (q11EdgeS001G004082P05LogY * q11EdgeS001G004082P05LogY) := pow_two q11EdgeS001G004082P05LogY
  have hBridge8 : (q11EdgeS001G004082P05LogY ^ 2) = N3.frac (35386608830595348200625) (5698420873861327950871729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5698420873861327950871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35386608830595348200625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5698420873861327950871729 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G004082P05LogY ^ 2) * q11EdgeS001G004082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G004082P05LogY ^ 2) * q11EdgeS001G004082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G004082P05LogY ^ 2) * q11EdgeS001G004082P05LogH6)) = q11EdgeS001G004082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082P05LogY ^ 2) 5 0 q11EdgeS001G004082P05LogH6 q11EdgeS001G004082P05LogH5 q11EdgeS001G004082P05LogH6_exact hBridge32
theorem q11EdgeS001G004082P05LogH4_exact : hsum (q11EdgeS001G004082P05LogY ^ 2) 4 2 = q11EdgeS001G004082P05LogH4 := by
  have hBridge1 : q11EdgeS001G004082P05LogY = N3.frac (188113287225) (2387136542777) := rfl
  have hInt2 : (2387136542777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387136542777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5698420873861327950871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188113287225 : Int) * (188113287225 : Int) * (5698420873861327950871729 : Int) = (35386608830595348200625 : Int) * 2387136542777 * 2387136542777 := rfl
  have hBridge6 : (q11EdgeS001G004082P05LogY * q11EdgeS001G004082P05LogY) = N3.frac (35386608830595348200625) (5698420873861327950871729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P05LogY ^ 2) = (q11EdgeS001G004082P05LogY * q11EdgeS001G004082P05LogY) := pow_two q11EdgeS001G004082P05LogY
  have hBridge8 : (q11EdgeS001G004082P05LogY ^ 2) = N3.frac (35386608830595348200625) (5698420873861327950871729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P05LogH4 = N3.frac (63001109091949965593394644) (564143666512271467136301171) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5698420873861327950871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62682629612474607459589019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35386608830595348200625 : Int) * (1 : Int) * (62682629612474607459589019 : Int) = (35386608830595348200625 : Int) * 5698420873861327950871729 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G004082P05LogY ^ 2) * q11EdgeS001G004082P05LogH5) = N3.frac (35386608830595348200625) (62682629612474607459589019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62682629612474607459589019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (564143666512271467136301171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62682629612474607459589019 + (35386608830595348200625 : Int) * 9) * (564143666512271467136301171 : Int) = (63001109091949965593394644 : Int) * 9 * 62682629612474607459589019 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G004082P05LogY ^ 2) * q11EdgeS001G004082P05LogH5)) = N3.frac (63001109091949965593394644) (564143666512271467136301171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (564143666512271467136301171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (564143666512271467136301171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63001109091949965593394644 : Int) * 564143666512271467136301171 = (63001109091949965593394644 : Int) * 564143666512271467136301171 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G004082P05LogY ^ 2) * q11EdgeS001G004082P05LogH5)) = q11EdgeS001G004082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082P05LogY ^ 2) 4 1 q11EdgeS001G004082P05LogH5 q11EdgeS001G004082P05LogH4 q11EdgeS001G004082P05LogH5_exact hBridge32
theorem q11EdgeS001G004082P05LogH3_exact : hsum (q11EdgeS001G004082P05LogY ^ 2) 3 3 = q11EdgeS001G004082P05LogH3 := by
  have hBridge1 : q11EdgeS001G004082P05LogY = N3.frac (188113287225) (2387136542777) := rfl
  have hInt2 : (2387136542777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387136542777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5698420873861327950871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188113287225 : Int) * (188113287225 : Int) * (5698420873861327950871729 : Int) = (35386608830595348200625 : Int) * 2387136542777 * 2387136542777 := rfl
  have hBridge6 : (q11EdgeS001G004082P05LogY * q11EdgeS001G004082P05LogY) = N3.frac (35386608830595348200625) (5698420873861327950871729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P05LogY ^ 2) = (q11EdgeS001G004082P05LogY * q11EdgeS001G004082P05LogY) := pow_two q11EdgeS001G004082P05LogY
  have hBridge8 : (q11EdgeS001G004082P05LogY ^ 2) = N3.frac (35386608830595348200625) (5698420873861327950871729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P05LogH3 = N3.frac (51275139910055635396275488311253277583287722550193) (357192005012243505249567883970868981663921125943851) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082P05LogH4 = N3.frac (63001109091949965593394644) (564143666512271467136301171) := rfl
  have hInt19 : (5698420873861327950871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (564143666512271467136301171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (357192005012243505249567883970868981663921125943851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35386608830595348200625 : Int) * (63001109091949965593394644 : Int) * (357192005012243505249567883970868981663921125943851 : Int) = (247710622592277503480076315414851631298990272500 : Int) * 5698420873861327950871729 * 564143666512271467136301171 := rfl
  have hBridge23 : ((q11EdgeS001G004082P05LogY ^ 2) * q11EdgeS001G004082P05LogH4) = N3.frac (247710622592277503480076315414851631298990272500) (357192005012243505249567883970868981663921125943851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (357192005012243505249567883970868981663921125943851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (357192005012243505249567883970868981663921125943851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 357192005012243505249567883970868981663921125943851 + (247710622592277503480076315414851631298990272500 : Int) * 7) * (357192005012243505249567883970868981663921125943851 : Int) = (51275139910055635396275488311253277583287722550193 : Int) * 7 * 357192005012243505249567883970868981663921125943851 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G004082P05LogY ^ 2) * q11EdgeS001G004082P05LogH4)) = N3.frac (51275139910055635396275488311253277583287722550193) (357192005012243505249567883970868981663921125943851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (357192005012243505249567883970868981663921125943851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (357192005012243505249567883970868981663921125943851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51275139910055635396275488311253277583287722550193 : Int) * 357192005012243505249567883970868981663921125943851 = (51275139910055635396275488311253277583287722550193 : Int) * 357192005012243505249567883970868981663921125943851 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G004082P05LogY ^ 2) * q11EdgeS001G004082P05LogH4)) = q11EdgeS001G004082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082P05LogY ^ 2) 3 2 q11EdgeS001G004082P05LogH4 q11EdgeS001G004082P05LogH3 q11EdgeS001G004082P05LogH4_exact hBridge32
theorem q11EdgeS001G004082P05LogH2_exact : hsum (q11EdgeS001G004082P05LogY ^ 2) 2 4 = q11EdgeS001G004082P05LogH2 := by
  have hBridge1 : q11EdgeS001G004082P05LogY = N3.frac (188113287225) (2387136542777) := rfl
  have hInt2 : (2387136542777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387136542777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5698420873861327950871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188113287225 : Int) * (188113287225 : Int) * (5698420873861327950871729 : Int) = (35386608830595348200625 : Int) * 2387136542777 * 2387136542777 := rfl
  have hBridge6 : (q11EdgeS001G004082P05LogY * q11EdgeS001G004082P05LogY) = N3.frac (35386608830595348200625) (5698420873861327950871729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P05LogY ^ 2) = (q11EdgeS001G004082P05LogY * q11EdgeS001G004082P05LogY) := pow_two q11EdgeS001G004082P05LogY
  have hBridge8 : (q11EdgeS001G004082P05LogY ^ 2) = N3.frac (35386608830595348200625) (5698420873861327950871729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P05LogH2 = N3.frac (2044502643931804402195719504318106344994549957935182251920720804327339641504) (10177151886690742343088913784323922457680547083626583916448701480666786441895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082P05LogH3 = N3.frac (51275139910055635396275488311253277583287722550193) (357192005012243505249567883970868981663921125943851) := rfl
  have hInt19 : (5698420873861327950871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (357192005012243505249567883970868981663921125943851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2035430377338148468617782756864784491536109416725316783289740296133357288379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35386608830595348200625 : Int) * (51275139910055635396275488311253277583287722550193 : Int) * (2035430377338148468617782756864784491536109416725316783289740296133357288379 : Int) = (1814453318731186715587349490664370691688108241973093726196101638796470625 : Int) * 5698420873861327950871729 * 357192005012243505249567883970868981663921125943851 := rfl
  have hBridge23 : ((q11EdgeS001G004082P05LogY ^ 2) * q11EdgeS001G004082P05LogH3) = N3.frac (1814453318731186715587349490664370691688108241973093726196101638796470625) (2035430377338148468617782756864784491536109416725316783289740296133357288379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2035430377338148468617782756864784491536109416725316783289740296133357288379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10177151886690742343088913784323922457680547083626583916448701480666786441895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2035430377338148468617782756864784491536109416725316783289740296133357288379 + (1814453318731186715587349490664370691688108241973093726196101638796470625 : Int) * 5) * (10177151886690742343088913784323922457680547083626583916448701480666786441895 : Int) = (2044502643931804402195719504318106344994549957935182251920720804327339641504 : Int) * 5 * 2035430377338148468617782756864784491536109416725316783289740296133357288379 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G004082P05LogY ^ 2) * q11EdgeS001G004082P05LogH3)) = N3.frac (2044502643931804402195719504318106344994549957935182251920720804327339641504) (10177151886690742343088913784323922457680547083626583916448701480666786441895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10177151886690742343088913784323922457680547083626583916448701480666786441895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10177151886690742343088913784323922457680547083626583916448701480666786441895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2044502643931804402195719504318106344994549957935182251920720804327339641504 : Int) * 10177151886690742343088913784323922457680547083626583916448701480666786441895 = (2044502643931804402195719504318106344994549957935182251920720804327339641504 : Int) * 10177151886690742343088913784323922457680547083626583916448701480666786441895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G004082P05LogY ^ 2) * q11EdgeS001G004082P05LogH3)) = q11EdgeS001G004082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082P05LogY ^ 2) 2 3 q11EdgeS001G004082P05LogH3 q11EdgeS001G004082P05LogH2 q11EdgeS001G004082P05LogH3_exact hBridge32
theorem q11EdgeS001G004082P05LogH1_exact : hsum (q11EdgeS001G004082P05LogY ^ 2) 1 5 = q11EdgeS001G004082P05LogH1 := by
  have hBridge1 : q11EdgeS001G004082P05LogY = N3.frac (188113287225) (2387136542777) := rfl
  have hInt2 : (2387136542777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387136542777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5698420873861327950871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188113287225 : Int) * (188113287225 : Int) * (5698420873861327950871729 : Int) = (35386608830595348200625 : Int) * 2387136542777 * 2387136542777 := rfl
  have hBridge6 : (q11EdgeS001G004082P05LogY * q11EdgeS001G004082P05LogY) = N3.frac (35386608830595348200625) (5698420873861327950871729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P05LogY ^ 2) = (q11EdgeS001G004082P05LogY * q11EdgeS001G004082P05LogY) := pow_two q11EdgeS001G004082P05LogY
  have hBridge8 : (q11EdgeS001G004082P05LogY ^ 2) = N3.frac (35386608830595348200625) (5698420873861327950871729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P05LogH1 = N3.frac (11642147758703504124727382149790030767445043833249038750123286920100676488596571772441707892072581291) (34796216848545433466397888856123718901394386394874914981024402962058842909440680539876234926074011873) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082P05LogH2 = N3.frac (2044502643931804402195719504318106344994549957935182251920720804327339641504) (10177151886690742343088913784323922457680547083626583916448701480666786441895) := rfl
  have hInt19 : (5698420873861327950871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10177151886690742343088913784323922457680547083626583916448701480666786441895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11598738949515144488799296285374572967131462131624971660341467654019614303146893513292078308691337291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35386608830595348200625 : Int) * (2044502643931804402195719504318106344994549957935182251920720804327339641504 : Int) * (11598738949515144488799296285374572967131462131624971660341467654019614303146893513292078308691337291 : Int) = (14469603062786545309361954805152600104527233874689029927273088693687395149892753049876527793748000 : Int) * 5698420873861327950871729 * 10177151886690742343088913784323922457680547083626583916448701480666786441895 := rfl
  have hBridge23 : ((q11EdgeS001G004082P05LogY ^ 2) * q11EdgeS001G004082P05LogH2) = N3.frac (14469603062786545309361954805152600104527233874689029927273088693687395149892753049876527793748000) (11598738949515144488799296285374572967131462131624971660341467654019614303146893513292078308691337291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11598738949515144488799296285374572967131462131624971660341467654019614303146893513292078308691337291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34796216848545433466397888856123718901394386394874914981024402962058842909440680539876234926074011873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11598738949515144488799296285374572967131462131624971660341467654019614303146893513292078308691337291 + (14469603062786545309361954805152600104527233874689029927273088693687395149892753049876527793748000 : Int) * 3) * (34796216848545433466397888856123718901394386394874914981024402962058842909440680539876234926074011873 : Int) = (11642147758703504124727382149790030767445043833249038750123286920100676488596571772441707892072581291 : Int) * 3 * 11598738949515144488799296285374572967131462131624971660341467654019614303146893513292078308691337291 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G004082P05LogY ^ 2) * q11EdgeS001G004082P05LogH2)) = N3.frac (11642147758703504124727382149790030767445043833249038750123286920100676488596571772441707892072581291) (34796216848545433466397888856123718901394386394874914981024402962058842909440680539876234926074011873) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34796216848545433466397888856123718901394386394874914981024402962058842909440680539876234926074011873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34796216848545433466397888856123718901394386394874914981024402962058842909440680539876234926074011873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11642147758703504124727382149790030767445043833249038750123286920100676488596571772441707892072581291 : Int) * 34796216848545433466397888856123718901394386394874914981024402962058842909440680539876234926074011873 = (11642147758703504124727382149790030767445043833249038750123286920100676488596571772441707892072581291 : Int) * 34796216848545433466397888856123718901394386394874914981024402962058842909440680539876234926074011873 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G004082P05LogY ^ 2) * q11EdgeS001G004082P05LogH2)) = q11EdgeS001G004082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082P05LogY ^ 2) 1 4 q11EdgeS001G004082P05LogH2 q11EdgeS001G004082P05LogH1 q11EdgeS001G004082P05LogH2_exact hBridge32
theorem q11EdgeS001G004082P05LogH0_exact : hsum (q11EdgeS001G004082P05LogY ^ 2) 0 6 = q11EdgeS001G004082P05LogH0 := by
  have hBridge1 : q11EdgeS001G004082P05LogY = N3.frac (188113287225) (2387136542777) := rfl
  have hInt2 : (2387136542777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387136542777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5698420873861327950871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188113287225 : Int) * (188113287225 : Int) * (5698420873861327950871729 : Int) = (35386608830595348200625 : Int) * 2387136542777 * 2387136542777 := rfl
  have hBridge6 : (q11EdgeS001G004082P05LogY * q11EdgeS001G004082P05LogY) = N3.frac (35386608830595348200625) (5698420873861327950871729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P05LogY ^ 2) = (q11EdgeS001G004082P05LogY * q11EdgeS001G004082P05LogY) := pow_two q11EdgeS001G004082P05LogY
  have hBridge8 : (q11EdgeS001G004082P05LogY ^ 2) = N3.frac (35386608830595348200625) (5698420873861327950871729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P05LogH0 = N3.frac (66231821516613921723377339299299042106341879981214979119355936260763315018382484277636853909834076672920588797407272845181764) (66094496140385510636666814662503014440364284413318862693722994948669030051387438485342938675337355629630841906572774215346139) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082P05LogH1 = N3.frac (11642147758703504124727382149790030767445043833249038750123286920100676488596571772441707892072581291) (34796216848545433466397888856123718901394386394874914981024402962058842909440680539876234926074011873) := rfl
  have hInt19 : (5698420873861327950871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34796216848545433466397888856123718901394386394874914981024402962058842909440680539876234926074011873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (66094496140385510636666814662503014440364284413318862693722994948669030051387438485342938675337355629630841906572774215346139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35386608830595348200625 : Int) * (11642147758703504124727382149790030767445043833249038750123286920100676488596571772441707892072581291 : Int) * (66094496140385510636666814662503014440364284413318862693722994948669030051387438485342938675337355629630841906572774215346139 : Int) = (137325376228411086710524636796027665977595567896116425632941312094284966995045792293915234496721043289746890834498629835625 : Int) * 5698420873861327950871729 * 34796216848545433466397888856123718901394386394874914981024402962058842909440680539876234926074011873 := rfl
  have hBridge23 : ((q11EdgeS001G004082P05LogY ^ 2) * q11EdgeS001G004082P05LogH1) = N3.frac (137325376228411086710524636796027665977595567896116425632941312094284966995045792293915234496721043289746890834498629835625) (66094496140385510636666814662503014440364284413318862693722994948669030051387438485342938675337355629630841906572774215346139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (66094496140385510636666814662503014440364284413318862693722994948669030051387438485342938675337355629630841906572774215346139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (66094496140385510636666814662503014440364284413318862693722994948669030051387438485342938675337355629630841906572774215346139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 66094496140385510636666814662503014440364284413318862693722994948669030051387438485342938675337355629630841906572774215346139 + (137325376228411086710524636796027665977595567896116425632941312094284966995045792293915234496721043289746890834498629835625 : Int) * 1) * (66094496140385510636666814662503014440364284413318862693722994948669030051387438485342938675337355629630841906572774215346139 : Int) = (66231821516613921723377339299299042106341879981214979119355936260763315018382484277636853909834076672920588797407272845181764 : Int) * 1 * 66094496140385510636666814662503014440364284413318862693722994948669030051387438485342938675337355629630841906572774215346139 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G004082P05LogY ^ 2) * q11EdgeS001G004082P05LogH1)) = N3.frac (66231821516613921723377339299299042106341879981214979119355936260763315018382484277636853909834076672920588797407272845181764) (66094496140385510636666814662503014440364284413318862693722994948669030051387438485342938675337355629630841906572774215346139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (66094496140385510636666814662503014440364284413318862693722994948669030051387438485342938675337355629630841906572774215346139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (66094496140385510636666814662503014440364284413318862693722994948669030051387438485342938675337355629630841906572774215346139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (66231821516613921723377339299299042106341879981214979119355936260763315018382484277636853909834076672920588797407272845181764 : Int) * 66094496140385510636666814662503014440364284413318862693722994948669030051387438485342938675337355629630841906572774215346139 = (66231821516613921723377339299299042106341879981214979119355936260763315018382484277636853909834076672920588797407272845181764 : Int) * 66094496140385510636666814662503014440364284413318862693722994948669030051387438485342938675337355629630841906572774215346139 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G004082P05LogY ^ 2) * q11EdgeS001G004082P05LogH1)) = q11EdgeS001G004082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082P05LogY ^ 2) 0 5 q11EdgeS001G004082P05LogH1 q11EdgeS001G004082P05LogH0 q11EdgeS001G004082P05LogH1_exact hBridge32
theorem q11EdgeS001G004082P05LogP0_exact : (q11EdgeS001G004082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G004082P05LogP0 := by
  have hBridge1 : q11EdgeS001G004082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G004082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G004082P05LogP1_exact : (q11EdgeS001G004082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G004082P05LogP1 := by
  have hBridge1 : q11EdgeS001G004082P05LogP1 = N3.frac (35386608830595348200625) (5698420873861327950871729) := rfl
  have hBridge2 : q11EdgeS001G004082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G004082P05LogY = N3.frac (188113287225) (2387136542777) := rfl
  have hInt4 : (2387136542777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2387136542777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5698420873861327950871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (188113287225 : Int) * (188113287225 : Int) * (5698420873861327950871729 : Int) = (35386608830595348200625 : Int) * 2387136542777 * 2387136542777 := rfl
  have hBridge8 : (q11EdgeS001G004082P05LogY * q11EdgeS001G004082P05LogY) = N3.frac (35386608830595348200625) (5698420873861327950871729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P05LogY ^ 2) = (q11EdgeS001G004082P05LogY * q11EdgeS001G004082P05LogY) := pow_two q11EdgeS001G004082P05LogY
  have hBridge10 : (q11EdgeS001G004082P05LogY ^ 2) = N3.frac (35386608830595348200625) (5698420873861327950871729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5698420873861327950871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5698420873861327950871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (35386608830595348200625 : Int) * (5698420873861327950871729 : Int) = (35386608830595348200625 : Int) * 1 * 5698420873861327950871729 := rfl
  have hBridge15 : (q11EdgeS001G004082P05LogP0 * (q11EdgeS001G004082P05LogY ^ 2)) = N3.frac (35386608830595348200625) (5698420873861327950871729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5698420873861327950871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5698420873861327950871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35386608830595348200625 : Int) * 5698420873861327950871729 = (35386608830595348200625 : Int) * 5698420873861327950871729 := rfl
  have hBridge19 : (q11EdgeS001G004082P05LogP0 * (q11EdgeS001G004082P05LogY ^ 2)) = q11EdgeS001G004082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P05LogY ^ 2) 0 q11EdgeS001G004082P05LogP0 q11EdgeS001G004082P05LogP1 q11EdgeS001G004082P05LogP0_exact hBridge19
theorem q11EdgeS001G004082P05LogP2_exact : (q11EdgeS001G004082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G004082P05LogP2 := by
  have hBridge1 : q11EdgeS001G004082P05LogP2 = N3.frac (1252212084529568676686676912517487425250390625) (32472000455658500477233443997351725605811011449441) := rfl
  have hBridge2 : q11EdgeS001G004082P05LogP1 = N3.frac (35386608830595348200625) (5698420873861327950871729) := rfl
  have hBridge3 : q11EdgeS001G004082P05LogY = N3.frac (188113287225) (2387136542777) := rfl
  have hInt4 : (2387136542777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2387136542777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5698420873861327950871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (188113287225 : Int) * (188113287225 : Int) * (5698420873861327950871729 : Int) = (35386608830595348200625 : Int) * 2387136542777 * 2387136542777 := rfl
  have hBridge8 : (q11EdgeS001G004082P05LogY * q11EdgeS001G004082P05LogY) = N3.frac (35386608830595348200625) (5698420873861327950871729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P05LogY ^ 2) = (q11EdgeS001G004082P05LogY * q11EdgeS001G004082P05LogY) := pow_two q11EdgeS001G004082P05LogY
  have hBridge10 : (q11EdgeS001G004082P05LogY ^ 2) = N3.frac (35386608830595348200625) (5698420873861327950871729) := hBridge9.trans hBridge8
  have hInt11 : (5698420873861327950871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5698420873861327950871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32472000455658500477233443997351725605811011449441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35386608830595348200625 : Int) * (35386608830595348200625 : Int) * (32472000455658500477233443997351725605811011449441 : Int) = (1252212084529568676686676912517487425250390625 : Int) * 5698420873861327950871729 * 5698420873861327950871729 := rfl
  have hBridge15 : (q11EdgeS001G004082P05LogP1 * (q11EdgeS001G004082P05LogY ^ 2)) = N3.frac (1252212084529568676686676912517487425250390625) (32472000455658500477233443997351725605811011449441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32472000455658500477233443997351725605811011449441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32472000455658500477233443997351725605811011449441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1252212084529568676686676912517487425250390625 : Int) * 32472000455658500477233443997351725605811011449441 = (1252212084529568676686676912517487425250390625 : Int) * 32472000455658500477233443997351725605811011449441 := rfl
  have hBridge19 : (q11EdgeS001G004082P05LogP1 * (q11EdgeS001G004082P05LogY ^ 2)) = q11EdgeS001G004082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P05LogY ^ 2) 1 q11EdgeS001G004082P05LogP1 q11EdgeS001G004082P05LogP2 q11EdgeS001G004082P05LogP1_exact hBridge19
theorem q11EdgeS001G004082P05LogP3_exact : (q11EdgeS001G004082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G004082P05LogP3 := by
  have hBridge1 : q11EdgeS001G004082P05LogP3 = N3.frac (44311539208192243541857735487121233538557454529043102998672119140625) (185039125212558951692525705169525862866919037884119707571794572375759753489) := rfl
  have hBridge2 : q11EdgeS001G004082P05LogP2 = N3.frac (1252212084529568676686676912517487425250390625) (32472000455658500477233443997351725605811011449441) := rfl
  have hBridge3 : q11EdgeS001G004082P05LogY = N3.frac (188113287225) (2387136542777) := rfl
  have hInt4 : (2387136542777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2387136542777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5698420873861327950871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (188113287225 : Int) * (188113287225 : Int) * (5698420873861327950871729 : Int) = (35386608830595348200625 : Int) * 2387136542777 * 2387136542777 := rfl
  have hBridge8 : (q11EdgeS001G004082P05LogY * q11EdgeS001G004082P05LogY) = N3.frac (35386608830595348200625) (5698420873861327950871729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P05LogY ^ 2) = (q11EdgeS001G004082P05LogY * q11EdgeS001G004082P05LogY) := pow_two q11EdgeS001G004082P05LogY
  have hBridge10 : (q11EdgeS001G004082P05LogY ^ 2) = N3.frac (35386608830595348200625) (5698420873861327950871729) := hBridge9.trans hBridge8
  have hInt11 : (32472000455658500477233443997351725605811011449441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5698420873861327950871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (185039125212558951692525705169525862866919037884119707571794572375759753489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1252212084529568676686676912517487425250390625 : Int) * (35386608830595348200625 : Int) * (185039125212558951692525705169525862866919037884119707571794572375759753489 : Int) = (44311539208192243541857735487121233538557454529043102998672119140625 : Int) * 32472000455658500477233443997351725605811011449441 * 5698420873861327950871729 := rfl
  have hBridge15 : (q11EdgeS001G004082P05LogP2 * (q11EdgeS001G004082P05LogY ^ 2)) = N3.frac (44311539208192243541857735487121233538557454529043102998672119140625) (185039125212558951692525705169525862866919037884119707571794572375759753489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (185039125212558951692525705169525862866919037884119707571794572375759753489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (185039125212558951692525705169525862866919037884119707571794572375759753489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44311539208192243541857735487121233538557454529043102998672119140625 : Int) * 185039125212558951692525705169525862866919037884119707571794572375759753489 = (44311539208192243541857735487121233538557454529043102998672119140625 : Int) * 185039125212558951692525705169525862866919037884119707571794572375759753489 := rfl
  have hBridge19 : (q11EdgeS001G004082P05LogP2 * (q11EdgeS001G004082P05LogY ^ 2)) = q11EdgeS001G004082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P05LogY ^ 2) 2 q11EdgeS001G004082P05LogP2 q11EdgeS001G004082P05LogP3 q11EdgeS001G004082P05LogP2_exact hBridge19
theorem q11EdgeS001G004082P05LogP4_exact : (q11EdgeS001G004082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G004082P05LogP4 := by
  have hBridge1 : q11EdgeS001G004082P05LogP4 = N3.frac (1568035104641887648790334806644095373708004200148170742135456357629778624613476715087890625) (1054430813592285862618117844124961178830132921056815605485587968547237663922444864844734391699212481) := rfl
  have hBridge2 : q11EdgeS001G004082P05LogP3 = N3.frac (44311539208192243541857735487121233538557454529043102998672119140625) (185039125212558951692525705169525862866919037884119707571794572375759753489) := rfl
  have hBridge3 : q11EdgeS001G004082P05LogY = N3.frac (188113287225) (2387136542777) := rfl
  have hInt4 : (2387136542777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2387136542777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5698420873861327950871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (188113287225 : Int) * (188113287225 : Int) * (5698420873861327950871729 : Int) = (35386608830595348200625 : Int) * 2387136542777 * 2387136542777 := rfl
  have hBridge8 : (q11EdgeS001G004082P05LogY * q11EdgeS001G004082P05LogY) = N3.frac (35386608830595348200625) (5698420873861327950871729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P05LogY ^ 2) = (q11EdgeS001G004082P05LogY * q11EdgeS001G004082P05LogY) := pow_two q11EdgeS001G004082P05LogY
  have hBridge10 : (q11EdgeS001G004082P05LogY ^ 2) = N3.frac (35386608830595348200625) (5698420873861327950871729) := hBridge9.trans hBridge8
  have hInt11 : (185039125212558951692525705169525862866919037884119707571794572375759753489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5698420873861327950871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1054430813592285862618117844124961178830132921056815605485587968547237663922444864844734391699212481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44311539208192243541857735487121233538557454529043102998672119140625 : Int) * (35386608830595348200625 : Int) * (1054430813592285862618117844124961178830132921056815605485587968547237663922444864844734391699212481 : Int) = (1568035104641887648790334806644095373708004200148170742135456357629778624613476715087890625 : Int) * 185039125212558951692525705169525862866919037884119707571794572375759753489 * 5698420873861327950871729 := rfl
  have hBridge15 : (q11EdgeS001G004082P05LogP3 * (q11EdgeS001G004082P05LogY ^ 2)) = N3.frac (1568035104641887648790334806644095373708004200148170742135456357629778624613476715087890625) (1054430813592285862618117844124961178830132921056815605485587968547237663922444864844734391699212481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1054430813592285862618117844124961178830132921056815605485587968547237663922444864844734391699212481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1054430813592285862618117844124961178830132921056815605485587968547237663922444864844734391699212481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1568035104641887648790334806644095373708004200148170742135456357629778624613476715087890625 : Int) * 1054430813592285862618117844124961178830132921056815605485587968547237663922444864844734391699212481 = (1568035104641887648790334806644095373708004200148170742135456357629778624613476715087890625 : Int) * 1054430813592285862618117844124961178830132921056815605485587968547237663922444864844734391699212481 := rfl
  have hBridge19 : (q11EdgeS001G004082P05LogP3 * (q11EdgeS001G004082P05LogY ^ 2)) = q11EdgeS001G004082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P05LogY ^ 2) 3 q11EdgeS001G004082P05LogP3 q11EdgeS001G004082P05LogP4 q11EdgeS001G004082P05LogP3_exact hBridge19
theorem q11EdgeS001G004082P05LogP5_exact : (q11EdgeS001G004082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G004082P05LogP5 := by
  have hBridge1 : q11EdgeS001G004082P05LogP5 = N3.frac (55487444880604122338617381884159025803644680746158293326716348810697176961220615657209265315152130222320556640625) (6008590558216864603333346787500274040033116764847169335792999540788093641035221680485721697757941420875531082415706746849649) := rfl
  have hBridge2 : q11EdgeS001G004082P05LogP4 = N3.frac (1568035104641887648790334806644095373708004200148170742135456357629778624613476715087890625) (1054430813592285862618117844124961178830132921056815605485587968547237663922444864844734391699212481) := rfl
  have hBridge3 : q11EdgeS001G004082P05LogY = N3.frac (188113287225) (2387136542777) := rfl
  have hInt4 : (2387136542777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2387136542777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5698420873861327950871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (188113287225 : Int) * (188113287225 : Int) * (5698420873861327950871729 : Int) = (35386608830595348200625 : Int) * 2387136542777 * 2387136542777 := rfl
  have hBridge8 : (q11EdgeS001G004082P05LogY * q11EdgeS001G004082P05LogY) = N3.frac (35386608830595348200625) (5698420873861327950871729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P05LogY ^ 2) = (q11EdgeS001G004082P05LogY * q11EdgeS001G004082P05LogY) := pow_two q11EdgeS001G004082P05LogY
  have hBridge10 : (q11EdgeS001G004082P05LogY ^ 2) = N3.frac (35386608830595348200625) (5698420873861327950871729) := hBridge9.trans hBridge8
  have hInt11 : (1054430813592285862618117844124961178830132921056815605485587968547237663922444864844734391699212481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5698420873861327950871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6008590558216864603333346787500274040033116764847169335792999540788093641035221680485721697757941420875531082415706746849649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1568035104641887648790334806644095373708004200148170742135456357629778624613476715087890625 : Int) * (35386608830595348200625 : Int) * (6008590558216864603333346787500274040033116764847169335792999540788093641035221680485721697757941420875531082415706746849649 : Int) = (55487444880604122338617381884159025803644680746158293326716348810697176961220615657209265315152130222320556640625 : Int) * 1054430813592285862618117844124961178830132921056815605485587968547237663922444864844734391699212481 * 5698420873861327950871729 := rfl
  have hBridge15 : (q11EdgeS001G004082P05LogP4 * (q11EdgeS001G004082P05LogY ^ 2)) = N3.frac (55487444880604122338617381884159025803644680746158293326716348810697176961220615657209265315152130222320556640625) (6008590558216864603333346787500274040033116764847169335792999540788093641035221680485721697757941420875531082415706746849649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6008590558216864603333346787500274040033116764847169335792999540788093641035221680485721697757941420875531082415706746849649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6008590558216864603333346787500274040033116764847169335792999540788093641035221680485721697757941420875531082415706746849649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (55487444880604122338617381884159025803644680746158293326716348810697176961220615657209265315152130222320556640625 : Int) * 6008590558216864603333346787500274040033116764847169335792999540788093641035221680485721697757941420875531082415706746849649 = (55487444880604122338617381884159025803644680746158293326716348810697176961220615657209265315152130222320556640625 : Int) * 6008590558216864603333346787500274040033116764847169335792999540788093641035221680485721697757941420875531082415706746849649 := rfl
  have hBridge19 : (q11EdgeS001G004082P05LogP4 * (q11EdgeS001G004082P05LogY ^ 2)) = q11EdgeS001G004082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P05LogY ^ 2) 4 q11EdgeS001G004082P05LogP4 q11EdgeS001G004082P05LogP5 q11EdgeS001G004082P05LogP4_exact hBridge19
theorem q11EdgeS001G004082P05LogP6_exact : (q11EdgeS001G004082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G004082P05LogP6 := by
  have hBridge1 : q11EdgeS001G004082P05LogP6 = N3.frac (1963512506999158481749064627970717044882533254078088856461988746043458244216220428649067540094149342032932516985649986326694488525390625) (34239477859429069909385758993779561001860621909112111181868847862111191670693122329194540750427165128736909225125587498551774429331915758114047673121) := rfl
  have hBridge2 : q11EdgeS001G004082P05LogP5 = N3.frac (55487444880604122338617381884159025803644680746158293326716348810697176961220615657209265315152130222320556640625) (6008590558216864603333346787500274040033116764847169335792999540788093641035221680485721697757941420875531082415706746849649) := rfl
  have hBridge3 : q11EdgeS001G004082P05LogY = N3.frac (188113287225) (2387136542777) := rfl
  have hInt4 : (2387136542777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2387136542777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5698420873861327950871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (188113287225 : Int) * (188113287225 : Int) * (5698420873861327950871729 : Int) = (35386608830595348200625 : Int) * 2387136542777 * 2387136542777 := rfl
  have hBridge8 : (q11EdgeS001G004082P05LogY * q11EdgeS001G004082P05LogY) = N3.frac (35386608830595348200625) (5698420873861327950871729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P05LogY ^ 2) = (q11EdgeS001G004082P05LogY * q11EdgeS001G004082P05LogY) := pow_two q11EdgeS001G004082P05LogY
  have hBridge10 : (q11EdgeS001G004082P05LogY ^ 2) = N3.frac (35386608830595348200625) (5698420873861327950871729) := hBridge9.trans hBridge8
  have hInt11 : (6008590558216864603333346787500274040033116764847169335792999540788093641035221680485721697757941420875531082415706746849649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5698420873861327950871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (34239477859429069909385758993779561001860621909112111181868847862111191670693122329194540750427165128736909225125587498551774429331915758114047673121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55487444880604122338617381884159025803644680746158293326716348810697176961220615657209265315152130222320556640625 : Int) * (35386608830595348200625 : Int) * (34239477859429069909385758993779561001860621909112111181868847862111191670693122329194540750427165128736909225125587498551774429331915758114047673121 : Int) = (1963512506999158481749064627970717044882533254078088856461988746043458244216220428649067540094149342032932516985649986326694488525390625 : Int) * 6008590558216864603333346787500274040033116764847169335792999540788093641035221680485721697757941420875531082415706746849649 * 5698420873861327950871729 := rfl
  have hBridge15 : (q11EdgeS001G004082P05LogP5 * (q11EdgeS001G004082P05LogY ^ 2)) = N3.frac (1963512506999158481749064627970717044882533254078088856461988746043458244216220428649067540094149342032932516985649986326694488525390625) (34239477859429069909385758993779561001860621909112111181868847862111191670693122329194540750427165128736909225125587498551774429331915758114047673121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34239477859429069909385758993779561001860621909112111181868847862111191670693122329194540750427165128736909225125587498551774429331915758114047673121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (34239477859429069909385758993779561001860621909112111181868847862111191670693122329194540750427165128736909225125587498551774429331915758114047673121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1963512506999158481749064627970717044882533254078088856461988746043458244216220428649067540094149342032932516985649986326694488525390625 : Int) * 34239477859429069909385758993779561001860621909112111181868847862111191670693122329194540750427165128736909225125587498551774429331915758114047673121 = (1963512506999158481749064627970717044882533254078088856461988746043458244216220428649067540094149342032932516985649986326694488525390625 : Int) * 34239477859429069909385758993779561001860621909112111181868847862111191670693122329194540750427165128736909225125587498551774429331915758114047673121 := rfl
  have hBridge19 : (q11EdgeS001G004082P05LogP5 * (q11EdgeS001G004082P05LogY ^ 2)) = q11EdgeS001G004082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P05LogY ^ 2) 5 q11EdgeS001G004082P05LogP5 q11EdgeS001G004082P05LogP6 q11EdgeS001G004082P05LogP5_exact hBridge19
def q11EdgeS001G004082P05LogPositive : QI := ⟨((116971605585 : Rat) / 137438953472), ((467886422341 : Rat) / 549755813888)⟩
theorem q11EdgeS001G004082P05LogPositive_exact : logPos q11EdgeS001G004082P05LogArgument q11EdgeS001G004082P05LogK = q11EdgeS001G004082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G004082P05LogArgument q11EdgeS001G004082P05LogK q11EdgeS001G004082P05LogDown q11EdgeS001G004082P05LogUp q11EdgeS001G004082P05LogY q11EdgeS001G004082P05LogH0 q11EdgeS001G004082P05LogP6 q11EdgeS001G004082P05LogPositive
    q11EdgeS001G004082P05LogDown_exact q11EdgeS001G004082P05LogUp_exact q11EdgeS001G004082P05LogY_exact q11EdgeS001G004082P05LogH0_exact q11EdgeS001G004082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P05LogDown = N3.frac (1287624915001) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G004082P05LogUp = N3.frac (643812457501) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G004082P05LogY = N3.frac (188113287225) (2387136542777) := rfl
  have hBridge7 : q11EdgeS001G004082P05LogH0 = N3.frac (66231821516613921723377339299299042106341879981214979119355936260763315018382484277636853909834076672920588797407272845181764) (66094496140385510636666814662503014440364284413318862693722994948669030051387438485342938675337355629630841906572774215346139) := rfl
  have hBridge8 : q11EdgeS001G004082P05LogP6 = N3.frac (1963512506999158481749064627970717044882533254078088856461988746043458244216220428649067540094149342032932516985649986326694488525390625) (34239477859429069909385758993779561001860621909112111181868847862111191670693122329194540750427165128736909225125587498551774429331915758114047673121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1287624915001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287624915000 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G004082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2387136542777 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2387136542776 rfl
  have hInt15 : (0 : Int) * 2387136542777 ≤ (188113287225 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 188113287225 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G004082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2387136542777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (66094496140385510636666814662503014440364284413318862693722994948669030051387438485342938675337355629630841906572774215346139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (157776587013147637909196580124292457948512105334877537623215471580672022974478928558067300016674339151878326009627983473175191150835288003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (188113287225 : Int) * (66231821516613921723377339299299042106341879981214979119355936260763315018382484277636853909834076672920588797407272845181764 : Int) * (157776587013147637909196580124292457948512105334877537623215471580672022974478928558067300016674339151878326009627983473175191150835288003 : Int) = (12459085664389729766583348424665320948917659062952770971551780794829761975796140419828148143785981917265783100062791652029620128664164900 : Int) * 2387136542777 * 66094496140385510636666814662503014440364284413318862693722994948669030051387438485342938675337355629630841906572774215346139 := rfl
  have hBridge21 : (q11EdgeS001G004082P05LogY * q11EdgeS001G004082P05LogH0) = N3.frac (12459085664389729766583348424665320948917659062952770971551780794829761975796140419828148143785981917265783100062791652029620128664164900) (157776587013147637909196580124292457948512105334877537623215471580672022974478928558067300016674339151878326009627983473175191150835288003) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (157776587013147637909196580124292457948512105334877537623215471580672022974478928558067300016674339151878326009627983473175191150835288003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (157776587013147637909196580124292457948512105334877537623215471580672022974478928558067300016674339151878326009627983473175191150835288003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (12459085664389729766583348424665320948917659062952770971551780794829761975796140419828148143785981917265783100062791652029620128664164900 : Int) * (157776587013147637909196580124292457948512105334877537623215471580672022974478928558067300016674339151878326009627983473175191150835288003 : Int) = (24918171328779459533166696849330641897835318125905541943103561589659523951592280839656296287571963834531566200125583304059240257328329800 : Int) * 1 * 157776587013147637909196580124292457948512105334877537623215471580672022974478928558067300016674339151878326009627983473175191150835288003 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G004082P05LogY * q11EdgeS001G004082P05LogH0)) = N3.frac (24918171328779459533166696849330641897835318125905541943103561589659523951592280839656296287571963834531566200125583304059240257328329800) (157776587013147637909196580124292457948512105334877537623215471580672022974478928558067300016674339151878326009627983473175191150835288003) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2387136542777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34239477859429069909385758993779561001860621909112111181868847862111191670693122329194540750427165128736909225125587498551774429331915758114047673121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (81734308803847146334543761388049075498426339448533026600386044971396297693137978708224997702036946151357917620462772924933894305574141484650574748091825329597017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (188113287225 : Int) * (1963512506999158481749064627970717044882533254078088856461988746043458244216220428649067540094149342032932516985649986326694488525390625 : Int) * (81734308803847146334543761388049075498426339448533026600386044971396297693137978708224997702036946151357917620462772924933894305574141484650574748091825329597017 : Int) = (369362792199012522310556714736543264353191194410005431634705886279190643026540068498374660898154918719885799976763767081190803004801273345947265625 : Int) * 2387136542777 * 34239477859429069909385758993779561001860621909112111181868847862111191670693122329194540750427165128736909225125587498551774429331915758114047673121 := rfl
  have hBridge31 : (q11EdgeS001G004082P05LogY * q11EdgeS001G004082P05LogP6) = N3.frac (369362792199012522310556714736543264353191194410005431634705886279190643026540068498374660898154918719885799976763767081190803004801273345947265625) (81734308803847146334543761388049075498426339448533026600386044971396297693137978708224997702036946151357917620462772924933894305574141484650574748091825329597017) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2387136542777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2387136542777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5698420873861327950871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (188113287225 : Int) * (188113287225 : Int) * (5698420873861327950871729 : Int) = (35386608830595348200625 : Int) * 2387136542777 * 2387136542777 := rfl
  have hBridge36 : (q11EdgeS001G004082P05LogY * q11EdgeS001G004082P05LogY) = N3.frac (35386608830595348200625) (5698420873861327950871729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G004082P05LogY ^ 2) = (q11EdgeS001G004082P05LogY * q11EdgeS001G004082P05LogY) := pow_two q11EdgeS001G004082P05LogY
  have hBridge38 : (q11EdgeS001G004082P05LogY ^ 2) = N3.frac (35386608830595348200625) (5698420873861327950871729) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5698420873861327950871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5698420873861327950871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5698420873861327950871729 - (35386608830595348200625 : Int) * 1) * (5698420873861327950871729 : Int) = (5663034265030732602671104 : Int) * 1 * 5698420873861327950871729 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G004082P05LogY ^ 2)) = N3.frac (5663034265030732602671104) (5698420873861327950871729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (81734308803847146334543761388049075498426339448533026600386044971396297693137978708224997702036946151357917620462772924933894305574141484650574748091825329597017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5698420873861327950871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (81226747134096178558461011421696457388330010057106119987601182823695576353523899359918817867771643368634385676592900014482464810692188034438793559167430811451392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5663034265030732602671104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (369362792199012522310556714736543264353191194410005431634705886279190643026540068498374660898154918719885799976763767081190803004801273345947265625 : Int) * 5698420873861327950871729 * (81226747134096178558461011421696457388330010057106119987601182823695576353523899359918817867771643368634385676592900014482464810692188034438793559167430811451392 : Int) = (369362792199012522310556714736543264353191194410005431634705886279190643026540068498374660898154918719885799976763767081190803004801273345947265625 : Int) * 81734308803847146334543761388049075498426339448533026600386044971396297693137978708224997702036946151357917620462772924933894305574141484650574748091825329597017 * (5663034265030732602671104 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G004082P05LogY * q11EdgeS001G004082P05LogP6) / ((1 : Rat) - (q11EdgeS001G004082P05LogY ^ 2))) = N3.frac (369362792199012522310556714736543264353191194410005431634705886279190643026540068498374660898154918719885799976763767081190803004801273345947265625) (81226747134096178558461011421696457388330010057106119987601182823695576353523899359918817867771643368634385676592900014482464810692188034438793559167430811451392) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (81226747134096178558461011421696457388330010057106119987601182823695576353523899359918817867771643368634385676592900014482464810692188034438793559167430811451392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (40613373567048089279230505710848228694165005028553059993800591411847788176761949679959408933885821684317192838296450007241232405346094017219396779583715405725696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (369362792199012522310556714736543264353191194410005431634705886279190643026540068498374660898154918719885799976763767081190803004801273345947265625 : Int) * (40613373567048089279230505710848228694165005028553059993800591411847788176761949679959408933885821684317192838296450007241232405346094017219396779583715405725696 : Int) = (369362792199012522310556714736543264353191194410005431634705886279190643026540068498374660898154918719885799976763767081190803004801273345947265625 : Int) * 1 * 81226747134096178558461011421696457388330010057106119987601182823695576353523899359918817867771643368634385676592900014482464810692188034438793559167430811451392 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G004082P05LogY * q11EdgeS001G004082P05LogP6) / ((1 : Rat) - (q11EdgeS001G004082P05LogY ^ 2)))) = N3.frac (369362792199012522310556714736543264353191194410005431634705886279190643026540068498374660898154918719885799976763767081190803004801273345947265625) (40613373567048089279230505710848228694165005028553059993800591411847788176761949679959408933885821684317192838296450007241232405346094017219396779583715405725696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS001G004082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G004082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS001G004082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G004082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((643812457501 : Int) * 1099511627776 - (1287624915001 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G004082P05LogUp - q11EdgeS001G004082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1287624915001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1287624915001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1287624915001 : Int) = (1 : Int) * 1099511627776 * (1287624915001 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G004082P05LogUp - q11EdgeS001G004082P05LogDown) / q11EdgeS001G004082P05LogDown) = N3.frac (1) (1287624915001) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (157776587013147637909196580124292457948512105334877537623215471580672022974478928558067300016674339151878326009627983473175191150835288003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (40613373567048089279230505710848228694165005028553059993800591411847788176761949679959408933885821684317192838296450007241232405346094017219396779583715405725696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (446747109237528982071535562819330515635815055314083659931806505530325669944381446479553498272744038527489121221260950079653556458807034189413364575420869462982656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((24918171328779459533166696849330641897835318125905541943103561589659523951592280839656296287571963834531566200125583304059240257328329800 : Int) * 40613373567048089279230505710848228694165005028553059993800591411847788176761949679959408933885821684317192838296450007241232405346094017219396779583715405725696 - (369362792199012522310556714736543264353191194410005431634705886279190643026540068498374660898154918719885799976763767081190803004801273345947265625 : Int) * 157776587013147637909196580124292457948512105334877537623215471580672022974478928558067300016674339151878326009627983473175191150835288003) * (446747109237528982071535562819330515635815055314083659931806505530325669944381446479553498272744038527489121221260950079653556458807034189413364575420869462982656 : Int) = (70556229028388167120906702333086631719316633714293393282312421925991605757629605786255305406666064708485007990937467882037243234556269943946356444354300101127725 : Int) * 157776587013147637909196580124292457948512105334877537623215471580672022974478928558067300016674339151878326009627983473175191150835288003 * 40613373567048089279230505710848228694165005028553059993800591411847788176761949679959408933885821684317192838296450007241232405346094017219396779583715405725696 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G004082P05LogY * q11EdgeS001G004082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G004082P05LogY * q11EdgeS001G004082P05LogP6) / ((1 : Rat) - (q11EdgeS001G004082P05LogY ^ 2))))) = N3.frac (70556229028388167120906702333086631719316633714293393282312421925991605757629605786255305406666064708485007990937467882037243234556269943946356444354300101127725) (446747109237528982071535562819330515635815055314083659931806505530325669944381446479553498272744038527489121221260950079653556458807034189413364575420869462982656) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G004082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (446747109237528982071535562819330515635815055314083659931806505530325669944381446479553498272744038527489121221260950079653556458807034189413364575420869462982656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (213025622004284373317497044953980691736133124978105382886794331326639971706572268714691876541492480529541550264959788360430505971339718908983881271086153728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((70556229028388167120906702333086631719316633714293393282312421925991605757629605786255305406666064708485007990937467882037243234556269943946356444354300101127725 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 446747109237528982071535562819330515635815055314083659931806505530325669944381446479553498272744038527489121221260950079653556458807034189413364575420869462982656) * (213025622004284373317497044953980691736133124978105382886794331326639971706572268714691876541492480529541550264959788360430505971339718908983881271086153728000000000000000000000 : Int) = (181301941022723808062181759255203940616329676033630902329900092419781898126668973537284482299433267035466137197995050676446087304210735952373981250765961311073938836936507197201 : Int) * 446747109237528982071535562819330515635815055314083659931806505530325669944381446479553498272744038527489121221260950079653556458807034189413364575420869462982656 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G004082P05LogY * q11EdgeS001G004082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G004082P05LogY * q11EdgeS001G004082P05LogP6) / ((1 : Rat) - (q11EdgeS001G004082P05LogY ^ 2))))) + ((q11EdgeS001G004082P05LogK : Rat) * L2.lo)) = N3.frac (181301941022723808062181759255203940616329676033630902329900092419781898126668973537284482299433267035466137197995050676446087304210735952373981250765961311073938836936507197201) (213025622004284373317497044953980691736133124978105382886794331326639971706572268714691876541492480529541550264959788360430505971339718908983881271086153728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (157776587013147637909196580124292457948512105334877537623215471580672022974478928558067300016674339151878326009627983473175191150835288003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (40613373567048089279230505710848228694165005028553059993800591411847788176761949679959408933885821684317192838296450007241232405346094017219396779583715405725696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (446747109237528982071535562819330515635815055314083659931806505530325669944381446479553498272744038527489121221260950079653556458807034189413364575420869462982656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((24918171328779459533166696849330641897835318125905541943103561589659523951592280839656296287571963834531566200125583304059240257328329800 : Int) * 40613373567048089279230505710848228694165005028553059993800591411847788176761949679959408933885821684317192838296450007241232405346094017219396779583715405725696 + (369362792199012522310556714736543264353191194410005431634705886279190643026540068498374660898154918719885799976763767081190803004801273345947265625 : Int) * 157776587013147637909196580124292457948512105334877537623215471580672022974478928558067300016674339151878326009627983473175191150835288003) * (446747109237528982071535562819330515635815055314083659931806505530325669944381446479553498272744038527489121221260950079653556458807034189413364575420869462982656 : Int) = (70556229028396293102335080608577463967040837666109163488589442045487569287127747980401889288173028951024767399149305369636732037432056141612462072367910940971475 : Int) * 157776587013147637909196580124292457948512105334877537623215471580672022974478928558067300016674339151878326009627983473175191150835288003 * 40613373567048089279230505710848228694165005028553059993800591411847788176761949679959408933885821684317192838296450007241232405346094017219396779583715405725696 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G004082P05LogY * q11EdgeS001G004082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G004082P05LogY * q11EdgeS001G004082P05LogP6) / ((1 : Rat) - (q11EdgeS001G004082P05LogY ^ 2))))) = N3.frac (70556229028396293102335080608577463967040837666109163488589442045487569287127747980401889288173028951024767399149305369636732037432056141612462072367910940971475) (446747109237528982071535562819330515635815055314083659931806505530325669944381446479553498272744038527489121221260950079653556458807034189413364575420869462982656) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (446747109237528982071535562819330515635815055314083659931806505530325669944381446479553498272744038527489121221260950079653556458807034189413364575420869462982656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1287624915001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (446747109237528982071535562819330515635815055314083659931806505530325669944381446479553498272744038527489121221260950079653556458807034189413364575420869462982656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((70556229028396293102335080608577463967040837666109163488589442045487569287127747980401889288173028951024767399149305369636732037432056141612462072367910940971475 : Int) * 1287624915001 + (1 : Int) * 446747109237528982071535562819330515635815055314083659931806505530325669944381446479553498272744038527489121221260950079653556458807034189413364575420869462982656) * (446747109237528982071535562819330515635815055314083659931806505530325669944381446479553498272744038527489121221260950079653556458807034189413364575420869462982656 : Int) = (70556229028743247486358615931119364321226504083787660637657425995443009937777452307763193680261614930180549308315247020674212162945638702519411788876391529714131 : Int) * 446747109237528982071535562819330515635815055314083659931806505530325669944381446479553498272744038527489121221260950079653556458807034189413364575420869462982656 * 1287624915001 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G004082P05LogY * q11EdgeS001G004082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G004082P05LogY * q11EdgeS001G004082P05LogP6) / ((1 : Rat) - (q11EdgeS001G004082P05LogY ^ 2))))) + ((q11EdgeS001G004082P05LogUp - q11EdgeS001G004082P05LogDown) / q11EdgeS001G004082P05LogDown)) = N3.frac (70556229028743247486358615931119364321226504083787660637657425995443009937777452307763193680261614930180549308315247020674212162945638702519411788876391529714131) (446747109237528982071535562819330515635815055314083659931806505530325669944381446479553498272744038527489121221260950079653556458807034189413364575420869462982656) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G004082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (446747109237528982071535562819330515635815055314083659931806505530325669944381446479553498272744038527489121221260950079653556458807034189413364575420869462982656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (213025622004284373317497044953980691736133124978105382886794331326639971706572268714691876541492480529541550264959788360430505971339718908983881271086153728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((70556229028743247486358615931119364321226504083787660637657425995443009937777452307763193680261614930180549308315247020674212162945638702519411788876391529714131 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 446747109237528982071535562819330515635815055314083659931806505530325669944381446479553498272744038527489121221260950079653556458807034189413364575420869462982656) * (213025622004284373317497044953980691736133124978105382886794331326639971706572268714691876541492480529541550264959788360430505971339718908983881271086153728000000000000000000000 : Int) = (181301941022893123574790602442188127544116219847485881783454636451290099649534103497839660914783957718914497076368446203887330499558822170565466131681077841862274334113355069679 : Int) * 446747109237528982071535562819330515635815055314083659931806505530325669944381446479553498272744038527489121221260950079653556458807034189413364575420869462982656 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G004082P05LogY * q11EdgeS001G004082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G004082P05LogY * q11EdgeS001G004082P05LogP6) / ((1 : Rat) - (q11EdgeS001G004082P05LogY ^ 2))))) + ((q11EdgeS001G004082P05LogUp - q11EdgeS001G004082P05LogDown) / q11EdgeS001G004082P05LogDown)) + ((q11EdgeS001G004082P05LogK : Rat) * L2.hi)) = N3.frac (181301941022893123574790602442188127544116219847485881783454636451290099649534103497839660914783957718914497076368446203887330499558822170565466131681077841862274334113355069679) (213025622004284373317497044953980691736133124978105382886794331326639971706572268714691876541492480529541550264959788360430505971339718908983881271086153728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (213025622004284373317497044953980691736133124978105382886794331326639971706572268714691876541492480529541550264959788360430505971339718908983881271086153728000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (935772844680 : Int) * 213025622004284373317497044953980691736133124978105382886794331326639971706572268714691876541492480529541550264959788360430505971339718908983881271086153728000000000000000000000 ≤ (181301941022723808062181759255203940616329676033630902329900092419781898126668973537284482299433267035466137197995050676446087304210735952373981250765961311073938836936507197201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 167813240733559770584286550194820478452611879527999740298908922098961983546145138915552322492445165795852893000039632306658671798209151227722260541998618251923261554410941054976 rfl
  have hInt114 : (181301941022723808062181759255203940616329676033630902329900092419781898126668973537284482299433267035466137197995050676446087304210735952373981250765961311073938836936507197201 : Int) * 1099511627776 < ((935772844680 : Int)+1) * 213025622004284373317497044953980691736133124978105382886794331326639971706572268714691876541492480529541550264959788360430505971339718908983881271086153728000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45212381270724602733210494759160213283521245450105642587885409227677988160427129799139554049047314733688657264920156053771834173130567681261620729087535476076738445589058945023 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G004082P05LogY * q11EdgeS001G004082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G004082P05LogY * q11EdgeS001G004082P05LogP6) / ((1 : Rat) - (q11EdgeS001G004082P05LogY ^ 2))))) + ((q11EdgeS001G004082P05LogK : Rat) * L2.lo))) = N3.frac (935772844680) 1099511627776 := root129_rdn_cert (935772844680 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (213025622004284373317497044953980691736133124978105382886794331326639971706572268714691876541492480529541550264959788360430505971339718908983881271086153728000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((935772844682 : Int)-1) * 213025622004284373317497044953980691736133124978105382886794331326639971706572268714691876541492480529541550264959788360430505971339718908983881271086153728000000000000000000000 < (181301941022893123574790602442188127544116219847485881783454636451290099649534103497839660914783957718914497076368446203887330499558822170565466131681077841862274334113355069679 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140951993605552422160100410583283140157310355130686054697162679472003138079383982231524140395136795974092838244279225860485994516980876596211672522721247538441518363419191803903 rfl
  have hInt118 : (181301941022893123574790602442188127544116219847485881783454636451290099649534103497839660914783957718914497076368446203887330499558822170565466131681077841862274334113355069679 : Int) * 1099511627776 ≤ (935772844682 : Int) * 213025622004284373317497044953980691736133124978105382886794331326639971706572268714691876541492480529541550264959788360430505971339718908983881271086153728000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72073628398731951157396634370697551578822769847419328189631651854636833627188286483167736146355684555448712020680562499944511454358842312772208748364906189558481636580808196096 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G004082P05LogY * q11EdgeS001G004082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G004082P05LogY * q11EdgeS001G004082P05LogP6) / ((1 : Rat) - (q11EdgeS001G004082P05LogY ^ 2))))) + ((q11EdgeS001G004082P05LogUp - q11EdgeS001G004082P05LogDown) / q11EdgeS001G004082P05LogDown)) + ((q11EdgeS001G004082P05LogK : Rat) * L2.hi))) = N3.frac (935772844682) 1099511627776 := root129_rup_cert (935772844682 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G004082P05LogPositive.lo = N3.frac (116971605585) (137438953472) := rfl
  have hBridge121 : q11EdgeS001G004082P05LogPositive.hi = N3.frac (467886422341) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (935772844680 : Int) * 137438953472 = (116971605585 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G004082P05LogY * q11EdgeS001G004082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G004082P05LogY * q11EdgeS001G004082P05LogP6) / ((1 : Rat) - (q11EdgeS001G004082P05LogY ^ 2))))) + ((q11EdgeS001G004082P05LogK : Rat) * L2.lo))) = q11EdgeS001G004082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (935772844682 : Int) * 549755813888 = (467886422341 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G004082P05LogY * q11EdgeS001G004082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G004082P05LogY * q11EdgeS001G004082P05LogP6) / ((1 : Rat) - (q11EdgeS001G004082P05LogY ^ 2))))) + ((q11EdgeS001G004082P05LogUp - q11EdgeS001G004082P05LogDown) / q11EdgeS001G004082P05LogDown)) + ((q11EdgeS001G004082P05LogK : Rat) * L2.hi))) = q11EdgeS001G004082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G004082P05LogValue : QI := ⟨((116971605585 : Rat) / 137438953472), ((467886422341 : Rat) / 549755813888)⟩
theorem q11EdgeS001G004082P05LogValue_exact : logI q11EdgeS001G004082P05LogArgument = q11EdgeS001G004082P05LogValue := by
  refine q11LogI082_exact q11EdgeS001G004082P05LogArgument q11EdgeS001G004082P05LogK q11EdgeS001G004082P05LogPositive q11EdgeS001G004082P05LogValue q11EdgeS001G004082P05LogK_exact q11EdgeS001G004082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P05LogArgument = N3.frac (57315440506620401708157283116027132273049) (24471021239932870023704950042414506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24471021239932870023704950042414506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24471021239932870023704950042414506249999 rfl
  have hInt7 : (0 : Int) * 24471021239932870023704950042414506250000 < (57315440506620401708157283116027132273049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57315440506620401708157283116027132273048 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G004082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G004082P05LogPositive.lo = N3.frac (116971605585) (137438953472) := rfl
  have hBridge10 : q11EdgeS001G004082P05LogPositive.hi = N3.frac (467886422341) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G004082P05LogValue.lo = N3.frac (116971605585) (137438953472) := rfl
  have hBridge12 : q11EdgeS001G004082P05LogValue.hi = N3.frac (467886422341) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (116971605585 : Int) * 137438953472 = (116971605585 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS001G004082P05LogPositive.lo = q11EdgeS001G004082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (467886422341 : Int) * 549755813888 = (467886422341 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G004082P05LogPositive.hi = q11EdgeS001G004082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G004082P05AtanMagnitude : Rat := ((239094497740624855493 : Rat) / 12217268793750000000)
def q11EdgeS001G004082P05AtanReduced : Rat := ((12217268793750000000 : Rat) / 239094497740624855493)
def q11EdgeS001G004082P05AtanRatio : Rat := ((12217268793750000000 : Rat) / 239094497740624855493)
def q11EdgeS001G004082P05AtanDown : Rat := ((56182928613 : Rat) / 1099511627776)
def q11EdgeS001G004082P05AtanUp : Rat := ((28091464307 : Rat) / 549755813888)
def q11EdgeS001G004082P05AtanIndex : Nat := 0
theorem q11EdgeS001G004082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G004082P05AtanArgument = q11EdgeS001G004082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS001G004082P05AtanArgument = N3.frac (239094497740624855493) (12217268793750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12217268793750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12217268793749999999 rfl
  have hInt5 : (0 : Int) * 12217268793750000000 ≤ (239094497740624855493 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 239094497740624855493 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G004082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G004082P05AtanMagnitude = N3.frac (239094497740624855493) (12217268793750000000) := rfl
  have hInt8 : (12217268793750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12217268793750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (239094497740624855493 : Int) * 12217268793750000000 = (239094497740624855493 : Int) * 12217268793750000000 := rfl
  have hBridge11 : q11EdgeS001G004082P05AtanArgument = q11EdgeS001G004082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G004082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS001G004082P05AtanMagnitude = q11EdgeS001G004082P05AtanReduced := by
  have hBridge1 : q11EdgeS001G004082P05AtanMagnitude = N3.frac (239094497740624855493) (12217268793750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12217268793750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12217268793749999999 rfl
  have hInt5 : (1 : Int) * 12217268793750000000 < (239094497740624855493 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 226877228946874855492 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G004082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (12217268793750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (239094497740624855493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (239094497740624855493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 12217268793750000000 * (239094497740624855493 : Int) = (12217268793750000000 : Int) * 1 * (239094497740624855493 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G004082P05AtanMagnitude) = N3.frac (12217268793750000000) (239094497740624855493) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G004082P05AtanReduced = N3.frac (12217268793750000000) (239094497740624855493) := rfl
  have hInt14 : (239094497740624855493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (239094497740624855493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (12217268793750000000 : Int) * 239094497740624855493 = (12217268793750000000 : Int) * 239094497740624855493 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G004082P05AtanMagnitude) = q11EdgeS001G004082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G004082P05AtanIndex_exact : atIdx q11EdgeS001G004082P05AtanReduced = q11EdgeS001G004082P05AtanIndex := by
  have hBridge1 : q11EdgeS001G004082P05AtanReduced = N3.frac (12217268793750000000) (239094497740624855493) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (239094497740624855493 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 239094497740624855492 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (12217268793750000000 : Int) * 8 < (1 : Int) * 239094497740624855493 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141356347390624855492 rfl
  have hBridge13 : q11EdgeS001G004082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G004082P05AtanIndex]
theorem q11EdgeS001G004082P05AtanRatio_exact : (q11EdgeS001G004082P05AtanReduced - (q11EdgeS001G004082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS001G004082P05AtanReduced * ((q11EdgeS001G004082P05AtanIndex : Rat) / 4)) = q11EdgeS001G004082P05AtanRatio := by
  have hBridge1 : q11EdgeS001G004082P05AtanReduced = N3.frac (12217268793750000000) (239094497740624855493) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G004082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G004082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G004082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G004082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (239094497740624855493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (239094497740624855493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((12217268793750000000 : Int) * 1 - (0 : Int) * 239094497740624855493) * (239094497740624855493 : Int) = (12217268793750000000 : Int) * 239094497740624855493 * 1 := rfl
  have hBridge16 : (q11EdgeS001G004082P05AtanReduced - ((q11EdgeS001G004082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (12217268793750000000) (239094497740624855493) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (239094497740624855493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12217268793750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 239094497740624855493 * 1 := rfl
  have hBridge22 : (q11EdgeS001G004082P05AtanReduced * ((q11EdgeS001G004082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G004082P05AtanReduced * ((q11EdgeS001G004082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (239094497740624855493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (239094497740624855493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (12217268793750000000 : Int) * 1 * (239094497740624855493 : Int) = (12217268793750000000 : Int) * 239094497740624855493 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G004082P05AtanReduced - ((q11EdgeS001G004082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G004082P05AtanReduced * ((q11EdgeS001G004082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (12217268793750000000) (239094497740624855493) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G004082P05AtanRatio = N3.frac (12217268793750000000) (239094497740624855493) := rfl
  have hInt35 : (239094497740624855493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (239094497740624855493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (12217268793750000000 : Int) * 239094497740624855493 = (12217268793750000000 : Int) * 239094497740624855493 := rfl
  have hBridge38 : ((q11EdgeS001G004082P05AtanReduced - ((q11EdgeS001G004082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G004082P05AtanReduced * ((q11EdgeS001G004082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G004082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G004082P05AtanDown_exact : rdn q11EdgeS001G004082P05AtanRatio = q11EdgeS001G004082P05AtanDown := by
  have hBridge1 : q11EdgeS001G004082P05AtanRatio = N3.frac (12217268793750000000) (239094497740624855493) := rfl
  have hInt2 : 0 < (239094497740624855493 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (56182928613 : Int) * 239094497740624855493 ≤ (12217268793750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70374469023340078791 rfl
  have hInt4 : (12217268793750000000 : Int) * 1099511627776 < ((56182928613 : Int)+1) * 239094497740624855493 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 168720028717284776701 rfl
  have hBridge5 : (rdn q11EdgeS001G004082P05AtanRatio) = N3.frac (56182928613) 1099511627776 := root129_rdn_cert (56182928613 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G004082P05AtanDown = N3.frac (56182928613) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (56182928613 : Int) * 1099511627776 = (56182928613 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G004082P05AtanRatio) = q11EdgeS001G004082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G004082P05AtanUp_exact : rup q11EdgeS001G004082P05AtanRatio = q11EdgeS001G004082P05AtanUp := by
  have hBridge1 : q11EdgeS001G004082P05AtanRatio = N3.frac (12217268793750000000) (239094497740624855493) := rfl
  have hInt2 : 0 < (239094497740624855493 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((56182928614 : Int)-1) * 239094497740624855493 < (12217268793750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70374469023340078790 rfl
  have hInt4 : (12217268793750000000 : Int) * 1099511627776 ≤ (56182928614 : Int) * 239094497740624855493 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168720028717284776702 rfl
  have hBridge5 : (rup q11EdgeS001G004082P05AtanRatio) = N3.frac (56182928614) 1099511627776 := root129_rup_cert (56182928614 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G004082P05AtanUp = N3.frac (28091464307) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (56182928614 : Int) * 549755813888 = (28091464307 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G004082P05AtanRatio) = q11EdgeS001G004082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G004082P05AtanH0 : Rat := ((141900327950188007519165940416538742319159641259269199201015808176792251468924173911339807515754661972720008274248807998051 : Rat) / (55 * 2 ^ 400))
def q11EdgeS001G004082P05AtanH1 : Rat := ((117295585531122549553462950471416336966244431033324313092244826737546850630897558374535450208619823 : Rat) / (165 * 2 ^ 320))
def q11EdgeS001G004082P05AtanH2 : Rat := ((19399144112379675567948846073344944736834026341383912152045526175049333651 : Rat) / (55 * 2 ^ 240))
def q11EdgeS001G004082P05AtanH3 : Rat := ((16043939753448277420600677669751801694831823937431 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G004082P05AtanH4 : Rat := ((13269775322553119834834015 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G004082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G004082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G004082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G004082P05AtanP1 : Rat := ((3156521467533454103769 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G004082P05AtanP2 : Rat := ((9963627774999550749696761499073987020005361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G004082P05AtanP3 : Rat := ((31450404966298665981774072341763258603936539120763085925830305609 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G004082P05AtanP4 : Rat := ((99273878438742498299401451601274262664914826628109930758067208715921551688828468740321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G004082P05AtanP5 : Rat := ((313360128457197198217483707628062942649495669706490658473341127115529272185956562336637484132347571448369849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G004082P05AtanP6 : Rat := ((989127972544183793308814301903537945699410484016686911489189132452210793466280876961164216729882107952968142833042314054336860881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G004082P05AtanH6_exact : hsum (-q11EdgeS001G004082P05AtanDown ^ 2) 6 0 = q11EdgeS001G004082P05AtanH6 := by
  have hBridge1 : q11EdgeS001G004082P05AtanDown = N3.frac (56182928613) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56182928613 : Int) * (56182928613 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3156521467533454103769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082P05AtanDown * q11EdgeS001G004082P05AtanDown) = N3.frac (3156521467533454103769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P05AtanDown ^ 2) = (q11EdgeS001G004082P05AtanDown * q11EdgeS001G004082P05AtanDown) := pow_two q11EdgeS001G004082P05AtanDown
  have hBridge8 : (q11EdgeS001G004082P05AtanDown ^ 2) = N3.frac (3156521467533454103769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P05AtanDown ^ 2)) = N3.frac (-3156521467533454103769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3156521467533454103769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G004082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G004082P05AtanH5_exact : hsum (-q11EdgeS001G004082P05AtanDown ^ 2) 5 1 = q11EdgeS001G004082P05AtanH5 := by
  have hBridge1 : q11EdgeS001G004082P05AtanDown = N3.frac (56182928613) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56182928613 : Int) * (56182928613 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3156521467533454103769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082P05AtanDown * q11EdgeS001G004082P05AtanDown) = N3.frac (3156521467533454103769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P05AtanDown ^ 2) = (q11EdgeS001G004082P05AtanDown * q11EdgeS001G004082P05AtanDown) := pow_two q11EdgeS001G004082P05AtanDown
  have hBridge8 : (q11EdgeS001G004082P05AtanDown ^ 2) = N3.frac (3156521467533454103769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P05AtanDown ^ 2)) = N3.frac (-3156521467533454103769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3156521467533454103769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3156521467533454103769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G004082P05AtanDown ^ 2)) * q11EdgeS001G004082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G004082P05AtanDown ^ 2)) * q11EdgeS001G004082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G004082P05AtanDown ^ 2)) * q11EdgeS001G004082P05AtanH6)) = q11EdgeS001G004082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082P05AtanDown ^ 2) 5 0 q11EdgeS001G004082P05AtanH6 q11EdgeS001G004082P05AtanH5 q11EdgeS001G004082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_beccb8714ddadb35 : q11EdgeS001G004082P05AtanH4 = N3.frac (13269775322553119834834015) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G004082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P05AtanH4_exact : hsum (-q11EdgeS001G004082P05AtanDown ^ 2) 4 2 = q11EdgeS001G004082P05AtanH4 := by
  have hBridge1 : q11EdgeS001G004082P05AtanDown = N3.frac (56182928613) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56182928613 : Int) * (56182928613 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3156521467533454103769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082P05AtanDown * q11EdgeS001G004082P05AtanDown) = N3.frac (3156521467533454103769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P05AtanDown ^ 2) = (q11EdgeS001G004082P05AtanDown * q11EdgeS001G004082P05AtanDown) := pow_two q11EdgeS001G004082P05AtanDown
  have hBridge8 : (q11EdgeS001G004082P05AtanDown ^ 2) = N3.frac (3156521467533454103769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P05AtanDown ^ 2)) = N3.frac (-3156521467533454103769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3156521467533454103769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P05AtanH4 = N3.frac (13269775322553119834834015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_beccb8714ddadb35
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3156521467533454103769 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3156521467533454103769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G004082P05AtanDown ^ 2)) * q11EdgeS001G004082P05AtanH5) = N3.frac (-3156521467533454103769) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3156521467533454103769 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13269775322553119834834015 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G004082P05AtanDown ^ 2)) * q11EdgeS001G004082P05AtanH5)) = N3.frac (13269775322553119834834015) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13269775322553119834834015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13269775322553119834834015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G004082P05AtanDown ^ 2)) * q11EdgeS001G004082P05AtanH5)) = q11EdgeS001G004082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082P05AtanDown ^ 2) 4 1 q11EdgeS001G004082P05AtanH5 q11EdgeS001G004082P05AtanH4 q11EdgeS001G004082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3153d71030a407a1 : q11EdgeS001G004082P05AtanH3 = N3.frac (16043939753448277420600677669751801694831823937431) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G004082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P05AtanH3_exact : hsum (-q11EdgeS001G004082P05AtanDown ^ 2) 3 3 = q11EdgeS001G004082P05AtanH3 := by
  have hBridge1 : q11EdgeS001G004082P05AtanDown = N3.frac (56182928613) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56182928613 : Int) * (56182928613 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3156521467533454103769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082P05AtanDown * q11EdgeS001G004082P05AtanDown) = N3.frac (3156521467533454103769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P05AtanDown ^ 2) = (q11EdgeS001G004082P05AtanDown * q11EdgeS001G004082P05AtanDown) := pow_two q11EdgeS001G004082P05AtanDown
  have hBridge8 : (q11EdgeS001G004082P05AtanDown ^ 2) = N3.frac (3156521467533454103769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P05AtanDown ^ 2)) = N3.frac (-3156521467533454103769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3156521467533454103769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P05AtanH3 = N3.frac (16043939753448277420600677669751801694831823937431) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3153d71030a407a1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082P05AtanH4 = N3.frac (13269775322553119834834015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_beccb8714ddadb35
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3156521467533454103769 : Int) * (13269775322553119834834015 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-4654036741664954234265070018187360197633433615 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082P05AtanDown ^ 2)) * q11EdgeS001G004082P05AtanH4) = N3.frac (-4654036741664954234265070018187360197633433615) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-4654036741664954234265070018187360197633433615 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16043939753448277420600677669751801694831823937431 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G004082P05AtanDown ^ 2)) * q11EdgeS001G004082P05AtanH4)) = N3.frac (16043939753448277420600677669751801694831823937431) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16043939753448277420600677669751801694831823937431 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16043939753448277420600677669751801694831823937431 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G004082P05AtanDown ^ 2)) * q11EdgeS001G004082P05AtanH4)) = q11EdgeS001G004082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082P05AtanDown ^ 2) 3 2 q11EdgeS001G004082P05AtanH4 q11EdgeS001G004082P05AtanH3 q11EdgeS001G004082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_76d95e7124f69dc1 : q11EdgeS001G004082P05AtanH2 = N3.frac (19399144112379675567948846073344944736834026341383912152045526175049333651) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G004082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P05AtanH2_exact : hsum (-q11EdgeS001G004082P05AtanDown ^ 2) 2 4 = q11EdgeS001G004082P05AtanH2 := by
  have hBridge1 : q11EdgeS001G004082P05AtanDown = N3.frac (56182928613) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56182928613 : Int) * (56182928613 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3156521467533454103769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082P05AtanDown * q11EdgeS001G004082P05AtanDown) = N3.frac (3156521467533454103769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P05AtanDown ^ 2) = (q11EdgeS001G004082P05AtanDown * q11EdgeS001G004082P05AtanDown) := pow_two q11EdgeS001G004082P05AtanDown
  have hBridge8 : (q11EdgeS001G004082P05AtanDown ^ 2) = N3.frac (3156521467533454103769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P05AtanDown ^ 2)) = N3.frac (-3156521467533454103769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3156521467533454103769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P05AtanH2 = N3.frac (19399144112379675567948846073344944736834026341383912152045526175049333651) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_76d95e7124f69dc1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082P05AtanH3 = N3.frac (16043939753448277420600677669751801694831823937431) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3153d71030a407a1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3156521467533454103769 : Int) * (16043939753448277420600677669751801694831823937431 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-7234720036510411493485286965431787453659304849579277458428407833896777 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082P05AtanDown ^ 2)) * q11EdgeS001G004082P05AtanH3) = N3.frac (-7234720036510411493485286965431787453659304849579277458428407833896777) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-7234720036510411493485286965431787453659304849579277458428407833896777 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19399144112379675567948846073344944736834026341383912152045526175049333651 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G004082P05AtanDown ^ 2)) * q11EdgeS001G004082P05AtanH3)) = N3.frac (19399144112379675567948846073344944736834026341383912152045526175049333651) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19399144112379675567948846073344944736834026341383912152045526175049333651 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19399144112379675567948846073344944736834026341383912152045526175049333651 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G004082P05AtanDown ^ 2)) * q11EdgeS001G004082P05AtanH3)) = q11EdgeS001G004082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082P05AtanDown ^ 2) 2 3 q11EdgeS001G004082P05AtanH3 q11EdgeS001G004082P05AtanH2 q11EdgeS001G004082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_262862b5ebcd9f23 : q11EdgeS001G004082P05AtanH1 = N3.frac (117295585531122549553462950471416336966244431033324313092244826737546850630897558374535450208619823) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G004082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P05AtanH1_exact : hsum (-q11EdgeS001G004082P05AtanDown ^ 2) 1 5 = q11EdgeS001G004082P05AtanH1 := by
  have hBridge1 : q11EdgeS001G004082P05AtanDown = N3.frac (56182928613) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56182928613 : Int) * (56182928613 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3156521467533454103769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082P05AtanDown * q11EdgeS001G004082P05AtanDown) = N3.frac (3156521467533454103769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P05AtanDown ^ 2) = (q11EdgeS001G004082P05AtanDown * q11EdgeS001G004082P05AtanDown) := pow_two q11EdgeS001G004082P05AtanDown
  have hBridge8 : (q11EdgeS001G004082P05AtanDown ^ 2) = N3.frac (3156521467533454103769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P05AtanDown ^ 2)) = N3.frac (-3156521467533454103769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3156521467533454103769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P05AtanH1 = N3.frac (117295585531122549553462950471416336966244431033324313092244826737546850630897558374535450208619823) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_262862b5ebcd9f23
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082P05AtanH2 = N3.frac (19399144112379675567948846073344944736834026341383912152045526175049333651) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_76d95e7124f69dc1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-3156521467533454103769 : Int) * (19399144112379675567948846073344944736834026341383912152045526175049333651 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-61233814842501659421081122636343112301439232097196418280820564225078095679223958909154857630619 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082P05AtanDown ^ 2)) * q11EdgeS001G004082P05AtanH2) = N3.frac (-61233814842501659421081122636343112301439232097196418280820564225078095679223958909154857630619) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-61233814842501659421081122636343112301439232097196418280820564225078095679223958909154857630619 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (117295585531122549553462950471416336966244431033324313092244826737546850630897558374535450208619823 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G004082P05AtanDown ^ 2)) * q11EdgeS001G004082P05AtanH2)) = N3.frac (117295585531122549553462950471416336966244431033324313092244826737546850630897558374535450208619823) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (117295585531122549553462950471416336966244431033324313092244826737546850630897558374535450208619823 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (117295585531122549553462950471416336966244431033324313092244826737546850630897558374535450208619823 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G004082P05AtanDown ^ 2)) * q11EdgeS001G004082P05AtanH2)) = q11EdgeS001G004082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082P05AtanDown ^ 2) 1 4 q11EdgeS001G004082P05AtanH2 q11EdgeS001G004082P05AtanH1 q11EdgeS001G004082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e206d1bbde5de5fe : q11EdgeS001G004082P05AtanH0 = N3.frac (141900327950188007519165940416538742319159641259269199201015808176792251468924173911339807515754661972720008274248807998051) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G004082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P05AtanH0_exact : hsum (-q11EdgeS001G004082P05AtanDown ^ 2) 0 6 = q11EdgeS001G004082P05AtanH0 := by
  have hBridge1 : q11EdgeS001G004082P05AtanDown = N3.frac (56182928613) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56182928613 : Int) * (56182928613 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3156521467533454103769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082P05AtanDown * q11EdgeS001G004082P05AtanDown) = N3.frac (3156521467533454103769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P05AtanDown ^ 2) = (q11EdgeS001G004082P05AtanDown * q11EdgeS001G004082P05AtanDown) := pow_two q11EdgeS001G004082P05AtanDown
  have hBridge8 : (q11EdgeS001G004082P05AtanDown ^ 2) = N3.frac (3156521467533454103769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P05AtanDown ^ 2)) = N3.frac (-3156521467533454103769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3156521467533454103769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P05AtanH0 = N3.frac (141900327950188007519165940416538742319159641259269199201015808176792251468924173911339807515754661972720008274248807998051) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e206d1bbde5de5fe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082P05AtanH1 = N3.frac (117295585531122549553462950471416336966244431033324313092244826737546850630897558374535450208619823) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_262862b5ebcd9f23
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-3156521467533454103769 : Int) * (117295585531122549553462950471416336966244431033324313092244826737546850630897558374535450208619823 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-123415344591964911909614043626910768974177346338094004670456432943367742002091793290686914652918756254666184252304137629 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082P05AtanDown ^ 2)) * q11EdgeS001G004082P05AtanH1) = N3.frac (-123415344591964911909614043626910768974177346338094004670456432943367742002091793290686914652918756254666184252304137629) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-123415344591964911909614043626910768974177346338094004670456432943367742002091793290686914652918756254666184252304137629 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (141900327950188007519165940416538742319159641259269199201015808176792251468924173911339807515754661972720008274248807998051 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G004082P05AtanDown ^ 2)) * q11EdgeS001G004082P05AtanH1)) = N3.frac (141900327950188007519165940416538742319159641259269199201015808176792251468924173911339807515754661972720008274248807998051) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (141900327950188007519165940416538742319159641259269199201015808176792251468924173911339807515754661972720008274248807998051 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (141900327950188007519165940416538742319159641259269199201015808176792251468924173911339807515754661972720008274248807998051 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G004082P05AtanDown ^ 2)) * q11EdgeS001G004082P05AtanH1)) = q11EdgeS001G004082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082P05AtanDown ^ 2) 0 5 q11EdgeS001G004082P05AtanH1 q11EdgeS001G004082P05AtanH0 q11EdgeS001G004082P05AtanH1_exact hBridge33
theorem q11EdgeS001G004082P05AtanP0_exact : (q11EdgeS001G004082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G004082P05AtanP0 := by
  have hBridge1 : q11EdgeS001G004082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G004082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f2fbbb48e3ed277e : q11EdgeS001G004082P05AtanP1 = N3.frac (3156521467533454103769) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G004082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P05AtanP1_exact : (q11EdgeS001G004082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G004082P05AtanP1 := by
  have hBridge1 : q11EdgeS001G004082P05AtanP1 = N3.frac (3156521467533454103769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f2fbbb48e3ed277e
  have hBridge2 : q11EdgeS001G004082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G004082P05AtanDown = N3.frac (56182928613) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56182928613 : Int) * (56182928613 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3156521467533454103769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G004082P05AtanDown * q11EdgeS001G004082P05AtanDown) = N3.frac (3156521467533454103769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P05AtanDown ^ 2) = (q11EdgeS001G004082P05AtanDown * q11EdgeS001G004082P05AtanDown) := pow_two q11EdgeS001G004082P05AtanDown
  have hBridge10 : (q11EdgeS001G004082P05AtanDown ^ 2) = N3.frac (3156521467533454103769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3156521467533454103769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3156521467533454103769 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P05AtanP0 * (q11EdgeS001G004082P05AtanDown ^ 2)) = N3.frac (3156521467533454103769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3156521467533454103769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3156521467533454103769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082P05AtanP0 * (q11EdgeS001G004082P05AtanDown ^ 2)) = q11EdgeS001G004082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P05AtanDown ^ 2) 0 q11EdgeS001G004082P05AtanP0 q11EdgeS001G004082P05AtanP1 q11EdgeS001G004082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3029ede969cd57fd : q11EdgeS001G004082P05AtanP2 = N3.frac (9963627774999550749696761499073987020005361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G004082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P05AtanP2_exact : (q11EdgeS001G004082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G004082P05AtanP2 := by
  have hBridge1 : q11EdgeS001G004082P05AtanP2 = N3.frac (9963627774999550749696761499073987020005361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3029ede969cd57fd
  have hBridge2 : q11EdgeS001G004082P05AtanP1 = N3.frac (3156521467533454103769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f2fbbb48e3ed277e
  have hBridge3 : q11EdgeS001G004082P05AtanDown = N3.frac (56182928613) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56182928613 : Int) * (56182928613 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3156521467533454103769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G004082P05AtanDown * q11EdgeS001G004082P05AtanDown) = N3.frac (3156521467533454103769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P05AtanDown ^ 2) = (q11EdgeS001G004082P05AtanDown * q11EdgeS001G004082P05AtanDown) := pow_two q11EdgeS001G004082P05AtanDown
  have hBridge10 : (q11EdgeS001G004082P05AtanDown ^ 2) = N3.frac (3156521467533454103769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3156521467533454103769 : Int) * (3156521467533454103769 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (9963627774999550749696761499073987020005361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P05AtanP1 * (q11EdgeS001G004082P05AtanDown ^ 2)) = N3.frac (9963627774999550749696761499073987020005361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9963627774999550749696761499073987020005361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (9963627774999550749696761499073987020005361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082P05AtanP1 * (q11EdgeS001G004082P05AtanDown ^ 2)) = q11EdgeS001G004082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P05AtanDown ^ 2) 1 q11EdgeS001G004082P05AtanP1 q11EdgeS001G004082P05AtanP2 q11EdgeS001G004082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_80a4b911216f1f76 : q11EdgeS001G004082P05AtanP3 = N3.frac (31450404966298665981774072341763258603936539120763085925830305609) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G004082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P05AtanP3_exact : (q11EdgeS001G004082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G004082P05AtanP3 := by
  have hBridge1 : q11EdgeS001G004082P05AtanP3 = N3.frac (31450404966298665981774072341763258603936539120763085925830305609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_80a4b911216f1f76
  have hBridge2 : q11EdgeS001G004082P05AtanP2 = N3.frac (9963627774999550749696761499073987020005361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3029ede969cd57fd
  have hBridge3 : q11EdgeS001G004082P05AtanDown = N3.frac (56182928613) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56182928613 : Int) * (56182928613 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3156521467533454103769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G004082P05AtanDown * q11EdgeS001G004082P05AtanDown) = N3.frac (3156521467533454103769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P05AtanDown ^ 2) = (q11EdgeS001G004082P05AtanDown * q11EdgeS001G004082P05AtanDown) := pow_two q11EdgeS001G004082P05AtanDown
  have hBridge10 : (q11EdgeS001G004082P05AtanDown ^ 2) = N3.frac (3156521467533454103769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9963627774999550749696761499073987020005361 : Int) * (3156521467533454103769 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (31450404966298665981774072341763258603936539120763085925830305609 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P05AtanP2 * (q11EdgeS001G004082P05AtanDown ^ 2)) = N3.frac (31450404966298665981774072341763258603936539120763085925830305609) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31450404966298665981774072341763258603936539120763085925830305609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (31450404966298665981774072341763258603936539120763085925830305609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082P05AtanP2 * (q11EdgeS001G004082P05AtanDown ^ 2)) = q11EdgeS001G004082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P05AtanDown ^ 2) 2 q11EdgeS001G004082P05AtanP2 q11EdgeS001G004082P05AtanP3 q11EdgeS001G004082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_081389e6a0fa7fc9 : q11EdgeS001G004082P05AtanP4 = N3.frac (99273878438742498299401451601274262664914826628109930758067208715921551688828468740321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G004082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P05AtanP4_exact : (q11EdgeS001G004082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G004082P05AtanP4 := by
  have hBridge1 : q11EdgeS001G004082P05AtanP4 = N3.frac (99273878438742498299401451601274262664914826628109930758067208715921551688828468740321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_081389e6a0fa7fc9
  have hBridge2 : q11EdgeS001G004082P05AtanP3 = N3.frac (31450404966298665981774072341763258603936539120763085925830305609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_80a4b911216f1f76
  have hBridge3 : q11EdgeS001G004082P05AtanDown = N3.frac (56182928613) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56182928613 : Int) * (56182928613 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3156521467533454103769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G004082P05AtanDown * q11EdgeS001G004082P05AtanDown) = N3.frac (3156521467533454103769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P05AtanDown ^ 2) = (q11EdgeS001G004082P05AtanDown * q11EdgeS001G004082P05AtanDown) := pow_two q11EdgeS001G004082P05AtanDown
  have hBridge10 : (q11EdgeS001G004082P05AtanDown ^ 2) = N3.frac (3156521467533454103769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31450404966298665981774072341763258603936539120763085925830305609 : Int) * (3156521467533454103769 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (99273878438742498299401451601274262664914826628109930758067208715921551688828468740321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P05AtanP3 * (q11EdgeS001G004082P05AtanDown ^ 2)) = N3.frac (99273878438742498299401451601274262664914826628109930758067208715921551688828468740321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (99273878438742498299401451601274262664914826628109930758067208715921551688828468740321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (99273878438742498299401451601274262664914826628109930758067208715921551688828468740321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082P05AtanP3 * (q11EdgeS001G004082P05AtanDown ^ 2)) = q11EdgeS001G004082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P05AtanDown ^ 2) 3 q11EdgeS001G004082P05AtanP3 q11EdgeS001G004082P05AtanP4 q11EdgeS001G004082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_37d86f8331fde4d4 : q11EdgeS001G004082P05AtanP5 = N3.frac (313360128457197198217483707628062942649495669706490658473341127115529272185956562336637484132347571448369849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G004082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P05AtanP5_exact : (q11EdgeS001G004082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G004082P05AtanP5 := by
  have hBridge1 : q11EdgeS001G004082P05AtanP5 = N3.frac (313360128457197198217483707628062942649495669706490658473341127115529272185956562336637484132347571448369849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_37d86f8331fde4d4
  have hBridge2 : q11EdgeS001G004082P05AtanP4 = N3.frac (99273878438742498299401451601274262664914826628109930758067208715921551688828468740321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_081389e6a0fa7fc9
  have hBridge3 : q11EdgeS001G004082P05AtanDown = N3.frac (56182928613) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56182928613 : Int) * (56182928613 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3156521467533454103769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G004082P05AtanDown * q11EdgeS001G004082P05AtanDown) = N3.frac (3156521467533454103769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P05AtanDown ^ 2) = (q11EdgeS001G004082P05AtanDown * q11EdgeS001G004082P05AtanDown) := pow_two q11EdgeS001G004082P05AtanDown
  have hBridge10 : (q11EdgeS001G004082P05AtanDown ^ 2) = N3.frac (3156521467533454103769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (99273878438742498299401451601274262664914826628109930758067208715921551688828468740321 : Int) * (3156521467533454103769 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (313360128457197198217483707628062942649495669706490658473341127115529272185956562336637484132347571448369849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P05AtanP4 * (q11EdgeS001G004082P05AtanDown ^ 2)) = N3.frac (313360128457197198217483707628062942649495669706490658473341127115529272185956562336637484132347571448369849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (313360128457197198217483707628062942649495669706490658473341127115529272185956562336637484132347571448369849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (313360128457197198217483707628062942649495669706490658473341127115529272185956562336637484132347571448369849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082P05AtanP4 * (q11EdgeS001G004082P05AtanDown ^ 2)) = q11EdgeS001G004082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P05AtanDown ^ 2) 4 q11EdgeS001G004082P05AtanP4 q11EdgeS001G004082P05AtanP5 q11EdgeS001G004082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e13ab37aa2d1a7c7 : q11EdgeS001G004082P05AtanP6 = N3.frac (989127972544183793308814301903537945699410484016686911489189132452210793466280876961164216729882107952968142833042314054336860881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G004082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P05AtanP6_exact : (q11EdgeS001G004082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G004082P05AtanP6 := by
  have hBridge1 : q11EdgeS001G004082P05AtanP6 = N3.frac (989127972544183793308814301903537945699410484016686911489189132452210793466280876961164216729882107952968142833042314054336860881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e13ab37aa2d1a7c7
  have hBridge2 : q11EdgeS001G004082P05AtanP5 = N3.frac (313360128457197198217483707628062942649495669706490658473341127115529272185956562336637484132347571448369849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_37d86f8331fde4d4
  have hBridge3 : q11EdgeS001G004082P05AtanDown = N3.frac (56182928613) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56182928613 : Int) * (56182928613 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3156521467533454103769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G004082P05AtanDown * q11EdgeS001G004082P05AtanDown) = N3.frac (3156521467533454103769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P05AtanDown ^ 2) = (q11EdgeS001G004082P05AtanDown * q11EdgeS001G004082P05AtanDown) := pow_two q11EdgeS001G004082P05AtanDown
  have hBridge10 : (q11EdgeS001G004082P05AtanDown ^ 2) = N3.frac (3156521467533454103769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (313360128457197198217483707628062942649495669706490658473341127115529272185956562336637484132347571448369849 : Int) * (3156521467533454103769 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (989127972544183793308814301903537945699410484016686911489189132452210793466280876961164216729882107952968142833042314054336860881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P05AtanP5 * (q11EdgeS001G004082P05AtanDown ^ 2)) = N3.frac (989127972544183793308814301903537945699410484016686911489189132452210793466280876961164216729882107952968142833042314054336860881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (989127972544183793308814301903537945699410484016686911489189132452210793466280876961164216729882107952968142833042314054336860881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (989127972544183793308814301903537945699410484016686911489189132452210793466280876961164216729882107952968142833042314054336860881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082P05AtanP5 * (q11EdgeS001G004082P05AtanDown ^ 2)) = q11EdgeS001G004082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P05AtanDown ^ 2) 5 q11EdgeS001G004082P05AtanP5 q11EdgeS001G004082P05AtanP6 q11EdgeS001G004082P05AtanP5_exact hBridge19
def q11EdgeS001G004082P05AtanSeries : QI := ⟨((125294145398485217844951513498587798534756808874538756445282403915037216901534514844472798827668795885151542186292863276576755912749318775000244064369345876829 : Rat) / (715 * 2 ^ 520)), ((125294145400717274171359137706868865814331631410338269807619312054164321514208536117704602013910801369615750755225084785361121975839993971155725560854225038499 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS001G004082P05AtanShifted : QI := ⟨((125294145398485217844951513498587798534756808874538756445282403915037216901534514844472798827668795885151542186292863276576755912749318775000244064369345876829 : Rat) / (715 * 2 ^ 520)), ((125294145400717274171359137706868865814331631410338269807619312054164321514208536117704602013910801369615750755225084785361121975839993971155725560854225038499 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS001G004082P05AtanPositive : QI := ⟨((71138372016294192364295393275849218815827589684187730827258087567017058658681185109408492428999761644526631218258106208003590421471102516705098753952954385931999397862312489 : Rat) / (13637542724609375 * 2 ^ 520)), ((71138372016336765460354781437046204673697786412210449328124138740000862656330695010579718198549423579906294379089835553817461485079328286318304416680965949471217844127921623 : Rat) / (13637542724609375 * 2 ^ 520))⟩
def q11EdgeS001G004082P05AtanValue : QI := ⟨((417743679807 : Rat) / 274877906944), ((835487359615 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_05df3000e28c3e02 : q11EdgeS001G004082P05AtanSeries.lo = N3.frac (125294145398485217844951513498587798534756808874538756445282403915037216901534514844472798827668795885151542186292863276576755912749318775000244064369345876829) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G004082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fde751d584435d08 : q11EdgeS001G004082P05AtanSeries.hi = N3.frac (125294145400717274171359137706868865814331631410338269807619312054164321514208536117704602013910801369615750755225084785361121975839993971155725560854225038499) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G004082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P05AtanSeries_exact : atser q11EdgeS001G004082P05AtanRatio = q11EdgeS001G004082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G004082P05AtanRatio q11EdgeS001G004082P05AtanDown q11EdgeS001G004082P05AtanUp q11EdgeS001G004082P05AtanH0 q11EdgeS001G004082P05AtanP6 q11EdgeS001G004082P05AtanSeries
    q11EdgeS001G004082P05AtanDown_exact q11EdgeS001G004082P05AtanUp_exact q11EdgeS001G004082P05AtanH0_exact q11EdgeS001G004082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P05AtanDown = N3.frac (56182928613) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G004082P05AtanUp = N3.frac (28091464307) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G004082P05AtanH0 = N3.frac (141900327950188007519165940416538742319159641259269199201015808176792251468924173911339807515754661972720008274248807998051) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e206d1bbde5de5fe
  have hBridge7 : q11EdgeS001G004082P05AtanP6 = N3.frac (989127972544183793308814301903537945699410484016686911489189132452210793466280876961164216729882107952968142833042314054336860881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e13ab37aa2d1a7c7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (56182928613 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56182928613 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G004082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (56182928613 : Int) * (141900327950188007519165940416538742319159641259269199201015808176792251468924173911339807515754661972720008274248807998051 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (7972375995386701446378007259723407644266148187020210843260347787881220747610111250770801396842805046435273978308890105954842776133263 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G004082P05AtanDown * q11EdgeS001G004082P05AtanH0) = N3.frac (7972375995386701446378007259723407644266148187020210843260347787881220747610111250770801396842805046435273978308890105954842776133263) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (56182928613 : Int) * (989127972544183793308814301903537945699410484016686911489189132452210793466280876961164216729882107952968142833042314054336860881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (55572106270571302047820660987519902415366649579693298248968562549817960643344145332916125561905026775027568730252003908123134457931735288053 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G004082P05AtanDown * q11EdgeS001G004082P05AtanP6) = N3.frac (55572106270571302047820660987519902415366649579693298248968562549817960643344145332916125561905026775027568730252003908123134457931735288053) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (55572106270571302047820660987519902415366649579693298248968562549817960643344145332916125561905026775027568730252003908123134457931735288053 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (55572106270571302047820660987519902415366649579693298248968562549817960643344145332916125561905026775027568730252003908123134457931735288053 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G004082P05AtanDown * q11EdgeS001G004082P05AtanP6) / (13 : Rat)) = N3.frac (55572106270571302047820660987519902415366649579693298248968562549817960643344145332916125561905026775027568730252003908123134457931735288053) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((7972375995386701446378007259723407644266148187020210843260347787881220747610111250770801396842805046435273978308890105954842776133263 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (55572106270571302047820660987519902415366649579693298248968562549817960643344145332916125561905026775027568730252003908123134457931735288053 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (125294145398485217844951513498587798534756808874538756445282403915037216901534514844472798827668795885151542186292863276576755912749318775000244064369345876829 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G004082P05AtanDown * q11EdgeS001G004082P05AtanH0) - ((q11EdgeS001G004082P05AtanDown * q11EdgeS001G004082P05AtanP6) / (13 : Rat))) = N3.frac (125294145398485217844951513498587798534756808874538756445282403915037216901534514844472798827668795885151542186292863276576755912749318775000244064369345876829) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((7972375995386701446378007259723407644266148187020210843260347787881220747610111250770801396842805046435273978308890105954842776133263 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (55572106270571302047820660987519902415366649579693298248968562549817960643344145332916125561905026775027568730252003908123134457931735288053 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (125294145398485223957883203261431023795029517501728022135613857681300024288076395324448469595524782505925353995845808529609316240469748668545034436860227562659 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G004082P05AtanDown * q11EdgeS001G004082P05AtanH0) + ((q11EdgeS001G004082P05AtanDown * q11EdgeS001G004082P05AtanP6) / (13 : Rat))) = N3.frac (125294145398485223957883203261431023795029517501728022135613857681300024288076395324448469595524782505925353995845808529609316240469748668545034436860227562659) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((28091464307 : Int) * 1099511627776 - (56182928613 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G004082P05AtanUp - q11EdgeS001G004082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((125294145398485223957883203261431023795029517501728022135613857681300024288076395324448469595524782505925353995845808529609316240469748668545034436860227562659 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (125294145400717274171359137706868865814331631410338269807619312054164321514208536117704602013910801369615750755225084785361121975839993971155725560854225038499 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G004082P05AtanDown * q11EdgeS001G004082P05AtanH0) + ((q11EdgeS001G004082P05AtanDown * q11EdgeS001G004082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G004082P05AtanUp - q11EdgeS001G004082P05AtanDown)) = N3.frac (125294145400717274171359137706868865814331631410338269807619312054164321514208536117704602013910801369615750755225084785361121975839993971155725560854225038499) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G004082P05AtanSeries.lo = N3.frac (125294145398485217844951513498587798534756808874538756445282403915037216901534514844472798827668795885151542186292863276576755912749318775000244064369345876829) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_05df3000e28c3e02
  have hBridge52 : q11EdgeS001G004082P05AtanSeries.hi = N3.frac (125294145400717274171359137706868865814331631410338269807619312054164321514208536117704602013910801369615750755225084785361121975839993971155725560854225038499) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fde751d584435d08
  have hInt53 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (125294145398485217844951513498587798534756808874538756445282403915037216901534514844472798827668795885151542186292863276576755912749318775000244064369345876829 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (125294145398485217844951513498587798534756808874538756445282403915037216901534514844472798827668795885151542186292863276576755912749318775000244064369345876829 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G004082P05AtanDown * q11EdgeS001G004082P05AtanH0) - ((q11EdgeS001G004082P05AtanDown * q11EdgeS001G004082P05AtanP6) / (13 : Rat))) = q11EdgeS001G004082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (125294145400717274171359137706868865814331631410338269807619312054164321514208536117704602013910801369615750755225084785361121975839993971155725560854225038499 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (125294145400717274171359137706868865814331631410338269807619312054164321514208536117704602013910801369615750755225084785361121975839993971155725560854225038499 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G004082P05AtanDown * q11EdgeS001G004082P05AtanH0) + ((q11EdgeS001G004082P05AtanDown * q11EdgeS001G004082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G004082P05AtanUp - q11EdgeS001G004082P05AtanDown)) = q11EdgeS001G004082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9ea2b68d1cc82fe2 : q11EdgeS001G004082P05AtanShifted.lo = N3.frac (125294145398485217844951513498587798534756808874538756445282403915037216901534514844472798827668795885151542186292863276576755912749318775000244064369345876829) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G004082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4c96cf647d259dc0 : q11EdgeS001G004082P05AtanShifted.hi = N3.frac (125294145400717274171359137706868865814331631410338269807619312054164321514208536117704602013910801369615750755225084785361121975839993971155725560854225038499) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G004082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P05AtanShifted_exact : atanS q11EdgeS001G004082P05AtanReduced = q11EdgeS001G004082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G004082P05AtanReduced q11EdgeS001G004082P05AtanRatio q11EdgeS001G004082P05AtanIndex q11EdgeS001G004082P05AtanSeries q11EdgeS001G004082P05AtanShifted
    q11EdgeS001G004082P05AtanIndex_exact q11EdgeS001G004082P05AtanRatio_exact q11EdgeS001G004082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P05AtanSeries.lo = N3.frac (125294145398485217844951513498587798534756808874538756445282403915037216901534514844472798827668795885151542186292863276576755912749318775000244064369345876829) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_05df3000e28c3e02
  have hBridge5 : q11EdgeS001G004082P05AtanSeries.hi = N3.frac (125294145400717274171359137706868865814331631410338269807619312054164321514208536117704602013910801369615750755225084785361121975839993971155725560854225038499) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fde751d584435d08
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (125294145398485217844951513498587798534756808874538756445282403915037216901534514844472798827668795885151542186292863276576755912749318775000244064369345876829 : Int) * 1) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (125294145398485217844951513498587798534756808874538756445282403915037216901534514844472798827668795885151542186292863276576755912749318775000244064369345876829 : Int) * 1 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G004082P05AtanSeries.lo) = N3.frac (125294145398485217844951513498587798534756808874538756445282403915037216901534514844472798827668795885151542186292863276576755912749318775000244064369345876829) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (125294145400717274171359137706868865814331631410338269807619312054164321514208536117704602013910801369615750755225084785361121975839993971155725560854225038499 : Int) * 1) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (125294145400717274171359137706868865814331631410338269807619312054164321514208536117704602013910801369615750755225084785361121975839993971155725560854225038499 : Int) * 1 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G004082P05AtanSeries.hi) = N3.frac (125294145400717274171359137706868865814331631410338269807619312054164321514208536117704602013910801369615750755225084785361121975839993971155725560854225038499) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G004082P05AtanShifted.lo = N3.frac (125294145398485217844951513498587798534756808874538756445282403915037216901534514844472798827668795885151542186292863276576755912749318775000244064369345876829) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ea2b68d1cc82fe2
  have hBridge17 : q11EdgeS001G004082P05AtanShifted.hi = N3.frac (125294145400717274171359137706868865814331631410338269807619312054164321514208536117704602013910801369615750755225084785361121975839993971155725560854225038499) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c96cf647d259dc0
  have hInt18 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (125294145398485217844951513498587798534756808874538756445282403915037216901534514844472798827668795885151542186292863276576755912749318775000244064369345876829 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (125294145398485217844951513498587798534756808874538756445282403915037216901534514844472798827668795885151542186292863276576755912749318775000244064369345876829 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G004082P05AtanSeries.lo) = q11EdgeS001G004082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (125294145400717274171359137706868865814331631410338269807619312054164321514208536117704602013910801369615750755225084785361121975839993971155725560854225038499 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (125294145400717274171359137706868865814331631410338269807619312054164321514208536117704602013910801369615750755225084785361121975839993971155725560854225038499 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G004082P05AtanSeries.hi) = q11EdgeS001G004082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G004082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_4bb08cd9308a2d8c : q11EdgeS001G004082P05AtanPositive.lo = N3.frac (71138372016294192364295393275849218815827589684187730827258087567017058658681185109408492428999761644526631218258106208003590421471102516705098753952954385931999397862312489) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G004082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e5d346316def50a3 : q11EdgeS001G004082P05AtanPositive.hi = N3.frac (71138372016336765460354781437046204673697786412210449328124138740000862656330695010579718198549423579906294379089835553817461485079328286318304416680965949471217844127921623) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G004082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P05AtanPositive_exact : atanP q11EdgeS001G004082P05AtanMagnitude = q11EdgeS001G004082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G004082P05AtanMagnitude q11EdgeS001G004082P05AtanReduced q11EdgeS001G004082P05AtanShifted q11EdgeS001G004082P05AtanPositive
    q11EdgeS001G004082P05AtanReduced_exact q11EdgeS001G004082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P05AtanMagnitude = N3.frac (239094497740624855493) (12217268793750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12217268793750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12217268793749999999 rfl
  have hInt7 : (1 : Int) * 12217268793750000000 < (239094497740624855493 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 226877228946874855492 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G004082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G004082P05AtanShifted.lo = N3.frac (125294145398485217844951513498587798534756808874538756445282403915037216901534514844472798827668795885151542186292863276576755912749318775000244064369345876829) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ea2b68d1cc82fe2
  have hBridge24 : q11EdgeS001G004082P05AtanShifted.hi = N3.frac (125294145400717274171359137706868865814331631410338269807619312054164321514208536117704602013910801369615750755225084785361121975839993971155725560854225038499) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c96cf647d259dc0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 520 : Nat) : Int) - (125294145400717274171359137706868865814331631410338269807619312054164321514208536117704602013910801369615750755225084785361121975839993971155725560854225038499 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (71138372016294192364295393275849218815827589684187730827258087567017058658681185109408492428999761644526631218258106208003590421471102516705098753952954385931999397862312489 : Int) * 100000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G004082P05AtanShifted.hi) = N3.frac (71138372016294192364295393275849218815827589684187730827258087567017058658681185109408492428999761644526631218258106208003590421471102516705098753952954385931999397862312489) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 520 : Nat) : Int) - (125294145398485217844951513498587798534756808874538756445282403915037216901534514844472798827668795885151542186292863276576755912749318775000244064369345876829 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (71138372016336765460354781437046204673697786412210449328124138740000862656330695010579718198549423579906294379089835553817461485079328286318304416680965949471217844127921623 : Int) * 200000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G004082P05AtanShifted.lo) = N3.frac (71138372016336765460354781437046204673697786412210449328124138740000862656330695010579718198549423579906294379089835553817461485079328286318304416680965949471217844127921623) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G004082P05AtanPositive.lo = N3.frac (71138372016294192364295393275849218815827589684187730827258087567017058658681185109408492428999761644526631218258106208003590421471102516705098753952954385931999397862312489) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4bb08cd9308a2d8c
  have hBridge46 : q11EdgeS001G004082P05AtanPositive.hi = N3.frac (71138372016336765460354781437046204673697786412210449328124138740000862656330695010579718198549423579906294379089835553817461485079328286318304416680965949471217844127921623) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e5d346316def50a3
  have hInt47 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (71138372016294192364295393275849218815827589684187730827258087567017058658681185109408492428999761644526631218258106208003590421471102516705098753952954385931999397862312489 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (71138372016294192364295393275849218815827589684187730827258087567017058658681185109408492428999761644526631218258106208003590421471102516705098753952954385931999397862312489 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G004082P05AtanShifted.hi) = q11EdgeS001G004082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (71138372016336765460354781437046204673697786412210449328124138740000862656330695010579718198549423579906294379089835553817461485079328286318304416680965949471217844127921623 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (71138372016336765460354781437046204673697786412210449328124138740000862656330695010579718198549423579906294379089835553817461485079328286318304416680965949471217844127921623 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G004082P05AtanShifted.lo) = q11EdgeS001G004082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G004082P05AtanValue_exact : atanI q11EdgeS001G004082P05AtanArgument = q11EdgeS001G004082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G004082P05AtanArgument q11EdgeS001G004082P05AtanMagnitude q11EdgeS001G004082P05AtanPositive q11EdgeS001G004082P05AtanValue
    q11EdgeS001G004082P05AtanMagnitude_exact q11EdgeS001G004082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P05AtanArgument = N3.frac (239094497740624855493) (12217268793750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12217268793750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12217268793749999999 rfl
  have hInt7 : (0 : Int) * 12217268793750000000 ≤ (239094497740624855493 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 239094497740624855493 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G004082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G004082P05AtanPositive.lo = N3.frac (71138372016294192364295393275849218815827589684187730827258087567017058658681185109408492428999761644526631218258106208003590421471102516705098753952954385931999397862312489) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4bb08cd9308a2d8c
  have hBridge10 : q11EdgeS001G004082P05AtanPositive.hi = N3.frac (71138372016336765460354781437046204673697786412210449328124138740000862656330695010579718198549423579906294379089835553817461485079328286318304416680965949471217844127921623) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e5d346316def50a3
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1670974719228 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) ≤ (71138372016294192364295393275849218815827589684187730827258087567017058658681185109408492428999761644526631218258106208003590421471102516705098753952954385931999397862312489 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 44835657036351117748300488468160129196085909696858121346603361323619276027634063733327121819382595958129610853091709211663785177678933438789141557550462389843059503964094464 rfl
  have hInt13 : (71138372016294192364295393275849218815827589684187730827258087567017058658681185109408492428999761644526631218258106208003590421471102516705098753952954385931999397862312489 : Int) * 1099511627776 < ((1670974719228 : Int)+1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1973828656563710992888124196474538680612071561557705143007705240155437260952782401503640500877833489128068729932399803768021590927227681873456386977614410156940496035905535 rfl
  have hBridge14 : (rdn q11EdgeS001G004082P05AtanPositive.lo) = N3.frac (1670974719228) 1099511627776 := root129_rdn_cert (1670974719228 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1670974719230 : Int)-1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) < (71138372016336765460354781437046204673697786412210449328124138740000862656330695010579718198549423579906294379089835553817461485079328286318304416680965949471217844127921623 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 44835785491158177291433276975237246264996301234304685801728783099993272104450552369243408538922133043547950314944584863896730299798888449663390591779311058188546876477800447 rfl
  have hInt17 : (71138372016336765460354781437046204673697786412210449328124138740000862656330695010579718198549423579906294379089835553817461485079328286318304416680965949471217844127921623 : Int) * 1099511627776 ≤ (1670974719230 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1973700201756651449755335689397421611701680024111140687882283463781441184136293765587353781338296403709729268079524151535076468807272670999207352748765741811453123522199552 rfl
  have hBridge18 : (rup q11EdgeS001G004082P05AtanPositive.hi) = N3.frac (1670974719230) 1099511627776 := root129_rup_cert (1670974719230 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G004082P05AtanValue.lo = N3.frac (417743679807) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G004082P05AtanValue.hi = N3.frac (835487359615) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1670974719228 : Int) * 274877906944 = (417743679807 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G004082P05AtanPositive.lo) = q11EdgeS001G004082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1670974719230 : Int) * 549755813888 = (835487359615 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G004082P05AtanPositive.hi) = q11EdgeS001G004082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G004082P05 : EV := ⟨⟨((-834888187145 : Rat) / 1099511627776), ((-417444093571 : Rat) / 549755813888)⟩, ⟨((116971605585 : Rat) / 274877906944), ((467886422341 : Rat) / 1099511627776)⟩, ⟨((417743679807 : Rat) / 274877906944), ((835487359615 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G004082P05AtU_exact : edge q11EdgeS001G004082P05U q11EdgeS001G004082Y = q11EdgeS001G004082P05 := by
  refine q11Edge082_exact q11EdgeS001G004082P05U q11EdgeS001G004082Y q11EdgeS001G004082P05LogArgument q11EdgeS001G004082P05AtanArgument q11EdgeS001G004082P05LogValue q11EdgeS001G004082P05AtanValue q11EdgeS001G004082P05
    q11EdgeS001G004082P05LogArgument_exact q11EdgeS001G004082P05AtanArgument_exact q11EdgeS001G004082P05LogValue_exact q11EdgeS001G004082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P05U = N3.frac (239094497740624855493) (156432161782457222500) := rfl
  have hBridge5 : q11EdgeS001G004082Y = N3.frac (4886907517500000) (62572864712982889) := rfl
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
  have hInt17 : 0 < (156432161782457222500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156432161782457222499 rfl
  have hInt18 : (0 : Int) * 156432161782457222500 ≤ (239094497740624855493 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 239094497740624855493 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G004082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62572864712982889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62572864712982888 rfl
  have hInt22 : (0 : Int) * 62572864712982889 ≤ (4886907517500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4886907517500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G004082P05LogValue.lo = N3.frac (116971605585) (137438953472) := rfl
  have hBridge25 : q11EdgeS001G004082P05LogValue.hi = N3.frac (467886422341) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (116971605585 : Int) * (274877906944 : Int) = (116971605585 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P05LogValue.lo) = N3.frac (116971605585) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (467886422341 : Int) * (1099511627776 : Int) = (467886422341 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P05LogValue.hi) = N3.frac (467886422341) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G004082P05AtanValue.lo = N3.frac (417743679807) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G004082P05AtanValue.hi = N3.frac (835487359615) (549755813888) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((116971605585 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-157906301359 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P05LogValue.lo) - (1 : Rat)) = N3.frac (-157906301359) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (156432161782457222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (42999745209487029578015703040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (239094497740624855493 : Int) * (-157906301359 : Int) * (42999745209487029578015703040000 : Int) = (-37754527813509853048443484514987 : Int) * 156432161782457222500 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS001G004082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P05LogValue.lo) - (1 : Rat))) = N3.frac (-37754527813509853048443484514987) (42999745209487029578015703040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (537496815118587869725196288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4886907517500000 : Int) * (417743679807 : Int) * (537496815118587869725196288 : Int) = (63796085288654414035078125 : Int) * 62572864712982889 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G004082Y * q11EdgeS001G004082P05AtanValue.lo) = N3.frac (63796085288654414035078125) (537496815118587869725196288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (42999745209487029578015703040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (537496815118587869725196288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (42999745209487029578015703040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-37754527813509853048443484514987 : Int) * 537496815118587869725196288 + (63796085288654414035078125 : Int) * 42999745209487029578015703040000) * (42999745209487029578015703040000 : Int) = (-32650840990417499925637234514987 : Int) * 42999745209487029578015703040000 * 537496815118587869725196288 := rfl
  have hBridge57 : ((q11EdgeS001G004082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082P05AtanValue.lo)) = N3.frac (-32650840990417499925637234514987) (42999745209487029578015703040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((467886422341 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-631625205435 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P05LogValue.hi) - (1 : Rat)) = N3.frac (-631625205435) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (156432161782457222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (34399796167589623662412562432000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (239094497740624855493 : Int) * (-631625205435 : Int) * (34399796167589623662412562432000 : Int) = (-30203622250760063539206662640891 : Int) * 156432161782457222500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G004082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P05LogValue.hi) - (1 : Rat))) = N3.frac (-30203622250760063539206662640891) (34399796167589623662412562432000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1074993630237175739450392576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4886907517500000 : Int) * (835487359615 : Int) * (1074993630237175739450392576 : Int) = (127592170577461543930078125 : Int) * 62572864712982889 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G004082Y * q11EdgeS001G004082P05AtanValue.hi) = N3.frac (127592170577461543930078125) (1074993630237175739450392576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (34399796167589623662412562432000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1074993630237175739450392576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (34399796167589623662412562432000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-30203622250760063539206662640891 : Int) * 1074993630237175739450392576 + (127592170577461543930078125 : Int) * 34399796167589623662412562432000) * (34399796167589623662412562432000 : Int) = (-26120672792281294133444162640891 : Int) * 34399796167589623662412562432000 * 1074993630237175739450392576 := rfl
  have hBridge77 : ((q11EdgeS001G004082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082P05AtanValue.hi)) = N3.frac (-26120672792281294133444162640891) (34399796167589623662412562432000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (42999745209487029578015703040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-834888187145 : Int) * 42999745209487029578015703040000 ≤ (-32650840990417499925637234514987 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16235018706769981759859183321088 rfl
  have hInt80 : (-32650840990417499925637234514987 : Int) * 1099511627776 < ((-834888187145 : Int)+1) * 42999745209487029578015703040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26764726502717047818156519718911 rfl
  have hBridge81 : (rdn ((q11EdgeS001G004082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082P05AtanValue.lo))) = N3.frac (-834888187145) 1099511627776 := root129_rdn_cert (-834888187145 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (34399796167589623662412562432000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-834888187142 : Int)-1) * 34399796167589623662412562432000 < (-26120672792281294133444162640891 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2139070350209852110436862787583 rfl
  have hInt84 : (-26120672792281294133444162640891 : Int) * 1099511627776 ≤ (-834888187142 : Int) * 34399796167589623662412562432000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32260725817379771551975699644416 rfl
  have hBridge85 : (rup ((q11EdgeS001G004082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082P05AtanValue.hi))) = N3.frac (-834888187142) 1099511627776 := root129_rup_cert (-834888187142 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G004082P05.g.lo = N3.frac (-834888187145) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-834888187145 : Int) * 1099511627776 = (-834888187145 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G004082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082P05AtanValue.lo))) = q11EdgeS001G004082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G004082P05.g.hi = N3.frac (-417444093571) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-834888187142 : Int) * 549755813888 = (-417444093571 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G004082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082P05AtanValue.hi))) = q11EdgeS001G004082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G004082P05.l.lo = N3.frac (116971605585) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (116971605585 : Int) * 274877906944 = (116971605585 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P05LogValue.lo) = q11EdgeS001G004082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G004082P05.l.hi = N3.frac (467886422341) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (467886422341 : Int) * 1099511627776 = (467886422341 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P05LogValue.hi) = q11EdgeS001G004082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G004082P05.a.lo = N3.frac (417743679807) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (417743679807 : Int) * 274877906944 = (417743679807 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G004082P05AtanValue.lo = q11EdgeS001G004082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G004082P05.a.hi = N3.frac (835487359615) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (835487359615 : Int) * 549755813888 = (835487359615 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G004082P05AtanValue.hi = q11EdgeS001G004082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G004082P05_exact : edge (q11EdgeS001G004082X - pinnedEdge 5) q11EdgeS001G004082Y = q11EdgeS001G004082P05 := by
  rw [q11EdgeS001G004082P05U_exact]
  exact q11EdgeS001G004082P05AtU_exact

end Li2Lean.P0.Q11Data
end
