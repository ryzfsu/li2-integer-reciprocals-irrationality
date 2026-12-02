/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G014.Coordinates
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
def q11EdgeS001G014082P04U : Rat := ((20685315337108534211 : Rat) / 12521866988326445000)
def q11EdgeS001G014082P04LogArgument : Rat := ((429315679014151430134036767888957392521 : Rat) / 156797152873339593881901886338025000000)
def q11EdgeS001G014082P04AtanArgument : Rat := ((20685315337108534211 : Rat) / 1197250357500000000)
theorem q11EdgeS001G014082P04U_exact : q11EdgeS001G014082X - pinnedEdge 4 = q11EdgeS001G014082P04U := by
  have hBridge1 : q11EdgeS001G014082X = N3.frac (30076715578353367961) (12521866988326445000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((30076715578353367961 : Int) * 32 - (24 : Int) * 12521866988326445000) * (12521866988326445000 : Int) = (20685315337108534211 : Int) * 12521866988326445000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G014082X - pinnedEdge 4) = N3.frac (20685315337108534211) (12521866988326445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G014082P04U = N3.frac (20685315337108534211) (12521866988326445000) := rfl
  have hInt9 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (20685315337108534211 : Int) * 12521866988326445000 = (20685315337108534211 : Int) * 12521866988326445000 := rfl
  have hBridge12 : (q11EdgeS001G014082X - pinnedEdge 4) = q11EdgeS001G014082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G014082P04LogArgument_exact : q11EdgeS001G014082P04U ^ 2 + q11EdgeS001G014082Y ^ 2 = q11EdgeS001G014082P04LogArgument := by
  have hBridge1 : q11EdgeS001G014082P04U = N3.frac (20685315337108534211) (12521866988326445000) := rfl
  have hInt2 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20685315337108534211 : Int) * (20685315337108534211 : Int) * (156797152873339593881901886338025000000 : Int) = (427882270595617552327786767888957392521 : Int) * 12521866988326445000 * 12521866988326445000 := rfl
  have hBridge6 : (q11EdgeS001G014082P04U * q11EdgeS001G014082P04U) = N3.frac (427882270595617552327786767888957392521) (156797152873339593881901886338025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P04U ^ 2) = (q11EdgeS001G014082P04U * q11EdgeS001G014082P04U) := pow_two q11EdgeS001G014082P04U
  have hBridge8 : (q11EdgeS001G014082P04U ^ 2) = N3.frac (427882270595617552327786767888957392521) (156797152873339593881901886338025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082Y = N3.frac (239450071500000) (2504373397665289) := rfl
  have hInt10 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6271886114933583755276075453521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (239450071500000 : Int) * (239450071500000 : Int) * (6271886114933583755276075453521 : Int) = (57336336741355112250000000000 : Int) * 2504373397665289 * 2504373397665289 := rfl
  have hBridge14 : (q11EdgeS001G014082Y * q11EdgeS001G014082Y) = N3.frac (57336336741355112250000000000) (6271886114933583755276075453521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G014082Y ^ 2) = (q11EdgeS001G014082Y * q11EdgeS001G014082Y) := pow_two q11EdgeS001G014082Y
  have hBridge16 : (q11EdgeS001G014082Y ^ 2) = N3.frac (57336336741355112250000000000) (6271886114933583755276075453521) := hBridge15.trans hBridge14
  have hInt17 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6271886114933583755276075453521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((427882270595617552327786767888957392521 : Int) * 6271886114933583755276075453521 + (57336336741355112250000000000 : Int) * 156797152873339593881901886338025000000) * (156797152873339593881901886338025000000 : Int) = (429315679014151430134036767888957392521 : Int) * 156797152873339593881901886338025000000 * 6271886114933583755276075453521 := rfl
  have hBridge21 : ((q11EdgeS001G014082P04U ^ 2) + (q11EdgeS001G014082Y ^ 2)) = N3.frac (429315679014151430134036767888957392521) (156797152873339593881901886338025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G014082P04LogArgument = N3.frac (429315679014151430134036767888957392521) (156797152873339593881901886338025000000) := rfl
  have hInt23 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (429315679014151430134036767888957392521 : Int) * 156797152873339593881901886338025000000 = (429315679014151430134036767888957392521 : Int) * 156797152873339593881901886338025000000 := rfl
  have hBridge26 : ((q11EdgeS001G014082P04U ^ 2) + (q11EdgeS001G014082Y ^ 2)) = q11EdgeS001G014082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G014082P04AtanArgument_exact : q11EdgeS001G014082P04U / q11EdgeS001G014082Y = q11EdgeS001G014082P04AtanArgument := by
  have hBridge1 : q11EdgeS001G014082P04U = N3.frac (20685315337108534211) (12521866988326445000) := rfl
  have hBridge2 : q11EdgeS001G014082Y = N3.frac (239450071500000) (2504373397665289) := rfl
  have hInt3 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1197250357500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (239450071500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (20685315337108534211 : Int) * 2504373397665289 * (1197250357500000000 : Int) = (20685315337108534211 : Int) * 12521866988326445000 * (239450071500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G014082P04U / q11EdgeS001G014082Y) = N3.frac (20685315337108534211) (1197250357500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G014082P04AtanArgument = N3.frac (20685315337108534211) (1197250357500000000) := rfl
  have hInt10 : (1197250357500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1197250357500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20685315337108534211 : Int) * 1197250357500000000 = (20685315337108534211 : Int) * 1197250357500000000 := rfl
  have hBridge13 : (q11EdgeS001G014082P04U / q11EdgeS001G014082Y) = q11EdgeS001G014082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G014082P04LogK : Int := 2
def q11EdgeS001G014082P04LogDown : Rat := ((376312302561 : Rat) / 549755813888)
def q11EdgeS001G014082P04LogUp : Rat := ((752624605123 : Rat) / 1099511627776)
def q11EdgeS001G014082P04LogY : Rat := ((-173443511327 : Rat) / 926068116449)
theorem q11EdgeS001G014082P04LogK_exact : logRed q11EdgeS001G014082P04LogArgument = q11EdgeS001G014082P04LogK := by
  have hBridge1 : q11EdgeS001G014082P04LogArgument = N3.frac (429315679014151430134036767888957392521) (156797152873339593881901886338025000000) := rfl
  have hInt2 : (156797152873339593881901886338025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (74845344104941039014509852557664509881 : Int) * 429315679014151430134036767888957392521 + (-204928974389075579700891904496003171648 : Int) * 156797152873339593881901886338025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G014082P04LogArgument.num = (429315679014151430134036767888957392521 : Int) ∧ q11EdgeS001G014082P04LogArgument.den = (156797152873339593881901886338025000000 : Nat) := N3.canonical hInt2 (74845344104941039014509852557664509881) (-204928974389075579700891904496003171648) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 128 ≤ 429315679014151430134036767888957392521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (429315679014151430134036767888957392521 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 429315679014151430134036767888957392521 = 128 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 156797152873339593881901886338025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (156797152873339593881901886338025000000 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 156797152873339593881901886338025000000 = 126 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (627188611493358375527607545352100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (429315679014151430134036767888957392521 : Int) * 1 * (627188611493358375527607545352100000000 : Int) = (429315679014151430134036767888957392521 : Int) * 156797152873339593881901886338025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G014082P04LogArgument / pow2z (2 : Int)) = N3.frac (429315679014151430134036767888957392521) (627188611493358375527607545352100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (627188611493358375527607545352100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 627188611493358375527607545352099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (429315679014151430134036767888957392521 : Int) * 3 ≤ (4 : Int) * 627188611493358375527607545352100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1220807408930979211708319877741527822437 rfl
  have hBridge42 : (q11EdgeS001G014082P04LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (627188611493358375527607545352100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 627188611493358375527607545352099999999 rfl
  have hInt45 : (2 : Int) * 627188611493358375527607545352100000000 ≤ (429315679014151430134036767888957392521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33569814055737539346895212962672177563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G014082P04LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (128 : Int) - 126 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G014082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G014082P04LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 429315679014151430134036767888957392521 : Int) - (Nat.log2 156797152873339593881901886338025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G014082P04LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G014082P04LogDown_exact : rdn (q11EdgeS001G014082P04LogArgument / pow2z q11EdgeS001G014082P04LogK) = q11EdgeS001G014082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G014082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G014082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G014082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P04LogArgument = N3.frac (429315679014151430134036767888957392521) (156797152873339593881901886338025000000) := rfl
  have hInt10 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (627188611493358375527607545352100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (429315679014151430134036767888957392521 : Int) * 1 * (627188611493358375527607545352100000000 : Int) = (429315679014151430134036767888957392521 : Int) * 156797152873339593881901886338025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P04LogArgument / pow2z q11EdgeS001G014082P04LogK) = N3.frac (429315679014151430134036767888957392521) (627188611493358375527607545352100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (627188611493358375527607545352100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (752624605122 : Int) * 627188611493358375527607545352100000000 ≤ (429315679014151430134036767888957392521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 404043778936087293409460912817078263296 rfl
  have hInt18 : (429315679014151430134036767888957392521 : Int) * 1099511627776 < ((752624605122 : Int)+1) * 627188611493358375527607545352100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223144832557271082118146632535021736703 rfl
  have hBridge19 : (rdn (q11EdgeS001G014082P04LogArgument / pow2z q11EdgeS001G014082P04LogK)) = N3.frac (752624605122) 1099511627776 := root129_rdn_cert (752624605122 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G014082P04LogDown = N3.frac (376312302561) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (752624605122 : Int) * 549755813888 = (376312302561 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G014082P04LogArgument / pow2z q11EdgeS001G014082P04LogK)) = q11EdgeS001G014082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G014082P04LogUp_exact : rup (q11EdgeS001G014082P04LogArgument / pow2z q11EdgeS001G014082P04LogK) = q11EdgeS001G014082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G014082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G014082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G014082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P04LogArgument = N3.frac (429315679014151430134036767888957392521) (156797152873339593881901886338025000000) := rfl
  have hInt10 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (627188611493358375527607545352100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (429315679014151430134036767888957392521 : Int) * 1 * (627188611493358375527607545352100000000 : Int) = (429315679014151430134036767888957392521 : Int) * 156797152873339593881901886338025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P04LogArgument / pow2z q11EdgeS001G014082P04LogK) = N3.frac (429315679014151430134036767888957392521) (627188611493358375527607545352100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (627188611493358375527607545352100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((752624605123 : Int)-1) * 627188611493358375527607545352100000000 < (429315679014151430134036767888957392521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 404043778936087293409460912817078263295 rfl
  have hInt18 : (429315679014151430134036767888957392521 : Int) * 1099511627776 ≤ (752624605123 : Int) * 627188611493358375527607545352100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 223144832557271082118146632535021736704 rfl
  have hBridge19 : (rup (q11EdgeS001G014082P04LogArgument / pow2z q11EdgeS001G014082P04LogK)) = N3.frac (752624605123) 1099511627776 := root129_rup_cert (752624605123 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G014082P04LogUp = N3.frac (752624605123) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (752624605123 : Int) * 1099511627776 = (752624605123 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G014082P04LogArgument / pow2z q11EdgeS001G014082P04LogK)) = q11EdgeS001G014082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G014082P04LogY_exact : logCoordinate q11EdgeS001G014082P04LogDown = q11EdgeS001G014082P04LogY := by
  have hBridge1 : q11EdgeS001G014082P04LogDown = N3.frac (376312302561) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((376312302561 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-173443511327 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G014082P04LogDown - (1 : Rat)) = N3.frac (-173443511327) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((376312302561 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (926068116449 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G014082P04LogDown + (1 : Rat)) = N3.frac (926068116449) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (926068116449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (926068116449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-173443511327 : Int) * 549755813888 * (926068116449 : Int) = (-173443511327 : Int) * 549755813888 * (926068116449 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G014082P04LogDown - (1 : Rat)) / (q11EdgeS001G014082P04LogDown + (1 : Rat))) = N3.frac (-173443511327) (926068116449) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G014082P04LogDown = ((q11EdgeS001G014082P04LogDown - (1 : Rat)) / (q11EdgeS001G014082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G014082P04LogDown = N3.frac (-173443511327) (926068116449) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G014082P04LogY = N3.frac (-173443511327) (926068116449) := rfl
  have hInt23 : (926068116449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (926068116449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-173443511327 : Int) * 926068116449 = (-173443511327 : Int) * 926068116449 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G014082P04LogDown = q11EdgeS001G014082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G014082P04LogH0 : Rat := ((232376077590424241373816000713016387460354029189844892579092235563590319799946792263388542913293317785914538265936103200564 : Rat) / 229633116795038440448793373776687033902800005527879891467594103783030219034744623508648888490049243669732541978109106760495)
def q11EdgeS001G014082P04LogH1 : Rat := ((91180818429947152406577594573916945429457745276326074439421202241315874489508698740251607130894661 : Rat) / 267761823016918665123742627938718212956135040738483588330150807182783870814553563375784559887008495)
def q11EdgeS001G014082P04LogH2 : Rat := ((64052778609926742232213330876095370367423524220339228685176799257299217824 : Rat) / 312221489940133842873966378801362527994248690821277114317296084782686456495)
def q11EdgeS001G014082P04LogH3 : Rat := ((10693742307966286260918439882144158472575744051545 : Rat) / 72812664391127657521700205576698946333670637020899)
def q11EdgeS001G014082P04LogH4 : Rat := ((9704367583930337463773972 : Rat) / 84902613474036463812590499)
def q11EdgeS001G014082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G014082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G014082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G014082P04LogP1 : Rat := ((30082651621439177300929 : Rat) / 857602156303398624369601)
def q11EdgeS001G014082P04LogP2 : Rat := ((904965928576877163128589250013469281424263041 : Rat) / 735481458496238964865658642188878245794652899201)
def q11EdgeS001G014082P04LogP3 : Rat := ((27223774758650404508453235935943258214847711574980400420279309665089 : Rat) / 630750484727543116917103795558308137362118567315711342055143605621588801)
def q11EdgeS001G014082P04LogP4 : Rat := ((818963331885009538878129569277815454023873666159715530508616620031904497414286169958567681 : Rat) / 540932975791754879037863894825693359507343516643401188545759206429866405685966794698554666438401)
def q11EdgeS001G014082P04LogP5 : Rat := ((24636588603829813295989706343763222702233510426854348777787214590389530502620308730303890011320477618900350675649 : Rat) / 463905286454623112017764391468054613945050516217939174682008290470768119262110350522523007050604532666126347430523448001)
def q11EdgeS001G014082P04LogP6 : Rat := ((741133912109730890243860230217317451275350153941952028160162591366691039688971977482077072621931231797827865106176643763772129345377921 : Rat) / 397846173984030602781982600826734378797505834916181593683867969876488483842319271491510000738288057328813123232798240312711204015907847528617601)
theorem q11EdgeS001G014082P04LogH6_exact : hsum (q11EdgeS001G014082P04LogY ^ 2) 6 0 = q11EdgeS001G014082P04LogH6 := by
  have hBridge1 : q11EdgeS001G014082P04LogY = N3.frac (-173443511327) (926068116449) := rfl
  have hInt2 : (926068116449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926068116449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (857602156303398624369601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173443511327 : Int) * (-173443511327 : Int) * (857602156303398624369601 : Int) = (30082651621439177300929 : Int) * 926068116449 * 926068116449 := rfl
  have hBridge6 : (q11EdgeS001G014082P04LogY * q11EdgeS001G014082P04LogY) = N3.frac (30082651621439177300929) (857602156303398624369601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P04LogY ^ 2) = (q11EdgeS001G014082P04LogY * q11EdgeS001G014082P04LogY) := pow_two q11EdgeS001G014082P04LogY
  have hBridge8 : (q11EdgeS001G014082P04LogY ^ 2) = N3.frac (30082651621439177300929) (857602156303398624369601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G014082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G014082P04LogH5_exact : hsum (q11EdgeS001G014082P04LogY ^ 2) 5 1 = q11EdgeS001G014082P04LogH5 := by
  have hBridge1 : q11EdgeS001G014082P04LogY = N3.frac (-173443511327) (926068116449) := rfl
  have hInt2 : (926068116449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926068116449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (857602156303398624369601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173443511327 : Int) * (-173443511327 : Int) * (857602156303398624369601 : Int) = (30082651621439177300929 : Int) * 926068116449 * 926068116449 := rfl
  have hBridge6 : (q11EdgeS001G014082P04LogY * q11EdgeS001G014082P04LogY) = N3.frac (30082651621439177300929) (857602156303398624369601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P04LogY ^ 2) = (q11EdgeS001G014082P04LogY * q11EdgeS001G014082P04LogY) := pow_two q11EdgeS001G014082P04LogY
  have hBridge8 : (q11EdgeS001G014082P04LogY ^ 2) = N3.frac (30082651621439177300929) (857602156303398624369601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (857602156303398624369601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30082651621439177300929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 857602156303398624369601 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G014082P04LogY ^ 2) * q11EdgeS001G014082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G014082P04LogY ^ 2) * q11EdgeS001G014082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G014082P04LogY ^ 2) * q11EdgeS001G014082P04LogH6)) = q11EdgeS001G014082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082P04LogY ^ 2) 5 0 q11EdgeS001G014082P04LogH6 q11EdgeS001G014082P04LogH5 q11EdgeS001G014082P04LogH6_exact hBridge32
theorem q11EdgeS001G014082P04LogH4_exact : hsum (q11EdgeS001G014082P04LogY ^ 2) 4 2 = q11EdgeS001G014082P04LogH4 := by
  have hBridge1 : q11EdgeS001G014082P04LogY = N3.frac (-173443511327) (926068116449) := rfl
  have hInt2 : (926068116449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926068116449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (857602156303398624369601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173443511327 : Int) * (-173443511327 : Int) * (857602156303398624369601 : Int) = (30082651621439177300929 : Int) * 926068116449 * 926068116449 := rfl
  have hBridge6 : (q11EdgeS001G014082P04LogY * q11EdgeS001G014082P04LogY) = N3.frac (30082651621439177300929) (857602156303398624369601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P04LogY ^ 2) = (q11EdgeS001G014082P04LogY * q11EdgeS001G014082P04LogY) := pow_two q11EdgeS001G014082P04LogY
  have hBridge8 : (q11EdgeS001G014082P04LogY ^ 2) = N3.frac (30082651621439177300929) (857602156303398624369601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P04LogH4 = N3.frac (9704367583930337463773972) (84902613474036463812590499) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (857602156303398624369601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9433623719337384868065611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30082651621439177300929 : Int) * (1 : Int) * (9433623719337384868065611 : Int) = (30082651621439177300929 : Int) * 857602156303398624369601 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G014082P04LogY ^ 2) * q11EdgeS001G014082P04LogH5) = N3.frac (30082651621439177300929) (9433623719337384868065611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9433623719337384868065611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (84902613474036463812590499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9433623719337384868065611 + (30082651621439177300929 : Int) * 9) * (84902613474036463812590499 : Int) = (9704367583930337463773972 : Int) * 9 * 9433623719337384868065611 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G014082P04LogY ^ 2) * q11EdgeS001G014082P04LogH5)) = N3.frac (9704367583930337463773972) (84902613474036463812590499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (84902613474036463812590499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (84902613474036463812590499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9704367583930337463773972 : Int) * 84902613474036463812590499 = (9704367583930337463773972 : Int) * 84902613474036463812590499 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G014082P04LogY ^ 2) * q11EdgeS001G014082P04LogH5)) = q11EdgeS001G014082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082P04LogY ^ 2) 4 1 q11EdgeS001G014082P04LogH5 q11EdgeS001G014082P04LogH4 q11EdgeS001G014082P04LogH5_exact hBridge32
theorem q11EdgeS001G014082P04LogH3_exact : hsum (q11EdgeS001G014082P04LogY ^ 2) 3 3 = q11EdgeS001G014082P04LogH3 := by
  have hBridge1 : q11EdgeS001G014082P04LogY = N3.frac (-173443511327) (926068116449) := rfl
  have hInt2 : (926068116449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926068116449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (857602156303398624369601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173443511327 : Int) * (-173443511327 : Int) * (857602156303398624369601 : Int) = (30082651621439177300929 : Int) * 926068116449 * 926068116449 := rfl
  have hBridge6 : (q11EdgeS001G014082P04LogY * q11EdgeS001G014082P04LogY) = N3.frac (30082651621439177300929) (857602156303398624369601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P04LogY ^ 2) = (q11EdgeS001G014082P04LogY * q11EdgeS001G014082P04LogY) := pow_two q11EdgeS001G014082P04LogY
  have hBridge8 : (q11EdgeS001G014082P04LogY ^ 2) = N3.frac (30082651621439177300929) (857602156303398624369601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P04LogH3 = N3.frac (10693742307966286260918439882144158472575744051545) (72812664391127657521700205576698946333670637020899) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082P04LogH4 = N3.frac (9704367583930337463773972) (84902613474036463812590499) := rfl
  have hInt19 : (857602156303398624369601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (84902613474036463812590499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72812664391127657521700205576698946333670637020899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30082651621439177300929 : Int) * (9704367583930337463773972 : Int) * (72812664391127657521700205576698946333670637020899 : Int) = (291933109233763757818410514044308996337081619988 : Int) * 857602156303398624369601 * 84902613474036463812590499 := rfl
  have hBridge23 : ((q11EdgeS001G014082P04LogY ^ 2) * q11EdgeS001G014082P04LogH4) = N3.frac (291933109233763757818410514044308996337081619988) (72812664391127657521700205576698946333670637020899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72812664391127657521700205576698946333670637020899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (72812664391127657521700205576698946333670637020899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 72812664391127657521700205576698946333670637020899 + (291933109233763757818410514044308996337081619988 : Int) * 7) * (72812664391127657521700205576698946333670637020899 : Int) = (10693742307966286260918439882144158472575744051545 : Int) * 7 * 72812664391127657521700205576698946333670637020899 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G014082P04LogY ^ 2) * q11EdgeS001G014082P04LogH4)) = N3.frac (10693742307966286260918439882144158472575744051545) (72812664391127657521700205576698946333670637020899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (72812664391127657521700205576698946333670637020899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (72812664391127657521700205576698946333670637020899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10693742307966286260918439882144158472575744051545 : Int) * 72812664391127657521700205576698946333670637020899 = (10693742307966286260918439882144158472575744051545 : Int) * 72812664391127657521700205576698946333670637020899 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G014082P04LogY ^ 2) * q11EdgeS001G014082P04LogH4)) = q11EdgeS001G014082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082P04LogY ^ 2) 3 2 q11EdgeS001G014082P04LogH4 q11EdgeS001G014082P04LogH3 q11EdgeS001G014082P04LogH4_exact hBridge32
theorem q11EdgeS001G014082P04LogH2_exact : hsum (q11EdgeS001G014082P04LogY ^ 2) 2 4 = q11EdgeS001G014082P04LogH2 := by
  have hBridge1 : q11EdgeS001G014082P04LogY = N3.frac (-173443511327) (926068116449) := rfl
  have hInt2 : (926068116449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926068116449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (857602156303398624369601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173443511327 : Int) * (-173443511327 : Int) * (857602156303398624369601 : Int) = (30082651621439177300929 : Int) * 926068116449 * 926068116449 := rfl
  have hBridge6 : (q11EdgeS001G014082P04LogY * q11EdgeS001G014082P04LogY) = N3.frac (30082651621439177300929) (857602156303398624369601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P04LogY ^ 2) = (q11EdgeS001G014082P04LogY * q11EdgeS001G014082P04LogY) := pow_two q11EdgeS001G014082P04LogY
  have hBridge8 : (q11EdgeS001G014082P04LogY ^ 2) = N3.frac (30082651621439177300929) (857602156303398624369601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P04LogH2 = N3.frac (64052778609926742232213330876095370367423524220339228685176799257299217824) (312221489940133842873966378801362527994248690821277114317296084782686456495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082P04LogH3 = N3.frac (10693742307966286260918439882144158472575744051545) (72812664391127657521700205576698946333670637020899) := rfl
  have hInt19 : (857602156303398624369601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (72812664391127657521700205576698946333670637020899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62444297988026768574793275760272505598849738164255422863459216956537291299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30082651621439177300929 : Int) * (10693742307966286260918439882144158472575744051545 : Int) * (62444297988026768574793275760272505598849738164255422863459216956537291299 : Int) = (321696124379994731484011023164572953714757211216761164343516460152385305 : Int) * 857602156303398624369601 * 72812664391127657521700205576698946333670637020899 := rfl
  have hBridge23 : ((q11EdgeS001G014082P04LogY ^ 2) * q11EdgeS001G014082P04LogH3) = N3.frac (321696124379994731484011023164572953714757211216761164343516460152385305) (62444297988026768574793275760272505598849738164255422863459216956537291299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62444297988026768574793275760272505598849738164255422863459216956537291299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (312221489940133842873966378801362527994248690821277114317296084782686456495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62444297988026768574793275760272505598849738164255422863459216956537291299 + (321696124379994731484011023164572953714757211216761164343516460152385305 : Int) * 5) * (312221489940133842873966378801362527994248690821277114317296084782686456495 : Int) = (64052778609926742232213330876095370367423524220339228685176799257299217824 : Int) * 5 * 62444297988026768574793275760272505598849738164255422863459216956537291299 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G014082P04LogY ^ 2) * q11EdgeS001G014082P04LogH3)) = N3.frac (64052778609926742232213330876095370367423524220339228685176799257299217824) (312221489940133842873966378801362527994248690821277114317296084782686456495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (312221489940133842873966378801362527994248690821277114317296084782686456495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (312221489940133842873966378801362527994248690821277114317296084782686456495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (64052778609926742232213330876095370367423524220339228685176799257299217824 : Int) * 312221489940133842873966378801362527994248690821277114317296084782686456495 = (64052778609926742232213330876095370367423524220339228685176799257299217824 : Int) * 312221489940133842873966378801362527994248690821277114317296084782686456495 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G014082P04LogY ^ 2) * q11EdgeS001G014082P04LogH3)) = q11EdgeS001G014082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082P04LogY ^ 2) 2 3 q11EdgeS001G014082P04LogH3 q11EdgeS001G014082P04LogH2 q11EdgeS001G014082P04LogH3_exact hBridge32
theorem q11EdgeS001G014082P04LogH1_exact : hsum (q11EdgeS001G014082P04LogY ^ 2) 1 5 = q11EdgeS001G014082P04LogH1 := by
  have hBridge1 : q11EdgeS001G014082P04LogY = N3.frac (-173443511327) (926068116449) := rfl
  have hInt2 : (926068116449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926068116449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (857602156303398624369601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173443511327 : Int) * (-173443511327 : Int) * (857602156303398624369601 : Int) = (30082651621439177300929 : Int) * 926068116449 * 926068116449 := rfl
  have hBridge6 : (q11EdgeS001G014082P04LogY * q11EdgeS001G014082P04LogY) = N3.frac (30082651621439177300929) (857602156303398624369601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P04LogY ^ 2) = (q11EdgeS001G014082P04LogY * q11EdgeS001G014082P04LogY) := pow_two q11EdgeS001G014082P04LogY
  have hBridge8 : (q11EdgeS001G014082P04LogY ^ 2) = N3.frac (30082651621439177300929) (857602156303398624369601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P04LogH1 = N3.frac (91180818429947152406577594573916945429457745276326074439421202241315874489508698740251607130894661) (267761823016918665123742627938718212956135040738483588330150807182783870814553563375784559887008495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082P04LogH2 = N3.frac (64052778609926742232213330876095370367423524220339228685176799257299217824) (312221489940133842873966378801362527994248690821277114317296084782686456495) := rfl
  have hInt19 : (857602156303398624369601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (312221489940133842873966378801362527994248690821277114317296084782686456495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (267761823016918665123742627938718212956135040738483588330150807182783870814553563375784559887008495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30082651621439177300929 : Int) * (64052778609926742232213330876095370367423524220339228685176799257299217824 : Int) * (267761823016918665123742627938718212956135040738483588330150807182783870814553563375784559887008495 : Int) = (1926877424307597365330051927677541110746065030164878329370933180387917551324177614990087168558496 : Int) * 857602156303398624369601 * 312221489940133842873966378801362527994248690821277114317296084782686456495 := rfl
  have hBridge23 : ((q11EdgeS001G014082P04LogY ^ 2) * q11EdgeS001G014082P04LogH2) = N3.frac (1926877424307597365330051927677541110746065030164878329370933180387917551324177614990087168558496) (267761823016918665123742627938718212956135040738483588330150807182783870814553563375784559887008495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (267761823016918665123742627938718212956135040738483588330150807182783870814553563375784559887008495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (267761823016918665123742627938718212956135040738483588330150807182783870814553563375784559887008495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 267761823016918665123742627938718212956135040738483588330150807182783870814553563375784559887008495 + (1926877424307597365330051927677541110746065030164878329370933180387917551324177614990087168558496 : Int) * 3) * (267761823016918665123742627938718212956135040738483588330150807182783870814553563375784559887008495 : Int) = (91180818429947152406577594573916945429457745276326074439421202241315874489508698740251607130894661 : Int) * 3 * 267761823016918665123742627938718212956135040738483588330150807182783870814553563375784559887008495 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G014082P04LogY ^ 2) * q11EdgeS001G014082P04LogH2)) = N3.frac (91180818429947152406577594573916945429457745276326074439421202241315874489508698740251607130894661) (267761823016918665123742627938718212956135040738483588330150807182783870814553563375784559887008495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (267761823016918665123742627938718212956135040738483588330150807182783870814553563375784559887008495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (267761823016918665123742627938718212956135040738483588330150807182783870814553563375784559887008495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (91180818429947152406577594573916945429457745276326074439421202241315874489508698740251607130894661 : Int) * 267761823016918665123742627938718212956135040738483588330150807182783870814553563375784559887008495 = (91180818429947152406577594573916945429457745276326074439421202241315874489508698740251607130894661 : Int) * 267761823016918665123742627938718212956135040738483588330150807182783870814553563375784559887008495 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G014082P04LogY ^ 2) * q11EdgeS001G014082P04LogH2)) = q11EdgeS001G014082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082P04LogY ^ 2) 1 4 q11EdgeS001G014082P04LogH2 q11EdgeS001G014082P04LogH1 q11EdgeS001G014082P04LogH2_exact hBridge32
theorem q11EdgeS001G014082P04LogH0_exact : hsum (q11EdgeS001G014082P04LogY ^ 2) 0 6 = q11EdgeS001G014082P04LogH0 := by
  have hBridge1 : q11EdgeS001G014082P04LogY = N3.frac (-173443511327) (926068116449) := rfl
  have hInt2 : (926068116449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926068116449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (857602156303398624369601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173443511327 : Int) * (-173443511327 : Int) * (857602156303398624369601 : Int) = (30082651621439177300929 : Int) * 926068116449 * 926068116449 := rfl
  have hBridge6 : (q11EdgeS001G014082P04LogY * q11EdgeS001G014082P04LogY) = N3.frac (30082651621439177300929) (857602156303398624369601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P04LogY ^ 2) = (q11EdgeS001G014082P04LogY * q11EdgeS001G014082P04LogY) := pow_two q11EdgeS001G014082P04LogY
  have hBridge8 : (q11EdgeS001G014082P04LogY ^ 2) = N3.frac (30082651621439177300929) (857602156303398624369601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P04LogH0 = N3.frac (232376077590424241373816000713016387460354029189844892579092235563590319799946792263388542913293317785914538265936103200564) (229633116795038440448793373776687033902800005527879891467594103783030219034744623508648888490049243669732541978109106760495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082P04LogH1 = N3.frac (91180818429947152406577594573916945429457745276326074439421202241315874489508698740251607130894661) (267761823016918665123742627938718212956135040738483588330150807182783870814553563375784559887008495) := rfl
  have hInt19 : (857602156303398624369601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (267761823016918665123742627938718212956135040738483588330150807182783870814553563375784559887008495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (229633116795038440448793373776687033902800005527879891467594103783030219034744623508648888490049243669732541978109106760495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30082651621439177300929 : Int) * (91180818429947152406577594573916945429457745276326074439421202241315874489508698740251607130894661 : Int) * (229633116795038440448793373776687033902800005527879891467594103783030219034744623508648888490049243669732541978109106760495 : Int) = (2742960795385800925022626936329353557554023661965001111498131780560100765202168754739654423244074116181996287826996440069 : Int) * 857602156303398624369601 * 267761823016918665123742627938718212956135040738483588330150807182783870814553563375784559887008495 := rfl
  have hBridge23 : ((q11EdgeS001G014082P04LogY ^ 2) * q11EdgeS001G014082P04LogH1) = N3.frac (2742960795385800925022626936329353557554023661965001111498131780560100765202168754739654423244074116181996287826996440069) (229633116795038440448793373776687033902800005527879891467594103783030219034744623508648888490049243669732541978109106760495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (229633116795038440448793373776687033902800005527879891467594103783030219034744623508648888490049243669732541978109106760495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (229633116795038440448793373776687033902800005527879891467594103783030219034744623508648888490049243669732541978109106760495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 229633116795038440448793373776687033902800005527879891467594103783030219034744623508648888490049243669732541978109106760495 + (2742960795385800925022626936329353557554023661965001111498131780560100765202168754739654423244074116181996287826996440069 : Int) * 1) * (229633116795038440448793373776687033902800005527879891467594103783030219034744623508648888490049243669732541978109106760495 : Int) = (232376077590424241373816000713016387460354029189844892579092235563590319799946792263388542913293317785914538265936103200564 : Int) * 1 * 229633116795038440448793373776687033902800005527879891467594103783030219034744623508648888490049243669732541978109106760495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G014082P04LogY ^ 2) * q11EdgeS001G014082P04LogH1)) = N3.frac (232376077590424241373816000713016387460354029189844892579092235563590319799946792263388542913293317785914538265936103200564) (229633116795038440448793373776687033902800005527879891467594103783030219034744623508648888490049243669732541978109106760495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (229633116795038440448793373776687033902800005527879891467594103783030219034744623508648888490049243669732541978109106760495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (229633116795038440448793373776687033902800005527879891467594103783030219034744623508648888490049243669732541978109106760495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (232376077590424241373816000713016387460354029189844892579092235563590319799946792263388542913293317785914538265936103200564 : Int) * 229633116795038440448793373776687033902800005527879891467594103783030219034744623508648888490049243669732541978109106760495 = (232376077590424241373816000713016387460354029189844892579092235563590319799946792263388542913293317785914538265936103200564 : Int) * 229633116795038440448793373776687033902800005527879891467594103783030219034744623508648888490049243669732541978109106760495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G014082P04LogY ^ 2) * q11EdgeS001G014082P04LogH1)) = q11EdgeS001G014082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082P04LogY ^ 2) 0 5 q11EdgeS001G014082P04LogH1 q11EdgeS001G014082P04LogH0 q11EdgeS001G014082P04LogH1_exact hBridge32
theorem q11EdgeS001G014082P04LogP0_exact : (q11EdgeS001G014082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G014082P04LogP0 := by
  have hBridge1 : q11EdgeS001G014082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G014082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G014082P04LogP1_exact : (q11EdgeS001G014082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G014082P04LogP1 := by
  have hBridge1 : q11EdgeS001G014082P04LogP1 = N3.frac (30082651621439177300929) (857602156303398624369601) := rfl
  have hBridge2 : q11EdgeS001G014082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G014082P04LogY = N3.frac (-173443511327) (926068116449) := rfl
  have hInt4 : (926068116449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926068116449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (857602156303398624369601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173443511327 : Int) * (-173443511327 : Int) * (857602156303398624369601 : Int) = (30082651621439177300929 : Int) * 926068116449 * 926068116449 := rfl
  have hBridge8 : (q11EdgeS001G014082P04LogY * q11EdgeS001G014082P04LogY) = N3.frac (30082651621439177300929) (857602156303398624369601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P04LogY ^ 2) = (q11EdgeS001G014082P04LogY * q11EdgeS001G014082P04LogY) := pow_two q11EdgeS001G014082P04LogY
  have hBridge10 : (q11EdgeS001G014082P04LogY ^ 2) = N3.frac (30082651621439177300929) (857602156303398624369601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (857602156303398624369601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (857602156303398624369601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (30082651621439177300929 : Int) * (857602156303398624369601 : Int) = (30082651621439177300929 : Int) * 1 * 857602156303398624369601 := rfl
  have hBridge15 : (q11EdgeS001G014082P04LogP0 * (q11EdgeS001G014082P04LogY ^ 2)) = N3.frac (30082651621439177300929) (857602156303398624369601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (857602156303398624369601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (857602156303398624369601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30082651621439177300929 : Int) * 857602156303398624369601 = (30082651621439177300929 : Int) * 857602156303398624369601 := rfl
  have hBridge19 : (q11EdgeS001G014082P04LogP0 * (q11EdgeS001G014082P04LogY ^ 2)) = q11EdgeS001G014082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P04LogY ^ 2) 0 q11EdgeS001G014082P04LogP0 q11EdgeS001G014082P04LogP1 q11EdgeS001G014082P04LogP0_exact hBridge19
theorem q11EdgeS001G014082P04LogP2_exact : (q11EdgeS001G014082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G014082P04LogP2 := by
  have hBridge1 : q11EdgeS001G014082P04LogP2 = N3.frac (904965928576877163128589250013469281424263041) (735481458496238964865658642188878245794652899201) := rfl
  have hBridge2 : q11EdgeS001G014082P04LogP1 = N3.frac (30082651621439177300929) (857602156303398624369601) := rfl
  have hBridge3 : q11EdgeS001G014082P04LogY = N3.frac (-173443511327) (926068116449) := rfl
  have hInt4 : (926068116449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926068116449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (857602156303398624369601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173443511327 : Int) * (-173443511327 : Int) * (857602156303398624369601 : Int) = (30082651621439177300929 : Int) * 926068116449 * 926068116449 := rfl
  have hBridge8 : (q11EdgeS001G014082P04LogY * q11EdgeS001G014082P04LogY) = N3.frac (30082651621439177300929) (857602156303398624369601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P04LogY ^ 2) = (q11EdgeS001G014082P04LogY * q11EdgeS001G014082P04LogY) := pow_two q11EdgeS001G014082P04LogY
  have hBridge10 : (q11EdgeS001G014082P04LogY ^ 2) = N3.frac (30082651621439177300929) (857602156303398624369601) := hBridge9.trans hBridge8
  have hInt11 : (857602156303398624369601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (857602156303398624369601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (735481458496238964865658642188878245794652899201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30082651621439177300929 : Int) * (30082651621439177300929 : Int) * (735481458496238964865658642188878245794652899201 : Int) = (904965928576877163128589250013469281424263041 : Int) * 857602156303398624369601 * 857602156303398624369601 := rfl
  have hBridge15 : (q11EdgeS001G014082P04LogP1 * (q11EdgeS001G014082P04LogY ^ 2)) = N3.frac (904965928576877163128589250013469281424263041) (735481458496238964865658642188878245794652899201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (735481458496238964865658642188878245794652899201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (735481458496238964865658642188878245794652899201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (904965928576877163128589250013469281424263041 : Int) * 735481458496238964865658642188878245794652899201 = (904965928576877163128589250013469281424263041 : Int) * 735481458496238964865658642188878245794652899201 := rfl
  have hBridge19 : (q11EdgeS001G014082P04LogP1 * (q11EdgeS001G014082P04LogY ^ 2)) = q11EdgeS001G014082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P04LogY ^ 2) 1 q11EdgeS001G014082P04LogP1 q11EdgeS001G014082P04LogP2 q11EdgeS001G014082P04LogP1_exact hBridge19
theorem q11EdgeS001G014082P04LogP3_exact : (q11EdgeS001G014082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G014082P04LogP3 := by
  have hBridge1 : q11EdgeS001G014082P04LogP3 = N3.frac (27223774758650404508453235935943258214847711574980400420279309665089) (630750484727543116917103795558308137362118567315711342055143605621588801) := rfl
  have hBridge2 : q11EdgeS001G014082P04LogP2 = N3.frac (904965928576877163128589250013469281424263041) (735481458496238964865658642188878245794652899201) := rfl
  have hBridge3 : q11EdgeS001G014082P04LogY = N3.frac (-173443511327) (926068116449) := rfl
  have hInt4 : (926068116449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926068116449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (857602156303398624369601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173443511327 : Int) * (-173443511327 : Int) * (857602156303398624369601 : Int) = (30082651621439177300929 : Int) * 926068116449 * 926068116449 := rfl
  have hBridge8 : (q11EdgeS001G014082P04LogY * q11EdgeS001G014082P04LogY) = N3.frac (30082651621439177300929) (857602156303398624369601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P04LogY ^ 2) = (q11EdgeS001G014082P04LogY * q11EdgeS001G014082P04LogY) := pow_two q11EdgeS001G014082P04LogY
  have hBridge10 : (q11EdgeS001G014082P04LogY ^ 2) = N3.frac (30082651621439177300929) (857602156303398624369601) := hBridge9.trans hBridge8
  have hInt11 : (735481458496238964865658642188878245794652899201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (857602156303398624369601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (630750484727543116917103795558308137362118567315711342055143605621588801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (904965928576877163128589250013469281424263041 : Int) * (30082651621439177300929 : Int) * (630750484727543116917103795558308137362118567315711342055143605621588801 : Int) = (27223774758650404508453235935943258214847711574980400420279309665089 : Int) * 735481458496238964865658642188878245794652899201 * 857602156303398624369601 := rfl
  have hBridge15 : (q11EdgeS001G014082P04LogP2 * (q11EdgeS001G014082P04LogY ^ 2)) = N3.frac (27223774758650404508453235935943258214847711574980400420279309665089) (630750484727543116917103795558308137362118567315711342055143605621588801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (630750484727543116917103795558308137362118567315711342055143605621588801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (630750484727543116917103795558308137362118567315711342055143605621588801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27223774758650404508453235935943258214847711574980400420279309665089 : Int) * 630750484727543116917103795558308137362118567315711342055143605621588801 = (27223774758650404508453235935943258214847711574980400420279309665089 : Int) * 630750484727543116917103795558308137362118567315711342055143605621588801 := rfl
  have hBridge19 : (q11EdgeS001G014082P04LogP2 * (q11EdgeS001G014082P04LogY ^ 2)) = q11EdgeS001G014082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P04LogY ^ 2) 2 q11EdgeS001G014082P04LogP2 q11EdgeS001G014082P04LogP3 q11EdgeS001G014082P04LogP2_exact hBridge19
theorem q11EdgeS001G014082P04LogP4_exact : (q11EdgeS001G014082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G014082P04LogP4 := by
  have hBridge1 : q11EdgeS001G014082P04LogP4 = N3.frac (818963331885009538878129569277815454023873666159715530508616620031904497414286169958567681) (540932975791754879037863894825693359507343516643401188545759206429866405685966794698554666438401) := rfl
  have hBridge2 : q11EdgeS001G014082P04LogP3 = N3.frac (27223774758650404508453235935943258214847711574980400420279309665089) (630750484727543116917103795558308137362118567315711342055143605621588801) := rfl
  have hBridge3 : q11EdgeS001G014082P04LogY = N3.frac (-173443511327) (926068116449) := rfl
  have hInt4 : (926068116449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926068116449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (857602156303398624369601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173443511327 : Int) * (-173443511327 : Int) * (857602156303398624369601 : Int) = (30082651621439177300929 : Int) * 926068116449 * 926068116449 := rfl
  have hBridge8 : (q11EdgeS001G014082P04LogY * q11EdgeS001G014082P04LogY) = N3.frac (30082651621439177300929) (857602156303398624369601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P04LogY ^ 2) = (q11EdgeS001G014082P04LogY * q11EdgeS001G014082P04LogY) := pow_two q11EdgeS001G014082P04LogY
  have hBridge10 : (q11EdgeS001G014082P04LogY ^ 2) = N3.frac (30082651621439177300929) (857602156303398624369601) := hBridge9.trans hBridge8
  have hInt11 : (630750484727543116917103795558308137362118567315711342055143605621588801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (857602156303398624369601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (540932975791754879037863894825693359507343516643401188545759206429866405685966794698554666438401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27223774758650404508453235935943258214847711574980400420279309665089 : Int) * (30082651621439177300929 : Int) * (540932975791754879037863894825693359507343516643401188545759206429866405685966794698554666438401 : Int) = (818963331885009538878129569277815454023873666159715530508616620031904497414286169958567681 : Int) * 630750484727543116917103795558308137362118567315711342055143605621588801 * 857602156303398624369601 := rfl
  have hBridge15 : (q11EdgeS001G014082P04LogP3 * (q11EdgeS001G014082P04LogY ^ 2)) = N3.frac (818963331885009538878129569277815454023873666159715530508616620031904497414286169958567681) (540932975791754879037863894825693359507343516643401188545759206429866405685966794698554666438401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (540932975791754879037863894825693359507343516643401188545759206429866405685966794698554666438401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (540932975791754879037863894825693359507343516643401188545759206429866405685966794698554666438401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (818963331885009538878129569277815454023873666159715530508616620031904497414286169958567681 : Int) * 540932975791754879037863894825693359507343516643401188545759206429866405685966794698554666438401 = (818963331885009538878129569277815454023873666159715530508616620031904497414286169958567681 : Int) * 540932975791754879037863894825693359507343516643401188545759206429866405685966794698554666438401 := rfl
  have hBridge19 : (q11EdgeS001G014082P04LogP3 * (q11EdgeS001G014082P04LogY ^ 2)) = q11EdgeS001G014082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P04LogY ^ 2) 3 q11EdgeS001G014082P04LogP3 q11EdgeS001G014082P04LogP4 q11EdgeS001G014082P04LogP3_exact hBridge19
theorem q11EdgeS001G014082P04LogP5_exact : (q11EdgeS001G014082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G014082P04LogP5 := by
  have hBridge1 : q11EdgeS001G014082P04LogP5 = N3.frac (24636588603829813295989706343763222702233510426854348777787214590389530502620308730303890011320477618900350675649) (463905286454623112017764391468054613945050516217939174682008290470768119262110350522523007050604532666126347430523448001) := rfl
  have hBridge2 : q11EdgeS001G014082P04LogP4 = N3.frac (818963331885009538878129569277815454023873666159715530508616620031904497414286169958567681) (540932975791754879037863894825693359507343516643401188545759206429866405685966794698554666438401) := rfl
  have hBridge3 : q11EdgeS001G014082P04LogY = N3.frac (-173443511327) (926068116449) := rfl
  have hInt4 : (926068116449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926068116449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (857602156303398624369601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173443511327 : Int) * (-173443511327 : Int) * (857602156303398624369601 : Int) = (30082651621439177300929 : Int) * 926068116449 * 926068116449 := rfl
  have hBridge8 : (q11EdgeS001G014082P04LogY * q11EdgeS001G014082P04LogY) = N3.frac (30082651621439177300929) (857602156303398624369601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P04LogY ^ 2) = (q11EdgeS001G014082P04LogY * q11EdgeS001G014082P04LogY) := pow_two q11EdgeS001G014082P04LogY
  have hBridge10 : (q11EdgeS001G014082P04LogY ^ 2) = N3.frac (30082651621439177300929) (857602156303398624369601) := hBridge9.trans hBridge8
  have hInt11 : (540932975791754879037863894825693359507343516643401188545759206429866405685966794698554666438401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (857602156303398624369601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (463905286454623112017764391468054613945050516217939174682008290470768119262110350522523007050604532666126347430523448001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (818963331885009538878129569277815454023873666159715530508616620031904497414286169958567681 : Int) * (30082651621439177300929 : Int) * (463905286454623112017764391468054613945050516217939174682008290470768119262110350522523007050604532666126347430523448001 : Int) = (24636588603829813295989706343763222702233510426854348777787214590389530502620308730303890011320477618900350675649 : Int) * 540932975791754879037863894825693359507343516643401188545759206429866405685966794698554666438401 * 857602156303398624369601 := rfl
  have hBridge15 : (q11EdgeS001G014082P04LogP4 * (q11EdgeS001G014082P04LogY ^ 2)) = N3.frac (24636588603829813295989706343763222702233510426854348777787214590389530502620308730303890011320477618900350675649) (463905286454623112017764391468054613945050516217939174682008290470768119262110350522523007050604532666126347430523448001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (463905286454623112017764391468054613945050516217939174682008290470768119262110350522523007050604532666126347430523448001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (463905286454623112017764391468054613945050516217939174682008290470768119262110350522523007050604532666126347430523448001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24636588603829813295989706343763222702233510426854348777787214590389530502620308730303890011320477618900350675649 : Int) * 463905286454623112017764391468054613945050516217939174682008290470768119262110350522523007050604532666126347430523448001 = (24636588603829813295989706343763222702233510426854348777787214590389530502620308730303890011320477618900350675649 : Int) * 463905286454623112017764391468054613945050516217939174682008290470768119262110350522523007050604532666126347430523448001 := rfl
  have hBridge19 : (q11EdgeS001G014082P04LogP4 * (q11EdgeS001G014082P04LogY ^ 2)) = q11EdgeS001G014082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P04LogY ^ 2) 4 q11EdgeS001G014082P04LogP4 q11EdgeS001G014082P04LogP5 q11EdgeS001G014082P04LogP4_exact hBridge19
theorem q11EdgeS001G014082P04LogP6_exact : (q11EdgeS001G014082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G014082P04LogP6 := by
  have hBridge1 : q11EdgeS001G014082P04LogP6 = N3.frac (741133912109730890243860230217317451275350153941952028160162591366691039688971977482077072621931231797827865106176643763772129345377921) (397846173984030602781982600826734378797505834916181593683867969876488483842319271491510000738288057328813123232798240312711204015907847528617601) := rfl
  have hBridge2 : q11EdgeS001G014082P04LogP5 = N3.frac (24636588603829813295989706343763222702233510426854348777787214590389530502620308730303890011320477618900350675649) (463905286454623112017764391468054613945050516217939174682008290470768119262110350522523007050604532666126347430523448001) := rfl
  have hBridge3 : q11EdgeS001G014082P04LogY = N3.frac (-173443511327) (926068116449) := rfl
  have hInt4 : (926068116449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926068116449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (857602156303398624369601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173443511327 : Int) * (-173443511327 : Int) * (857602156303398624369601 : Int) = (30082651621439177300929 : Int) * 926068116449 * 926068116449 := rfl
  have hBridge8 : (q11EdgeS001G014082P04LogY * q11EdgeS001G014082P04LogY) = N3.frac (30082651621439177300929) (857602156303398624369601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P04LogY ^ 2) = (q11EdgeS001G014082P04LogY * q11EdgeS001G014082P04LogY) := pow_two q11EdgeS001G014082P04LogY
  have hBridge10 : (q11EdgeS001G014082P04LogY ^ 2) = N3.frac (30082651621439177300929) (857602156303398624369601) := hBridge9.trans hBridge8
  have hInt11 : (463905286454623112017764391468054613945050516217939174682008290470768119262110350522523007050604532666126347430523448001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (857602156303398624369601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (397846173984030602781982600826734378797505834916181593683867969876488483842319271491510000738288057328813123232798240312711204015907847528617601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24636588603829813295989706343763222702233510426854348777787214590389530502620308730303890011320477618900350675649 : Int) * (30082651621439177300929 : Int) * (397846173984030602781982600826734378797505834916181593683867969876488483842319271491510000738288057328813123232798240312711204015907847528617601 : Int) = (741133912109730890243860230217317451275350153941952028160162591366691039688971977482077072621931231797827865106176643763772129345377921 : Int) * 463905286454623112017764391468054613945050516217939174682008290470768119262110350522523007050604532666126347430523448001 * 857602156303398624369601 := rfl
  have hBridge15 : (q11EdgeS001G014082P04LogP5 * (q11EdgeS001G014082P04LogY ^ 2)) = N3.frac (741133912109730890243860230217317451275350153941952028160162591366691039688971977482077072621931231797827865106176643763772129345377921) (397846173984030602781982600826734378797505834916181593683867969876488483842319271491510000738288057328813123232798240312711204015907847528617601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (397846173984030602781982600826734378797505834916181593683867969876488483842319271491510000738288057328813123232798240312711204015907847528617601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (397846173984030602781982600826734378797505834916181593683867969876488483842319271491510000738288057328813123232798240312711204015907847528617601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (741133912109730890243860230217317451275350153941952028160162591366691039688971977482077072621931231797827865106176643763772129345377921 : Int) * 397846173984030602781982600826734378797505834916181593683867969876488483842319271491510000738288057328813123232798240312711204015907847528617601 = (741133912109730890243860230217317451275350153941952028160162591366691039688971977482077072621931231797827865106176643763772129345377921 : Int) * 397846173984030602781982600826734378797505834916181593683867969876488483842319271491510000738288057328813123232798240312711204015907847528617601 := rfl
  have hBridge19 : (q11EdgeS001G014082P04LogP5 * (q11EdgeS001G014082P04LogY ^ 2)) = q11EdgeS001G014082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P04LogY ^ 2) 5 q11EdgeS001G014082P04LogP5 q11EdgeS001G014082P04LogP6 q11EdgeS001G014082P04LogP5_exact hBridge19
def q11EdgeS001G014082P04LogPositive : QI := ⟨((69216974557 : Rat) / 68719476736), ((138433949313 : Rat) / 137438953472)⟩
theorem q11EdgeS001G014082P04LogPositive_exact : logPos q11EdgeS001G014082P04LogArgument q11EdgeS001G014082P04LogK = q11EdgeS001G014082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G014082P04LogArgument q11EdgeS001G014082P04LogK q11EdgeS001G014082P04LogDown q11EdgeS001G014082P04LogUp q11EdgeS001G014082P04LogY q11EdgeS001G014082P04LogH0 q11EdgeS001G014082P04LogP6 q11EdgeS001G014082P04LogPositive
    q11EdgeS001G014082P04LogDown_exact q11EdgeS001G014082P04LogUp_exact q11EdgeS001G014082P04LogY_exact q11EdgeS001G014082P04LogH0_exact q11EdgeS001G014082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P04LogDown = N3.frac (376312302561) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G014082P04LogUp = N3.frac (752624605123) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G014082P04LogY = N3.frac (-173443511327) (926068116449) := rfl
  have hBridge7 : q11EdgeS001G014082P04LogH0 = N3.frac (232376077590424241373816000713016387460354029189844892579092235563590319799946792263388542913293317785914538265936103200564) (229633116795038440448793373776687033902800005527879891467594103783030219034744623508648888490049243669732541978109106760495) := rfl
  have hBridge8 : q11EdgeS001G014082P04LogP6 = N3.frac (741133912109730890243860230217317451275350153941952028160162591366691039688971977482077072621931231797827865106176643763772129345377921) (397846173984030602781982600826734378797505834916181593683867969876488483842319271491510000738288057328813123232798240312711204015907847528617601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (376312302561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 376312302560 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G014082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (926068116449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 926068116448 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-173443511327 : Int) * 1 < (0 : Int) * 926068116449 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 173443511326 rfl
  have hBridge16 : q11EdgeS001G014082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G014082P04LogY) = N3.frac (173443511327) (926068116449) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-173443511327) (926068116449))
  have hInt18 : (926068116449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (229633116795038440448793373776687033902800005527879891467594103783030219034744623508648888490049243669732541978109106760495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (212655907944694476134964533888168591033726606466350519047697418012009020311153860380384121824857338764486251781268325088305456812882255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-173443511327 : Int) * (232376077590424241373816000713016387460354029189844892579092235563590319799946792263388542913293317785914538265936103200564 : Int) * (212655907944694476134964533888168591033726606466350519047697418012009020311153860380384121824857338764486251781268325088305456812882255 : Int) = (-40304122845678577775454837560881897874816534825218951259414882402351329861009623837932346710183815142274678778781863453725263086788428 : Int) * 926068116449 * 229633116795038440448793373776687033902800005527879891467594103783030219034744623508648888490049243669732541978109106760495 := rfl
  have hBridge22 : (q11EdgeS001G014082P04LogY * q11EdgeS001G014082P04LogH0) = N3.frac (-40304122845678577775454837560881897874816534825218951259414882402351329861009623837932346710183815142274678778781863453725263086788428) (212655907944694476134964533888168591033726606466350519047697418012009020311153860380384121824857338764486251781268325088305456812882255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (212655907944694476134964533888168591033726606466350519047697418012009020311153860380384121824857338764486251781268325088305456812882255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (212655907944694476134964533888168591033726606466350519047697418012009020311153860380384121824857338764486251781268325088305456812882255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-40304122845678577775454837560881897874816534825218951259414882402351329861009623837932346710183815142274678778781863453725263086788428 : Int) * (212655907944694476134964533888168591033726606466350519047697418012009020311153860380384121824857338764486251781268325088305456812882255 : Int) = (-80608245691357155550909675121763795749633069650437902518829764804702659722019247675864693420367630284549357557563726907450526173576856 : Int) * 1 * 212655907944694476134964533888168591033726606466350519047697418012009020311153860380384121824857338764486251781268325088305456812882255 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G014082P04LogY * q11EdgeS001G014082P04LogH0)) = N3.frac (-80608245691357155550909675121763795749633069650437902518829764804702659722019247675864693420367630284549357557563726907450526173576856) (212655907944694476134964533888168591033726606466350519047697418012009020311153860380384121824857338764486251781268325088305456812882255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (926068116449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (397846173984030602781982600826734378797505834916181593683867969876488483842319271491510000738288057328813123232798240312711204015907847528617601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (368432656977832366523484726541504136376640310119915426254062646020321161402096378065836529278553020647285299288910388146034125455510744993584781382859018849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (173443511327 : Int) * (741133912109730890243860230217317451275350153941952028160162591366691039688971977482077072621931231797827865106176643763772129345377921 : Int) * (368432656977832366523484726541504136376640310119915426254062646020321161402096378065836529278553020647285299288910388146034125455510744993584781382859018849 : Int) = (128544868079827932128932765631902127031830965021122150296687783385870349752803617733398223684788931190941619895539376770304655228361964536059211167 : Int) * 926068116449 * 397846173984030602781982600826734378797505834916181593683867969876488483842319271491510000738288057328813123232798240312711204015907847528617601 := rfl
  have hBridge32 : ((-q11EdgeS001G014082P04LogY) * q11EdgeS001G014082P04LogP6) = N3.frac (128544868079827932128932765631902127031830965021122150296687783385870349752803617733398223684788931190941619895539376770304655228361964536059211167) (368432656977832366523484726541504136376640310119915426254062646020321161402096378065836529278553020647285299288910388146034125455510744993584781382859018849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (926068116449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (926068116449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (857602156303398624369601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-173443511327 : Int) * (-173443511327 : Int) * (857602156303398624369601 : Int) = (30082651621439177300929 : Int) * 926068116449 * 926068116449 := rfl
  have hBridge37 : (q11EdgeS001G014082P04LogY * q11EdgeS001G014082P04LogY) = N3.frac (30082651621439177300929) (857602156303398624369601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G014082P04LogY ^ 2) = (q11EdgeS001G014082P04LogY * q11EdgeS001G014082P04LogY) := pow_two q11EdgeS001G014082P04LogY
  have hBridge39 : (q11EdgeS001G014082P04LogY ^ 2) = N3.frac (30082651621439177300929) (857602156303398624369601) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (857602156303398624369601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (857602156303398624369601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 857602156303398624369601 - (30082651621439177300929 : Int) * 1) * (857602156303398624369601 : Int) = (827519504681959447068672 : Int) * 1 * 857602156303398624369601 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G014082P04LogY ^ 2)) = N3.frac (827519504681959447068672) (857602156303398624369601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (368432656977832366523484726541504136376640310119915426254062646020321161402096378065836529278553020647285299288910388146034125455510744993584781382859018849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (857602156303398624369601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (355508912343607954991102921575882088647953101636232813315030742005184426638894860908661934993355642651413567475821397049447676041313168451840802881145929728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (827519504681959447068672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (128544868079827932128932765631902127031830965021122150296687783385870349752803617733398223684788931190941619895539376770304655228361964536059211167 : Int) * 857602156303398624369601 * (355508912343607954991102921575882088647953101636232813315030742005184426638894860908661934993355642651413567475821397049447676041313168451840802881145929728 : Int) = (128544868079827932128932765631902127031830965021122150296687783385870349752803617733398223684788931190941619895539376770304655228361964536059211167 : Int) * 368432656977832366523484726541504136376640310119915426254062646020321161402096378065836529278553020647285299288910388146034125455510744993584781382859018849 * (827519504681959447068672 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G014082P04LogY) * q11EdgeS001G014082P04LogP6) / ((1 : Rat) - (q11EdgeS001G014082P04LogY ^ 2))) = N3.frac (128544868079827932128932765631902127031830965021122150296687783385870349752803617733398223684788931190941619895539376770304655228361964536059211167) (355508912343607954991102921575882088647953101636232813315030742005184426638894860908661934993355642651413567475821397049447676041313168451840802881145929728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (355508912343607954991102921575882088647953101636232813315030742005184426638894860908661934993355642651413567475821397049447676041313168451840802881145929728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (177754456171803977495551460787941044323976550818116406657515371002592213319447430454330967496677821325706783737910698524723838020656584225920401440572964864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (128544868079827932128932765631902127031830965021122150296687783385870349752803617733398223684788931190941619895539376770304655228361964536059211167 : Int) * (177754456171803977495551460787941044323976550818116406657515371002592213319447430454330967496677821325706783737910698524723838020656584225920401440572964864 : Int) = (128544868079827932128932765631902127031830965021122150296687783385870349752803617733398223684788931190941619895539376770304655228361964536059211167 : Int) * 1 * 355508912343607954991102921575882088647953101636232813315030742005184426638894860908661934993355642651413567475821397049447676041313168451840802881145929728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G014082P04LogY) * q11EdgeS001G014082P04LogP6) / ((1 : Rat) - (q11EdgeS001G014082P04LogY ^ 2)))) = N3.frac (128544868079827932128932765631902127031830965021122150296687783385870349752803617733398223684788931190941619895539376770304655228361964536059211167) (177754456171803977495551460787941044323976550818116406657515371002592213319447430454330967496677821325706783737910698524723838020656584225920401440572964864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G014082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G014082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G014082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G014082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((752624605123 : Int) * 549755813888 - (376312302561 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G014082P04LogUp - q11EdgeS001G014082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (752624605122 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (376312302561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (752624605122 : Int) = (1 : Int) * 1099511627776 * (376312302561 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G014082P04LogUp - q11EdgeS001G014082P04LogDown) / q11EdgeS001G014082P04LogDown) = N3.frac (1) (752624605122) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (212655907944694476134964533888168591033726606466350519047697418012009020311153860380384121824857338764486251781268325088305456812882255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (177754456171803977495551460787941044323976550818116406657515371002592213319447430454330967496677821325706783737910698524723838020656584225920401440572964864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (29329485268347656286765991030010272313456130884989207098490036215427715197708826024964609636951840518741619316755265256579433273408336397276866237694539202560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-80608245691357155550909675121763795749633069650437902518829764804702659722019247675864693420367630284549357557563726907450526173576856 : Int) * 177754456171803977495551460787941044323976550818116406657515371002592213319447430454330967496677821325706783737910698524723838020656584225920401440572964864 - (128544868079827932128932765631902127031830965021122150296687783385870349752803617733398223684788931190941619895539376770304655228361964536059211167 : Int) * 212655907944694476134964533888168591033726606466350519047697418012009020311153860380384121824857338764486251781268325088305456812882255) * (29329485268347656286765991030010272313456130884989207098490036215427715197708826024964609636951840518741619316755265256579433273408336397276866237694539202560 : Int) = (-11117482612508830751370476973385795803076089460773827309922867315660172087964326400431041057203025617807022170116868144415149946259323953742951692308186818427 : Int) * 212655907944694476134964533888168591033726606466350519047697418012009020311153860380384121824857338764486251781268325088305456812882255 * 177754456171803977495551460787941044323976550818116406657515371002592213319447430454330967496677821325706783737910698524723838020656584225920401440572964864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G014082P04LogY * q11EdgeS001G014082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G014082P04LogY) * q11EdgeS001G014082P04LogP6) / ((1 : Rat) - (q11EdgeS001G014082P04LogY ^ 2))))) = N3.frac (-11117482612508830751370476973385795803076089460773827309922867315660172087964326400431041057203025617807022170116868144415149946259323953742951692308186818427) (29329485268347656286765991030010272313456130884989207098490036215427715197708826024964609636951840518741619316755265256579433273408336397276866237694539202560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G014082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (29329485268347656286765991030010272313456130884989207098490036215427715197708826024964609636951840518741619316755265256579433273408336397276866237694539202560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2797077681383863094975089171410586577745068634509010991906169530432483215113527872559033359236892749666368419337774778039878203717073096969305633325056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-11117482612508830751370476973385795803076089460773827309922867315660172087964326400431041057203025617807022170116868144415149946259323953742951692308186818427 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 29329485268347656286765991030010272313456130884989207098490036215427715197708826024964609636951840518741619316755265256579433273408336397276866237694539202560) * (2797077681383863094975089171410586577745068634509010991906169530432483215113527872559033359236892749666368419337774778039878203717073096969305633325056000000000000000000000 : Int) = (2817327254252474506897382963463586016299800283336807479256410372249794647463237700553461105169889402791900228305515023486821514681010445539375257091809090065460625325907829 : Int) * 29329485268347656286765991030010272313456130884989207098490036215427715197708826024964609636951840518741619316755265256579433273408336397276866237694539202560 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G014082P04LogY * q11EdgeS001G014082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G014082P04LogY) * q11EdgeS001G014082P04LogP6) / ((1 : Rat) - (q11EdgeS001G014082P04LogY ^ 2))))) + ((q11EdgeS001G014082P04LogK : Rat) * L2.lo)) = N3.frac (2817327254252474506897382963463586016299800283336807479256410372249794647463237700553461105169889402791900228305515023486821514681010445539375257091809090065460625325907829) (2797077681383863094975089171410586577745068634509010991906169530432483215113527872559033359236892749666368419337774778039878203717073096969305633325056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (212655907944694476134964533888168591033726606466350519047697418012009020311153860380384121824857338764486251781268325088305456812882255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (177754456171803977495551460787941044323976550818116406657515371002592213319447430454330967496677821325706783737910698524723838020656584225920401440572964864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (29329485268347656286765991030010272313456130884989207098490036215427715197708826024964609636951840518741619316755265256579433273408336397276866237694539202560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-80608245691357155550909675121763795749633069650437902518829764804702659722019247675864693420367630284549357557563726907450526173576856 : Int) * 177754456171803977495551460787941044323976550818116406657515371002592213319447430454330967496677821325706783737910698524723838020656584225920401440572964864 + (128544868079827932128932765631902127031830965021122150296687783385870349752803617733398223684788931190941619895539376770304655228361964536059211167 : Int) * 212655907944694476134964533888168591033726606466350519047697418012009020311153860380384121824857338764486251781268325088305456812882255) * (29329485268347656286765991030010272313456130884989207098490036215427715197708826024964609636951840518741619316755265256579433273408336397276866237694539202560 : Int) = (-11117482570089024285027259370837983144548387540269608852952557717753203570627110982005847205181611801826674877106133578887155612058787728383503395408647133317 : Int) * 212655907944694476134964533888168591033726606466350519047697418012009020311153860380384121824857338764486251781268325088305456812882255 * 177754456171803977495551460787941044323976550818116406657515371002592213319447430454330967496677821325706783737910698524723838020656584225920401440572964864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G014082P04LogY * q11EdgeS001G014082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G014082P04LogY) * q11EdgeS001G014082P04LogP6) / ((1 : Rat) - (q11EdgeS001G014082P04LogY ^ 2))))) = N3.frac (-11117482570089024285027259370837983144548387540269608852952557717753203570627110982005847205181611801826674877106133578887155612058787728383503395408647133317) (29329485268347656286765991030010272313456130884989207098490036215427715197708826024964609636951840518741619316755265256579433273408336397276866237694539202560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (29329485268347656286765991030010272313456130884989207098490036215427715197708826024964609636951840518741619316755265256579433273408336397276866237694539202560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (752624605122 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (29329485268347656286765991030010272313456130884989207098490036215427715197708826024964609636951840518741619316755265256579433273408336397276866237694539202560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-11117482570089024285027259370837983144548387540269608852952557717753203570627110982005847205181611801826674877106133578887155612058787728383503395408647133317 : Int) * 752624605122 + (1 : Int) * 29329485268347656286765991030010272313456130884989207098490036215427715197708826024964609636951840518741619316755265256579433273408336397276866237694539202560) * (29329485268347656286765991030010272313456130884989207098490036215427715197708826024964609636951840518741619316755265256579433273408336397276866237694539202560 : Int) = (-11117482570050054677777183665164958071261152646623773989687361446658484190383261592032795234009008071772042680418813621654423059454842416423197489201767880837 : Int) * 29329485268347656286765991030010272313456130884989207098490036215427715197708826024964609636951840518741619316755265256579433273408336397276866237694539202560 * 752624605122 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G014082P04LogY * q11EdgeS001G014082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G014082P04LogY) * q11EdgeS001G014082P04LogP6) / ((1 : Rat) - (q11EdgeS001G014082P04LogY ^ 2))))) + ((q11EdgeS001G014082P04LogUp - q11EdgeS001G014082P04LogDown) / q11EdgeS001G014082P04LogDown)) = N3.frac (-11117482570050054677777183665164958071261152646623773989687361446658484190383261592032795234009008071772042680418813621654423059454842416423197489201767880837) (29329485268347656286765991030010272313456130884989207098490036215427715197708826024964609636951840518741619316755265256579433273408336397276866237694539202560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G014082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (29329485268347656286765991030010272313456130884989207098490036215427715197708826024964609636951840518741619316755265256579433273408336397276866237694539202560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2797077681383863094975089171410586577745068634509010991906169530432483215113527872559033359236892749666368419337774778039878203717073096969305633325056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-11117482570050054677777183665164958071261152646623773989687361446658484190383261592032795234009008071772042680418813621654423059454842416423197489201767880837 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 29329485268347656286765991030010272313456130884989207098490036215427715197708826024964609636951840518741619316755265256579433273408336397276866237694539202560) * (2797077681383863094975089171410586577745068634509010991906169530432483215113527872559033359236892749666368419337774778039878203717073096969305633325056000000000000000000000 : Int) = (2817327258301658931645989862606569743219782125016387582640658927506797126232353614023643643544736356954966015522841970107591981050447860455691582246422166312156499776151691 : Int) * 29329485268347656286765991030010272313456130884989207098490036215427715197708826024964609636951840518741619316755265256579433273408336397276866237694539202560 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G014082P04LogY * q11EdgeS001G014082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G014082P04LogY) * q11EdgeS001G014082P04LogP6) / ((1 : Rat) - (q11EdgeS001G014082P04LogY ^ 2))))) + ((q11EdgeS001G014082P04LogUp - q11EdgeS001G014082P04LogDown) / q11EdgeS001G014082P04LogDown)) + ((q11EdgeS001G014082P04LogK : Rat) * L2.hi)) = N3.frac (2817327258301658931645989862606569743219782125016387582640658927506797126232353614023643643544736356954966015522841970107591981050447860455691582246422166312156499776151691) (2797077681383863094975089171410586577745068634509010991906169530432483215113527872559033359236892749666368419337774778039878203717073096969305633325056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2797077681383863094975089171410586577745068634509010991906169530432483215113527872559033359236892749666368419337774778039878203717073096969305633325056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1107471592912 : Int) * 2797077681383863094975089171410586577745068634509010991906169530432483215113527872559033359236892749666368419337774778039878203717073096969305633325056000000000000000000000 ≤ (2817327254252474506897382963463586016299800283336807479256410372249794647463237700553461105169889402791900228305515023486821514681010445539375257091809090065460625325907829 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36392830492133930973668448366788242896064148304413366640565604554687311884067747021084055298049094125836102696843562279494300519537918038741092904930547323767568732258304 rfl
  have hInt115 : (2817327254252474506897382963463586016299800283336807479256410372249794647463237700553461105169889402791900228305515023486821514681010445539375257091809090065460625325907829 : Int) * 1099511627776 < ((1107471592912 : Int)+1) * 2797077681383863094975089171410586577745068634509010991906169530432483215113527872559033359236892749666368419337774778039878203717073096969305633325056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2760684850891729164001420723043798334849004486204597625265603925877795903229460125537949303938843655540532316640931215760383903197535178930564540420125452676232431267741695 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G014082P04LogY * q11EdgeS001G014082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G014082P04LogY) * q11EdgeS001G014082P04LogP6) / ((1 : Rat) - (q11EdgeS001G014082P04LogY ^ 2))))) + ((q11EdgeS001G014082P04LogK : Rat) * L2.lo))) = N3.frac (1107471592912) 1099511627776 := root129_rdn_cert (1107471592912 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2797077681383863094975089171410586577745068634509010991906169530432483215113527872559033359236892749666368419337774778039878203717073096969305633325056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1107471594504 : Int)-1) * 2797077681383863094975089171410586577745068634509010991906169530432483215113527872559033359236892749666368419337774778039878203717073096969305633325056000000000000000000000 < (2817327258301658931645989862606569743219782125016387582640658927506797126232353614023643643544736356954966015522841970107591981050447860455691582246422166312156499776151691 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2011159769332901090652693689391848695969307936665420633127920140371410962286790113978569736109807816831685486888369749960069238652706132344596812200216005735125396504969215 rfl
  have hInt119 : (2817327258301658931645989862606569743219782125016387582640658927506797126232353614023643643544736356954966015522841970107591981050447860455691582246422166312156499776151691 : Int) * 1099511627776 ≤ (1107471594504 : Int) * 2797077681383863094975089171410586577745068634509010991906169530432483215113527872559033359236892749666368419337774778039878203717073096969305633325056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 785917912050962004322395482018737881775760697843590358778249390061072252826737758580463623127084932834682932449405028079808965064366964624708821124839994264874603495030784 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G014082P04LogY * q11EdgeS001G014082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G014082P04LogY) * q11EdgeS001G014082P04LogP6) / ((1 : Rat) - (q11EdgeS001G014082P04LogY ^ 2))))) + ((q11EdgeS001G014082P04LogUp - q11EdgeS001G014082P04LogDown) / q11EdgeS001G014082P04LogDown)) + ((q11EdgeS001G014082P04LogK : Rat) * L2.hi))) = N3.frac (1107471594504) 1099511627776 := root129_rup_cert (1107471594504 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G014082P04LogPositive.lo = N3.frac (69216974557) (68719476736) := rfl
  have hBridge122 : q11EdgeS001G014082P04LogPositive.hi = N3.frac (138433949313) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1107471592912 : Int) * 68719476736 = (69216974557 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G014082P04LogY * q11EdgeS001G014082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G014082P04LogY) * q11EdgeS001G014082P04LogP6) / ((1 : Rat) - (q11EdgeS001G014082P04LogY ^ 2))))) + ((q11EdgeS001G014082P04LogK : Rat) * L2.lo))) = q11EdgeS001G014082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1107471594504 : Int) * 137438953472 = (138433949313 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G014082P04LogY * q11EdgeS001G014082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G014082P04LogY) * q11EdgeS001G014082P04LogP6) / ((1 : Rat) - (q11EdgeS001G014082P04LogY ^ 2))))) + ((q11EdgeS001G014082P04LogUp - q11EdgeS001G014082P04LogDown) / q11EdgeS001G014082P04LogDown)) + ((q11EdgeS001G014082P04LogK : Rat) * L2.hi))) = q11EdgeS001G014082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G014082P04LogValue : QI := ⟨((69216974557 : Rat) / 68719476736), ((138433949313 : Rat) / 137438953472)⟩
theorem q11EdgeS001G014082P04LogValue_exact : logI q11EdgeS001G014082P04LogArgument = q11EdgeS001G014082P04LogValue := by
  refine q11LogI082_exact q11EdgeS001G014082P04LogArgument q11EdgeS001G014082P04LogK q11EdgeS001G014082P04LogPositive q11EdgeS001G014082P04LogValue q11EdgeS001G014082P04LogK_exact q11EdgeS001G014082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P04LogArgument = N3.frac (429315679014151430134036767888957392521) (156797152873339593881901886338025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (156797152873339593881901886338025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156797152873339593881901886338024999999 rfl
  have hInt7 : (0 : Int) * 156797152873339593881901886338025000000 < (429315679014151430134036767888957392521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 429315679014151430134036767888957392520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G014082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G014082P04LogPositive.lo = N3.frac (69216974557) (68719476736) := rfl
  have hBridge10 : q11EdgeS001G014082P04LogPositive.hi = N3.frac (138433949313) (137438953472) := rfl
  have hBridge11 : q11EdgeS001G014082P04LogValue.lo = N3.frac (69216974557) (68719476736) := rfl
  have hBridge12 : q11EdgeS001G014082P04LogValue.hi = N3.frac (138433949313) (137438953472) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (69216974557 : Int) * 68719476736 = (69216974557 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS001G014082P04LogPositive.lo = q11EdgeS001G014082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (138433949313 : Int) * 137438953472 = (138433949313 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS001G014082P04LogPositive.hi = q11EdgeS001G014082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G014082P04AtanMagnitude : Rat := ((20685315337108534211 : Rat) / 1197250357500000000)
def q11EdgeS001G014082P04AtanReduced : Rat := ((1197250357500000000 : Rat) / 20685315337108534211)
def q11EdgeS001G014082P04AtanRatio : Rat := ((1197250357500000000 : Rat) / 20685315337108534211)
def q11EdgeS001G014082P04AtanDown : Rat := ((31819449401 : Rat) / 549755813888)
def q11EdgeS001G014082P04AtanUp : Rat := ((63638898803 : Rat) / 1099511627776)
def q11EdgeS001G014082P04AtanIndex : Nat := 0
theorem q11EdgeS001G014082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G014082P04AtanArgument = q11EdgeS001G014082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G014082P04AtanArgument = N3.frac (20685315337108534211) (1197250357500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1197250357500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197250357499999999 rfl
  have hInt5 : (0 : Int) * 1197250357500000000 ≤ (20685315337108534211 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20685315337108534211 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G014082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G014082P04AtanMagnitude = N3.frac (20685315337108534211) (1197250357500000000) := rfl
  have hInt8 : (1197250357500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1197250357500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (20685315337108534211 : Int) * 1197250357500000000 = (20685315337108534211 : Int) * 1197250357500000000 := rfl
  have hBridge11 : q11EdgeS001G014082P04AtanArgument = q11EdgeS001G014082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G014082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G014082P04AtanMagnitude = q11EdgeS001G014082P04AtanReduced := by
  have hBridge1 : q11EdgeS001G014082P04AtanMagnitude = N3.frac (20685315337108534211) (1197250357500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1197250357500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197250357499999999 rfl
  have hInt5 : (1 : Int) * 1197250357500000000 < (20685315337108534211 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19488064979608534210 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G014082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1197250357500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20685315337108534211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (20685315337108534211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1197250357500000000 * (20685315337108534211 : Int) = (1197250357500000000 : Int) * 1 * (20685315337108534211 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G014082P04AtanMagnitude) = N3.frac (1197250357500000000) (20685315337108534211) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G014082P04AtanReduced = N3.frac (1197250357500000000) (20685315337108534211) := rfl
  have hInt14 : (20685315337108534211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (20685315337108534211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1197250357500000000 : Int) * 20685315337108534211 = (1197250357500000000 : Int) * 20685315337108534211 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G014082P04AtanMagnitude) = q11EdgeS001G014082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G014082P04AtanIndex_exact : atIdx q11EdgeS001G014082P04AtanReduced = q11EdgeS001G014082P04AtanIndex := by
  have hBridge1 : q11EdgeS001G014082P04AtanReduced = N3.frac (1197250357500000000) (20685315337108534211) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (20685315337108534211 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20685315337108534210 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1197250357500000000 : Int) * 8 < (1 : Int) * 20685315337108534211 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11107312477108534210 rfl
  have hBridge13 : q11EdgeS001G014082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G014082P04AtanIndex]
theorem q11EdgeS001G014082P04AtanRatio_exact : (q11EdgeS001G014082P04AtanReduced - (q11EdgeS001G014082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G014082P04AtanReduced * ((q11EdgeS001G014082P04AtanIndex : Rat) / 4)) = q11EdgeS001G014082P04AtanRatio := by
  have hBridge1 : q11EdgeS001G014082P04AtanReduced = N3.frac (1197250357500000000) (20685315337108534211) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G014082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G014082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G014082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G014082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (20685315337108534211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20685315337108534211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1197250357500000000 : Int) * 1 - (0 : Int) * 20685315337108534211) * (20685315337108534211 : Int) = (1197250357500000000 : Int) * 20685315337108534211 * 1 := rfl
  have hBridge16 : (q11EdgeS001G014082P04AtanReduced - ((q11EdgeS001G014082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1197250357500000000) (20685315337108534211) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (20685315337108534211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1197250357500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 20685315337108534211 * 1 := rfl
  have hBridge22 : (q11EdgeS001G014082P04AtanReduced * ((q11EdgeS001G014082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G014082P04AtanReduced * ((q11EdgeS001G014082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (20685315337108534211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20685315337108534211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1197250357500000000 : Int) * 1 * (20685315337108534211 : Int) = (1197250357500000000 : Int) * 20685315337108534211 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G014082P04AtanReduced - ((q11EdgeS001G014082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G014082P04AtanReduced * ((q11EdgeS001G014082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1197250357500000000) (20685315337108534211) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G014082P04AtanRatio = N3.frac (1197250357500000000) (20685315337108534211) := rfl
  have hInt35 : (20685315337108534211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (20685315337108534211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1197250357500000000 : Int) * 20685315337108534211 = (1197250357500000000 : Int) * 20685315337108534211 := rfl
  have hBridge38 : ((q11EdgeS001G014082P04AtanReduced - ((q11EdgeS001G014082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G014082P04AtanReduced * ((q11EdgeS001G014082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G014082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G014082P04AtanDown_exact : rdn q11EdgeS001G014082P04AtanRatio = q11EdgeS001G014082P04AtanDown := by
  have hBridge1 : q11EdgeS001G014082P04AtanRatio = N3.frac (1197250357500000000) (20685315337108534211) := rfl
  have hInt2 : 0 < (20685315337108534211 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (63638898802 : Int) * 20685315337108534211 ≤ (1197250357500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4514405975616084778 rfl
  have hInt4 : (1197250357500000000 : Int) * 1099511627776 < ((63638898802 : Int)+1) * 20685315337108534211 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16170909361492449432 rfl
  have hBridge5 : (rdn q11EdgeS001G014082P04AtanRatio) = N3.frac (63638898802) 1099511627776 := root129_rdn_cert (63638898802 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G014082P04AtanDown = N3.frac (31819449401) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (63638898802 : Int) * 549755813888 = (31819449401 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G014082P04AtanRatio) = q11EdgeS001G014082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G014082P04AtanUp_exact : rup q11EdgeS001G014082P04AtanRatio = q11EdgeS001G014082P04AtanUp := by
  have hBridge1 : q11EdgeS001G014082P04AtanRatio = N3.frac (1197250357500000000) (20685315337108534211) := rfl
  have hInt2 : 0 < (20685315337108534211 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((63638898803 : Int)-1) * 20685315337108534211 < (1197250357500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4514405975616084777 rfl
  have hInt4 : (1197250357500000000 : Int) * 1099511627776 ≤ (63638898803 : Int) * 20685315337108534211 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16170909361492449433 rfl
  have hBridge5 : (rup q11EdgeS001G014082P04AtanRatio) = N3.frac (63638898803) 1099511627776 := root129_rup_cert (63638898803 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G014082P04AtanUp = N3.frac (63638898803) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (63638898803 : Int) * 1099511627776 = (63638898803 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G014082P04AtanRatio) = q11EdgeS001G014082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G014082P04AtanH0 : Rat := ((8728051242609674304015847428017641891193118257011289387159648991173494497597344828725168440576326369272709324959015991797 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G014082P04AtanH1 : Rat := ((9617648636614755570406906760024478666526560683066111999304676409241403061984633252092828316099963 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G014082P04AtanH2 : Rat := ((19085980453971891596945084359487116207512480560503846279002915843314231317 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G014082P04AtanH3 : Rat := ((9019543770007339669235921722825978393691744630239 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G014082P04AtanH4 : Rat := ((3315433707698585037112775 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G014082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G014082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G014082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G014082P04AtanP1 : Rat := ((1012477360182799258801 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G014082P04AtanP2 : Rat := ((1025110404882729821955002059738194975957601 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G014082P04AtanP3 : Rat := ((1037901076631586821928026547017203013717385698128031478002096401 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G014082P04AtanP4 : Rat := ((1050851342198834265593492401126816008476018546046107794149702725929961118426949675201 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G014082P04AtanP5 : Rat := ((1063963192894027158769620936789671284762544624366319181496872654675885320422051495887561333050070490694001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G014082P04AtanP6 : Rat := ((1077238644873007060531940209044583912025072591447629080420164584348649339857909847801916357268715629548747090637025750897152801 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G014082P04AtanH6_exact : hsum (-q11EdgeS001G014082P04AtanDown ^ 2) 6 0 = q11EdgeS001G014082P04AtanH6 := by
  have hBridge1 : q11EdgeS001G014082P04AtanDown = N3.frac (31819449401) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31819449401 : Int) * (31819449401 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1012477360182799258801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G014082P04AtanDown * q11EdgeS001G014082P04AtanDown) = N3.frac (1012477360182799258801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P04AtanDown ^ 2) = (q11EdgeS001G014082P04AtanDown * q11EdgeS001G014082P04AtanDown) := pow_two q11EdgeS001G014082P04AtanDown
  have hBridge8 : (q11EdgeS001G014082P04AtanDown ^ 2) = N3.frac (1012477360182799258801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P04AtanDown ^ 2)) = N3.frac (-1012477360182799258801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1012477360182799258801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G014082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G014082P04AtanH5_exact : hsum (-q11EdgeS001G014082P04AtanDown ^ 2) 5 1 = q11EdgeS001G014082P04AtanH5 := by
  have hBridge1 : q11EdgeS001G014082P04AtanDown = N3.frac (31819449401) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31819449401 : Int) * (31819449401 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1012477360182799258801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G014082P04AtanDown * q11EdgeS001G014082P04AtanDown) = N3.frac (1012477360182799258801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P04AtanDown ^ 2) = (q11EdgeS001G014082P04AtanDown * q11EdgeS001G014082P04AtanDown) := pow_two q11EdgeS001G014082P04AtanDown
  have hBridge8 : (q11EdgeS001G014082P04AtanDown ^ 2) = N3.frac (1012477360182799258801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P04AtanDown ^ 2)) = N3.frac (-1012477360182799258801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1012477360182799258801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1012477360182799258801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G014082P04AtanDown ^ 2)) * q11EdgeS001G014082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G014082P04AtanDown ^ 2)) * q11EdgeS001G014082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G014082P04AtanDown ^ 2)) * q11EdgeS001G014082P04AtanH6)) = q11EdgeS001G014082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082P04AtanDown ^ 2) 5 0 q11EdgeS001G014082P04AtanH6 q11EdgeS001G014082P04AtanH5 q11EdgeS001G014082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5a626720fd4e5b6b : q11EdgeS001G014082P04AtanH4 = N3.frac (3315433707698585037112775) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G014082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P04AtanH4_exact : hsum (-q11EdgeS001G014082P04AtanDown ^ 2) 4 2 = q11EdgeS001G014082P04AtanH4 := by
  have hBridge1 : q11EdgeS001G014082P04AtanDown = N3.frac (31819449401) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31819449401 : Int) * (31819449401 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1012477360182799258801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G014082P04AtanDown * q11EdgeS001G014082P04AtanDown) = N3.frac (1012477360182799258801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P04AtanDown ^ 2) = (q11EdgeS001G014082P04AtanDown * q11EdgeS001G014082P04AtanDown) := pow_two q11EdgeS001G014082P04AtanDown
  have hBridge8 : (q11EdgeS001G014082P04AtanDown ^ 2) = N3.frac (1012477360182799258801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P04AtanDown ^ 2)) = N3.frac (-1012477360182799258801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1012477360182799258801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P04AtanH4 = N3.frac (3315433707698585037112775) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5a626720fd4e5b6b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1012477360182799258801 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1012477360182799258801 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G014082P04AtanDown ^ 2)) * q11EdgeS001G014082P04AtanH5) = N3.frac (-1012477360182799258801) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1012477360182799258801 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3315433707698585037112775 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G014082P04AtanDown ^ 2)) * q11EdgeS001G014082P04AtanH5)) = N3.frac (3315433707698585037112775) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3315433707698585037112775 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3315433707698585037112775 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G014082P04AtanDown ^ 2)) * q11EdgeS001G014082P04AtanH5)) = q11EdgeS001G014082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082P04AtanDown ^ 2) 4 1 q11EdgeS001G014082P04AtanH5 q11EdgeS001G014082P04AtanH4 q11EdgeS001G014082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9a68eb7a371a7b79 : q11EdgeS001G014082P04AtanH3 = N3.frac (9019543770007339669235921722825978393691744630239) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G014082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P04AtanH3_exact : hsum (-q11EdgeS001G014082P04AtanDown ^ 2) 3 3 = q11EdgeS001G014082P04AtanH3 := by
  have hBridge1 : q11EdgeS001G014082P04AtanDown = N3.frac (31819449401) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31819449401 : Int) * (31819449401 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1012477360182799258801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G014082P04AtanDown * q11EdgeS001G014082P04AtanDown) = N3.frac (1012477360182799258801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P04AtanDown ^ 2) = (q11EdgeS001G014082P04AtanDown * q11EdgeS001G014082P04AtanDown) := pow_two q11EdgeS001G014082P04AtanDown
  have hBridge8 : (q11EdgeS001G014082P04AtanDown ^ 2) = N3.frac (1012477360182799258801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P04AtanDown ^ 2)) = N3.frac (-1012477360182799258801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1012477360182799258801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P04AtanH3 = N3.frac (9019543770007339669235921722825978393691744630239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9a68eb7a371a7b79
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082P04AtanH4 = N3.frac (3315433707698585037112775) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5a626720fd4e5b6b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1012477360182799258801 : Int) * (3315433707698585037112775 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-3356801568231733878482597086574684347048282775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082P04AtanDown ^ 2)) * q11EdgeS001G014082P04AtanH4) = N3.frac (-3356801568231733878482597086574684347048282775) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-3356801568231733878482597086574684347048282775 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9019543770007339669235921722825978393691744630239 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G014082P04AtanDown ^ 2)) * q11EdgeS001G014082P04AtanH4)) = N3.frac (9019543770007339669235921722825978393691744630239) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9019543770007339669235921722825978393691744630239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9019543770007339669235921722825978393691744630239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G014082P04AtanDown ^ 2)) * q11EdgeS001G014082P04AtanH4)) = q11EdgeS001G014082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082P04AtanDown ^ 2) 3 2 q11EdgeS001G014082P04AtanH4 q11EdgeS001G014082P04AtanH3 q11EdgeS001G014082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_61c061c9c43b8a92 : q11EdgeS001G014082P04AtanH2 = N3.frac (19085980453971891596945084359487116207512480560503846279002915843314231317) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G014082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P04AtanH2_exact : hsum (-q11EdgeS001G014082P04AtanDown ^ 2) 2 4 = q11EdgeS001G014082P04AtanH2 := by
  have hBridge1 : q11EdgeS001G014082P04AtanDown = N3.frac (31819449401) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31819449401 : Int) * (31819449401 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1012477360182799258801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G014082P04AtanDown * q11EdgeS001G014082P04AtanDown) = N3.frac (1012477360182799258801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P04AtanDown ^ 2) = (q11EdgeS001G014082P04AtanDown * q11EdgeS001G014082P04AtanDown) := pow_two q11EdgeS001G014082P04AtanDown
  have hBridge8 : (q11EdgeS001G014082P04AtanDown ^ 2) = N3.frac (1012477360182799258801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P04AtanDown ^ 2)) = N3.frac (-1012477360182799258801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1012477360182799258801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P04AtanH2 = N3.frac (19085980453971891596945084359487116207512480560503846279002915843314231317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_61c061c9c43b8a92
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082P04AtanH3 = N3.frac (9019543770007339669235921722825978393691744630239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9a68eb7a371a7b79
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1012477360182799258801 : Int) * (9019543770007339669235921722825978393691744630239 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-9132083866310244364811778148959669336398702070493050381520261011483439 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082P04AtanDown ^ 2)) * q11EdgeS001G014082P04AtanH3) = N3.frac (-9132083866310244364811778148959669336398702070493050381520261011483439) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-9132083866310244364811778148959669336398702070493050381520261011483439 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19085980453971891596945084359487116207512480560503846279002915843314231317 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G014082P04AtanDown ^ 2)) * q11EdgeS001G014082P04AtanH3)) = N3.frac (19085980453971891596945084359487116207512480560503846279002915843314231317) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19085980453971891596945084359487116207512480560503846279002915843314231317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19085980453971891596945084359487116207512480560503846279002915843314231317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G014082P04AtanDown ^ 2)) * q11EdgeS001G014082P04AtanH3)) = q11EdgeS001G014082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082P04AtanDown ^ 2) 2 3 q11EdgeS001G014082P04AtanH3 q11EdgeS001G014082P04AtanH2 q11EdgeS001G014082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_062c681d91b53824 : q11EdgeS001G014082P04AtanH1 = N3.frac (9617648636614755570406906760024478666526560683066111999304676409241403061984633252092828316099963) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G014082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P04AtanH1_exact : hsum (-q11EdgeS001G014082P04AtanDown ^ 2) 1 5 = q11EdgeS001G014082P04AtanH1 := by
  have hBridge1 : q11EdgeS001G014082P04AtanDown = N3.frac (31819449401) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31819449401 : Int) * (31819449401 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1012477360182799258801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G014082P04AtanDown * q11EdgeS001G014082P04AtanDown) = N3.frac (1012477360182799258801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P04AtanDown ^ 2) = (q11EdgeS001G014082P04AtanDown * q11EdgeS001G014082P04AtanDown) := pow_two q11EdgeS001G014082P04AtanDown
  have hBridge8 : (q11EdgeS001G014082P04AtanDown ^ 2) = N3.frac (1012477360182799258801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P04AtanDown ^ 2)) = N3.frac (-1012477360182799258801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1012477360182799258801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P04AtanH1 = N3.frac (9617648636614755570406906760024478666526560683066111999304676409241403061984633252092828316099963) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_062c681d91b53824
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082P04AtanH2 = N3.frac (19085980453971891596945084359487116207512480560503846279002915843314231317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_61c061c9c43b8a92
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1012477360182799258801 : Int) * (19085980453971891596945084359487116207512480560503846279002915843314231317 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-19324123106537965398757578357680288028610111160192490104827719800252341439741104456082662070917 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082P04AtanDown ^ 2)) * q11EdgeS001G014082P04AtanH2) = N3.frac (-19324123106537965398757578357680288028610111160192490104827719800252341439741104456082662070917) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-19324123106537965398757578357680288028610111160192490104827719800252341439741104456082662070917 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9617648636614755570406906760024478666526560683066111999304676409241403061984633252092828316099963 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G014082P04AtanDown ^ 2)) * q11EdgeS001G014082P04AtanH2)) = N3.frac (9617648636614755570406906760024478666526560683066111999304676409241403061984633252092828316099963) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9617648636614755570406906760024478666526560683066111999304676409241403061984633252092828316099963 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9617648636614755570406906760024478666526560683066111999304676409241403061984633252092828316099963 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G014082P04AtanDown ^ 2)) * q11EdgeS001G014082P04AtanH2)) = q11EdgeS001G014082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082P04AtanDown ^ 2) 1 4 q11EdgeS001G014082P04AtanH2 q11EdgeS001G014082P04AtanH1 q11EdgeS001G014082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e1c6dd9ce7380420 : q11EdgeS001G014082P04AtanH0 = N3.frac (8728051242609674304015847428017641891193118257011289387159648991173494497597344828725168440576326369272709324959015991797) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G014082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P04AtanH0_exact : hsum (-q11EdgeS001G014082P04AtanDown ^ 2) 0 6 = q11EdgeS001G014082P04AtanH0 := by
  have hBridge1 : q11EdgeS001G014082P04AtanDown = N3.frac (31819449401) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31819449401 : Int) * (31819449401 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1012477360182799258801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G014082P04AtanDown * q11EdgeS001G014082P04AtanDown) = N3.frac (1012477360182799258801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P04AtanDown ^ 2) = (q11EdgeS001G014082P04AtanDown * q11EdgeS001G014082P04AtanDown) := pow_two q11EdgeS001G014082P04AtanDown
  have hBridge8 : (q11EdgeS001G014082P04AtanDown ^ 2) = N3.frac (1012477360182799258801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P04AtanDown ^ 2)) = N3.frac (-1012477360182799258801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1012477360182799258801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P04AtanH0 = N3.frac (8728051242609674304015847428017641891193118257011289387159648991173494497597344828725168440576326369272709324959015991797) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e1c6dd9ce7380420
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082P04AtanH1 = N3.frac (9617648636614755570406906760024478666526560683066111999304676409241403061984633252092828316099963) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_062c681d91b53824
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1012477360182799258801 : Int) * (9617648636614755570406906760024478666526560683066111999304676409241403061984633252092828316099963 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-9737651502765406099152504590205906221364723607128065924564554152036762449876596462059244106952523232568498171423524363 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082P04AtanDown ^ 2)) * q11EdgeS001G014082P04AtanH1) = N3.frac (-9737651502765406099152504590205906221364723607128065924564554152036762449876596462059244106952523232568498171423524363) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-9737651502765406099152504590205906221364723607128065924564554152036762449876596462059244106952523232568498171423524363 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8728051242609674304015847428017641891193118257011289387159648991173494497597344828725168440576326369272709324959015991797 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G014082P04AtanDown ^ 2)) * q11EdgeS001G014082P04AtanH1)) = N3.frac (8728051242609674304015847428017641891193118257011289387159648991173494497597344828725168440576326369272709324959015991797) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8728051242609674304015847428017641891193118257011289387159648991173494497597344828725168440576326369272709324959015991797 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8728051242609674304015847428017641891193118257011289387159648991173494497597344828725168440576326369272709324959015991797 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G014082P04AtanDown ^ 2)) * q11EdgeS001G014082P04AtanH1)) = q11EdgeS001G014082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082P04AtanDown ^ 2) 0 5 q11EdgeS001G014082P04AtanH1 q11EdgeS001G014082P04AtanH0 q11EdgeS001G014082P04AtanH1_exact hBridge33
theorem q11EdgeS001G014082P04AtanP0_exact : (q11EdgeS001G014082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G014082P04AtanP0 := by
  have hBridge1 : q11EdgeS001G014082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G014082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5e6d655dc7b47a83 : q11EdgeS001G014082P04AtanP1 = N3.frac (1012477360182799258801) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G014082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P04AtanP1_exact : (q11EdgeS001G014082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G014082P04AtanP1 := by
  have hBridge1 : q11EdgeS001G014082P04AtanP1 = N3.frac (1012477360182799258801) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5e6d655dc7b47a83
  have hBridge2 : q11EdgeS001G014082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G014082P04AtanDown = N3.frac (31819449401) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31819449401 : Int) * (31819449401 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1012477360182799258801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G014082P04AtanDown * q11EdgeS001G014082P04AtanDown) = N3.frac (1012477360182799258801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P04AtanDown ^ 2) = (q11EdgeS001G014082P04AtanDown * q11EdgeS001G014082P04AtanDown) := pow_two q11EdgeS001G014082P04AtanDown
  have hBridge10 : (q11EdgeS001G014082P04AtanDown ^ 2) = N3.frac (1012477360182799258801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1012477360182799258801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1012477360182799258801 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P04AtanP0 * (q11EdgeS001G014082P04AtanDown ^ 2)) = N3.frac (1012477360182799258801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1012477360182799258801 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1012477360182799258801 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082P04AtanP0 * (q11EdgeS001G014082P04AtanDown ^ 2)) = q11EdgeS001G014082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P04AtanDown ^ 2) 0 q11EdgeS001G014082P04AtanP0 q11EdgeS001G014082P04AtanP1 q11EdgeS001G014082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1d3677b532badf17 : q11EdgeS001G014082P04AtanP2 = N3.frac (1025110404882729821955002059738194975957601) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G014082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P04AtanP2_exact : (q11EdgeS001G014082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G014082P04AtanP2 := by
  have hBridge1 : q11EdgeS001G014082P04AtanP2 = N3.frac (1025110404882729821955002059738194975957601) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1d3677b532badf17
  have hBridge2 : q11EdgeS001G014082P04AtanP1 = N3.frac (1012477360182799258801) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5e6d655dc7b47a83
  have hBridge3 : q11EdgeS001G014082P04AtanDown = N3.frac (31819449401) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31819449401 : Int) * (31819449401 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1012477360182799258801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G014082P04AtanDown * q11EdgeS001G014082P04AtanDown) = N3.frac (1012477360182799258801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P04AtanDown ^ 2) = (q11EdgeS001G014082P04AtanDown * q11EdgeS001G014082P04AtanDown) := pow_two q11EdgeS001G014082P04AtanDown
  have hBridge10 : (q11EdgeS001G014082P04AtanDown ^ 2) = N3.frac (1012477360182799258801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1012477360182799258801 : Int) * (1012477360182799258801 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1025110404882729821955002059738194975957601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P04AtanP1 * (q11EdgeS001G014082P04AtanDown ^ 2)) = N3.frac (1025110404882729821955002059738194975957601) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1025110404882729821955002059738194975957601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1025110404882729821955002059738194975957601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082P04AtanP1 * (q11EdgeS001G014082P04AtanDown ^ 2)) = q11EdgeS001G014082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P04AtanDown ^ 2) 1 q11EdgeS001G014082P04AtanP1 q11EdgeS001G014082P04AtanP2 q11EdgeS001G014082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6918e020c2c5e1d1 : q11EdgeS001G014082P04AtanP3 = N3.frac (1037901076631586821928026547017203013717385698128031478002096401) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G014082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P04AtanP3_exact : (q11EdgeS001G014082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G014082P04AtanP3 := by
  have hBridge1 : q11EdgeS001G014082P04AtanP3 = N3.frac (1037901076631586821928026547017203013717385698128031478002096401) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6918e020c2c5e1d1
  have hBridge2 : q11EdgeS001G014082P04AtanP2 = N3.frac (1025110404882729821955002059738194975957601) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1d3677b532badf17
  have hBridge3 : q11EdgeS001G014082P04AtanDown = N3.frac (31819449401) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31819449401 : Int) * (31819449401 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1012477360182799258801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G014082P04AtanDown * q11EdgeS001G014082P04AtanDown) = N3.frac (1012477360182799258801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P04AtanDown ^ 2) = (q11EdgeS001G014082P04AtanDown * q11EdgeS001G014082P04AtanDown) := pow_two q11EdgeS001G014082P04AtanDown
  have hBridge10 : (q11EdgeS001G014082P04AtanDown ^ 2) = N3.frac (1012477360182799258801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1025110404882729821955002059738194975957601 : Int) * (1012477360182799258801 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1037901076631586821928026547017203013717385698128031478002096401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P04AtanP2 * (q11EdgeS001G014082P04AtanDown ^ 2)) = N3.frac (1037901076631586821928026547017203013717385698128031478002096401) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1037901076631586821928026547017203013717385698128031478002096401 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1037901076631586821928026547017203013717385698128031478002096401 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082P04AtanP2 * (q11EdgeS001G014082P04AtanDown ^ 2)) = q11EdgeS001G014082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P04AtanDown ^ 2) 2 q11EdgeS001G014082P04AtanP2 q11EdgeS001G014082P04AtanP3 q11EdgeS001G014082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_68f4369af1dc6580 : q11EdgeS001G014082P04AtanP4 = N3.frac (1050851342198834265593492401126816008476018546046107794149702725929961118426949675201) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G014082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P04AtanP4_exact : (q11EdgeS001G014082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G014082P04AtanP4 := by
  have hBridge1 : q11EdgeS001G014082P04AtanP4 = N3.frac (1050851342198834265593492401126816008476018546046107794149702725929961118426949675201) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_68f4369af1dc6580
  have hBridge2 : q11EdgeS001G014082P04AtanP3 = N3.frac (1037901076631586821928026547017203013717385698128031478002096401) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6918e020c2c5e1d1
  have hBridge3 : q11EdgeS001G014082P04AtanDown = N3.frac (31819449401) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31819449401 : Int) * (31819449401 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1012477360182799258801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G014082P04AtanDown * q11EdgeS001G014082P04AtanDown) = N3.frac (1012477360182799258801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P04AtanDown ^ 2) = (q11EdgeS001G014082P04AtanDown * q11EdgeS001G014082P04AtanDown) := pow_two q11EdgeS001G014082P04AtanDown
  have hBridge10 : (q11EdgeS001G014082P04AtanDown ^ 2) = N3.frac (1012477360182799258801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1037901076631586821928026547017203013717385698128031478002096401 : Int) * (1012477360182799258801 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1050851342198834265593492401126816008476018546046107794149702725929961118426949675201 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P04AtanP3 * (q11EdgeS001G014082P04AtanDown ^ 2)) = N3.frac (1050851342198834265593492401126816008476018546046107794149702725929961118426949675201) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1050851342198834265593492401126816008476018546046107794149702725929961118426949675201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1050851342198834265593492401126816008476018546046107794149702725929961118426949675201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082P04AtanP3 * (q11EdgeS001G014082P04AtanDown ^ 2)) = q11EdgeS001G014082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P04AtanDown ^ 2) 3 q11EdgeS001G014082P04AtanP3 q11EdgeS001G014082P04AtanP4 q11EdgeS001G014082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_21ea6d312497a7f6 : q11EdgeS001G014082P04AtanP5 = N3.frac (1063963192894027158769620936789671284762544624366319181496872654675885320422051495887561333050070490694001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G014082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P04AtanP5_exact : (q11EdgeS001G014082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G014082P04AtanP5 := by
  have hBridge1 : q11EdgeS001G014082P04AtanP5 = N3.frac (1063963192894027158769620936789671284762544624366319181496872654675885320422051495887561333050070490694001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_21ea6d312497a7f6
  have hBridge2 : q11EdgeS001G014082P04AtanP4 = N3.frac (1050851342198834265593492401126816008476018546046107794149702725929961118426949675201) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_68f4369af1dc6580
  have hBridge3 : q11EdgeS001G014082P04AtanDown = N3.frac (31819449401) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31819449401 : Int) * (31819449401 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1012477360182799258801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G014082P04AtanDown * q11EdgeS001G014082P04AtanDown) = N3.frac (1012477360182799258801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P04AtanDown ^ 2) = (q11EdgeS001G014082P04AtanDown * q11EdgeS001G014082P04AtanDown) := pow_two q11EdgeS001G014082P04AtanDown
  have hBridge10 : (q11EdgeS001G014082P04AtanDown ^ 2) = N3.frac (1012477360182799258801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1050851342198834265593492401126816008476018546046107794149702725929961118426949675201 : Int) * (1012477360182799258801 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1063963192894027158769620936789671284762544624366319181496872654675885320422051495887561333050070490694001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P04AtanP4 * (q11EdgeS001G014082P04AtanDown ^ 2)) = N3.frac (1063963192894027158769620936789671284762544624366319181496872654675885320422051495887561333050070490694001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1063963192894027158769620936789671284762544624366319181496872654675885320422051495887561333050070490694001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1063963192894027158769620936789671284762544624366319181496872654675885320422051495887561333050070490694001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082P04AtanP4 * (q11EdgeS001G014082P04AtanDown ^ 2)) = q11EdgeS001G014082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P04AtanDown ^ 2) 4 q11EdgeS001G014082P04AtanP4 q11EdgeS001G014082P04AtanP5 q11EdgeS001G014082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8819149d7c176d2f : q11EdgeS001G014082P04AtanP6 = N3.frac (1077238644873007060531940209044583912025072591447629080420164584348649339857909847801916357268715629548747090637025750897152801) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G014082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P04AtanP6_exact : (q11EdgeS001G014082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G014082P04AtanP6 := by
  have hBridge1 : q11EdgeS001G014082P04AtanP6 = N3.frac (1077238644873007060531940209044583912025072591447629080420164584348649339857909847801916357268715629548747090637025750897152801) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8819149d7c176d2f
  have hBridge2 : q11EdgeS001G014082P04AtanP5 = N3.frac (1063963192894027158769620936789671284762544624366319181496872654675885320422051495887561333050070490694001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_21ea6d312497a7f6
  have hBridge3 : q11EdgeS001G014082P04AtanDown = N3.frac (31819449401) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31819449401 : Int) * (31819449401 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1012477360182799258801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G014082P04AtanDown * q11EdgeS001G014082P04AtanDown) = N3.frac (1012477360182799258801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P04AtanDown ^ 2) = (q11EdgeS001G014082P04AtanDown * q11EdgeS001G014082P04AtanDown) := pow_two q11EdgeS001G014082P04AtanDown
  have hBridge10 : (q11EdgeS001G014082P04AtanDown ^ 2) = N3.frac (1012477360182799258801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1063963192894027158769620936789671284762544624366319181496872654675885320422051495887561333050070490694001 : Int) * (1012477360182799258801 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1077238644873007060531940209044583912025072591447629080420164584348649339857909847801916357268715629548747090637025750897152801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P04AtanP5 * (q11EdgeS001G014082P04AtanDown ^ 2)) = N3.frac (1077238644873007060531940209044583912025072591447629080420164584348649339857909847801916357268715629548747090637025750897152801) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1077238644873007060531940209044583912025072591447629080420164584348649339857909847801916357268715629548747090637025750897152801 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1077238644873007060531940209044583912025072591447629080420164584348649339857909847801916357268715629548747090637025750897152801 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082P04AtanP5 * (q11EdgeS001G014082P04AtanDown ^ 2)) = q11EdgeS001G014082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P04AtanDown ^ 2) 5 q11EdgeS001G014082P04AtanP5 q11EdgeS001G014082P04AtanP6 q11EdgeS001G014082P04AtanP5_exact hBridge19
def q11EdgeS001G014082P04AtanSeries : QI := ⟨((1091171368349360543084892544198464421875134035161625811699300884617136612522207583451594797438079693596533714039900894759904732011032765582365291173077767519 : Rat) / (45045 * 2 ^ 507)), ((1091171368366526205851182617659965147927192248532806090801218468342206438628794705400107949224514180946925361643604330311036559822712911857188442695444802209 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G014082P04AtanShifted : QI := ⟨((1091171368349360543084892544198464421875134035161625811699300884617136612522207583451594797438079693596533714039900894759904732011032765582365291173077767519 : Rat) / (45045 * 2 ^ 507)), ((1091171368366526205851182617659965147927192248532806090801218468342206438628794705400107949224514180946925361643604330311036559822712911857188442695444802209 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G014082P04AtanPositive : QI := ⟨((544650765305765340128216118354945085085725436273575971666243417926764364599754780005243447567583878115768832695649101839715134352984317212370002468818327451604093499319971 : Rat) / (859165191650390625 * 2 ^ 507)), ((544650765306092749164102081730387914614425205417693017441491768336120217343087509957885563614035934412274006654262468182580187717758196264530907810307681690290765661493597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G014082P04AtanValue : QI := ⟨((1663540848455 : Rat) / 1099511627776), ((1663540848457 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e043e55bd659c8ad : q11EdgeS001G014082P04AtanSeries.lo = N3.frac (1091171368349360543084892544198464421875134035161625811699300884617136612522207583451594797438079693596533714039900894759904732011032765582365291173077767519) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G014082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a10d117cd3292a69 : q11EdgeS001G014082P04AtanSeries.hi = N3.frac (1091171368366526205851182617659965147927192248532806090801218468342206438628794705400107949224514180946925361643604330311036559822712911857188442695444802209) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G014082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P04AtanSeries_exact : atser q11EdgeS001G014082P04AtanRatio = q11EdgeS001G014082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G014082P04AtanRatio q11EdgeS001G014082P04AtanDown q11EdgeS001G014082P04AtanUp q11EdgeS001G014082P04AtanH0 q11EdgeS001G014082P04AtanP6 q11EdgeS001G014082P04AtanSeries
    q11EdgeS001G014082P04AtanDown_exact q11EdgeS001G014082P04AtanUp_exact q11EdgeS001G014082P04AtanH0_exact q11EdgeS001G014082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P04AtanDown = N3.frac (31819449401) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G014082P04AtanUp = N3.frac (63638898803) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G014082P04AtanH0 = N3.frac (8728051242609674304015847428017641891193118257011289387159648991173494497597344828725168440576326369272709324959015991797) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e1c6dd9ce7380420
  have hBridge7 : q11EdgeS001G014082P04AtanP6 = N3.frac (1077238644873007060531940209044583912025072591447629080420164584348649339857909847801916357268715629548747090637025750897152801) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8819149d7c176d2f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (31819449401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31819449401 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G014082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (31819449401 : Int) * (8728051242609674304015847428017641891193118257011289387159648991173494497597344828725168440576326369272709324959015991797 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (277721784883553706709722148337943345892157373898380036140494750183565703778650629849569508530120492185535015535714275749734472563597 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G014082P04AtanDown * q11EdgeS001G014082P04AtanH0) = N3.frac (277721784883553706709722148337943345892157373898380036140494750183565703778650629849569508530120492185535015535714275749734472563597) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (31819449401 : Int) * (1077238644873007060531940209044583912025072591447629080420164584348649339857909847801916357268715629548747090637025750897152801 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (34277140553338456233311815626051500341780432766919778865845586811774044212300814931752688600946135534684218513470801737805983906384922201 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G014082P04AtanDown * q11EdgeS001G014082P04AtanP6) = N3.frac (34277140553338456233311815626051500341780432766919778865845586811774044212300814931752688600946135534684218513470801737805983906384922201) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34277140553338456233311815626051500341780432766919778865845586811774044212300814931752688600946135534684218513470801737805983906384922201 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (34277140553338456233311815626051500341780432766919778865845586811774044212300814931752688600946135534684218513470801737805983906384922201 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G014082P04AtanDown * q11EdgeS001G014082P04AtanP6) / (13 : Rat)) = N3.frac (34277140553338456233311815626051500341780432766919778865845586811774044212300814931752688600946135534684218513470801737805983906384922201) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((277721784883553706709722148337943345892157373898380036140494750183565703778650629849569508530120492185535015535714275749734472563597 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (34277140553338456233311815626051500341780432766919778865845586811774044212300814931752688600946135534684218513470801737805983906384922201 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1091171368349360543084892544198464421875134035161625811699300884617136612522207583451594797438079693596533714039900894759904732011032765582365291173077767519 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G014082P04AtanDown * q11EdgeS001G014082P04AtanH0) - ((q11EdgeS001G014082P04AtanDown * q11EdgeS001G014082P04AtanP6) / (13 : Rat))) = N3.frac (1091171368349360543084892544198464421875134035161625811699300884617136612522207583451594797438079693596533714039900894759904732011032765582365291173077767519) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((277721784883553706709722148337943345892157373898380036140494750183565703778650629849569508530120492185535015535714275749734472563597 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (34277140553338456233311815626051500341780432766919778865845586811774044212300814931752688600946135534684218513470801737805983906384922201 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1091171368349360780625476578833966118726016323698523180237699959371204152832124189045721188682727170642665718596620150121539030363688808577833762420588620449 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G014082P04AtanDown * q11EdgeS001G014082P04AtanH0) + ((q11EdgeS001G014082P04AtanDown * q11EdgeS001G014082P04AtanP6) / (13 : Rat))) = N3.frac (1091171368349360780625476578833966118726016323698523180237699959371204152832124189045721188682727170642665718596620150121539030363688808577833762420588620449) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((63638898803 : Int) * 549755813888 - (31819449401 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G014082P04AtanUp - q11EdgeS001G014082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1091171368349360780625476578833966118726016323698523180237699959371204152832124189045721188682727170642665718596620150121539030363688808577833762420588620449 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1091171368366526205851182617659965147927192248532806090801218468342206438628794705400107949224514180946925361643604330311036559822712911857188442695444802209 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G014082P04AtanDown * q11EdgeS001G014082P04AtanH0) + ((q11EdgeS001G014082P04AtanDown * q11EdgeS001G014082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G014082P04AtanUp - q11EdgeS001G014082P04AtanDown)) = N3.frac (1091171368366526205851182617659965147927192248532806090801218468342206438628794705400107949224514180946925361643604330311036559822712911857188442695444802209) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G014082P04AtanSeries.lo = N3.frac (1091171368349360543084892544198464421875134035161625811699300884617136612522207583451594797438079693596533714039900894759904732011032765582365291173077767519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e043e55bd659c8ad
  have hBridge52 : q11EdgeS001G014082P04AtanSeries.hi = N3.frac (1091171368366526205851182617659965147927192248532806090801218468342206438628794705400107949224514180946925361643604330311036559822712911857188442695444802209) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a10d117cd3292a69
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1091171368349360543084892544198464421875134035161625811699300884617136612522207583451594797438079693596533714039900894759904732011032765582365291173077767519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1091171368349360543084892544198464421875134035161625811699300884617136612522207583451594797438079693596533714039900894759904732011032765582365291173077767519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G014082P04AtanDown * q11EdgeS001G014082P04AtanH0) - ((q11EdgeS001G014082P04AtanDown * q11EdgeS001G014082P04AtanP6) / (13 : Rat))) = q11EdgeS001G014082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1091171368366526205851182617659965147927192248532806090801218468342206438628794705400107949224514180946925361643604330311036559822712911857188442695444802209 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1091171368366526205851182617659965147927192248532806090801218468342206438628794705400107949224514180946925361643604330311036559822712911857188442695444802209 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G014082P04AtanDown * q11EdgeS001G014082P04AtanH0) + ((q11EdgeS001G014082P04AtanDown * q11EdgeS001G014082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G014082P04AtanUp - q11EdgeS001G014082P04AtanDown)) = q11EdgeS001G014082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4a7901ed36f8de8d : q11EdgeS001G014082P04AtanShifted.lo = N3.frac (1091171368349360543084892544198464421875134035161625811699300884617136612522207583451594797438079693596533714039900894759904732011032765582365291173077767519) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G014082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_be87a4521b73ebd6 : q11EdgeS001G014082P04AtanShifted.hi = N3.frac (1091171368366526205851182617659965147927192248532806090801218468342206438628794705400107949224514180946925361643604330311036559822712911857188442695444802209) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G014082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P04AtanShifted_exact : atanS q11EdgeS001G014082P04AtanReduced = q11EdgeS001G014082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G014082P04AtanReduced q11EdgeS001G014082P04AtanRatio q11EdgeS001G014082P04AtanIndex q11EdgeS001G014082P04AtanSeries q11EdgeS001G014082P04AtanShifted
    q11EdgeS001G014082P04AtanIndex_exact q11EdgeS001G014082P04AtanRatio_exact q11EdgeS001G014082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P04AtanSeries.lo = N3.frac (1091171368349360543084892544198464421875134035161625811699300884617136612522207583451594797438079693596533714039900894759904732011032765582365291173077767519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e043e55bd659c8ad
  have hBridge5 : q11EdgeS001G014082P04AtanSeries.hi = N3.frac (1091171368366526205851182617659965147927192248532806090801218468342206438628794705400107949224514180946925361643604330311036559822712911857188442695444802209) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a10d117cd3292a69
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1091171368349360543084892544198464421875134035161625811699300884617136612522207583451594797438079693596533714039900894759904732011032765582365291173077767519 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1091171368349360543084892544198464421875134035161625811699300884617136612522207583451594797438079693596533714039900894759904732011032765582365291173077767519 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G014082P04AtanSeries.lo) = N3.frac (1091171368349360543084892544198464421875134035161625811699300884617136612522207583451594797438079693596533714039900894759904732011032765582365291173077767519) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1091171368366526205851182617659965147927192248532806090801218468342206438628794705400107949224514180946925361643604330311036559822712911857188442695444802209 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1091171368366526205851182617659965147927192248532806090801218468342206438628794705400107949224514180946925361643604330311036559822712911857188442695444802209 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G014082P04AtanSeries.hi) = N3.frac (1091171368366526205851182617659965147927192248532806090801218468342206438628794705400107949224514180946925361643604330311036559822712911857188442695444802209) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G014082P04AtanShifted.lo = N3.frac (1091171368349360543084892544198464421875134035161625811699300884617136612522207583451594797438079693596533714039900894759904732011032765582365291173077767519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4a7901ed36f8de8d
  have hBridge17 : q11EdgeS001G014082P04AtanShifted.hi = N3.frac (1091171368366526205851182617659965147927192248532806090801218468342206438628794705400107949224514180946925361643604330311036559822712911857188442695444802209) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_be87a4521b73ebd6
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1091171368349360543084892544198464421875134035161625811699300884617136612522207583451594797438079693596533714039900894759904732011032765582365291173077767519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1091171368349360543084892544198464421875134035161625811699300884617136612522207583451594797438079693596533714039900894759904732011032765582365291173077767519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G014082P04AtanSeries.lo) = q11EdgeS001G014082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1091171368366526205851182617659965147927192248532806090801218468342206438628794705400107949224514180946925361643604330311036559822712911857188442695444802209 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1091171368366526205851182617659965147927192248532806090801218468342206438628794705400107949224514180946925361643604330311036559822712911857188442695444802209 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G014082P04AtanSeries.hi) = q11EdgeS001G014082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G014082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_11d47525f37ab5ab : q11EdgeS001G014082P04AtanPositive.lo = N3.frac (544650765305765340128216118354945085085725436273575971666243417926764364599754780005243447567583878115768832695649101839715134352984317212370002468818327451604093499319971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G014082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c4cc6f029244d755 : q11EdgeS001G014082P04AtanPositive.hi = N3.frac (544650765306092749164102081730387914614425205417693017441491768336120217343087509957885563614035934412274006654262468182580187717758196264530907810307681690290765661493597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G014082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P04AtanPositive_exact : atanP q11EdgeS001G014082P04AtanMagnitude = q11EdgeS001G014082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G014082P04AtanMagnitude q11EdgeS001G014082P04AtanReduced q11EdgeS001G014082P04AtanShifted q11EdgeS001G014082P04AtanPositive
    q11EdgeS001G014082P04AtanReduced_exact q11EdgeS001G014082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P04AtanMagnitude = N3.frac (20685315337108534211) (1197250357500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1197250357500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197250357499999999 rfl
  have hInt7 : (1 : Int) * 1197250357500000000 < (20685315337108534211 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19488064979608534210 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G014082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G014082P04AtanShifted.lo = N3.frac (1091171368349360543084892544198464421875134035161625811699300884617136612522207583451594797438079693596533714039900894759904732011032765582365291173077767519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4a7901ed36f8de8d
  have hBridge24 : q11EdgeS001G014082P04AtanShifted.hi = N3.frac (1091171368366526205851182617659965147927192248532806090801218468342206438628794705400107949224514180946925361643604330311036559822712911857188442695444802209) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_be87a4521b73ebd6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1091171368366526205851182617659965147927192248532806090801218468342206438628794705400107949224514180946925361643604330311036559822712911857188442695444802209 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (544650765305765340128216118354945085085725436273575971666243417926764364599754780005243447567583878115768832695649101839715134352984317212370002468818327451604093499319971 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G014082P04AtanShifted.hi) = N3.frac (544650765305765340128216118354945085085725436273575971666243417926764364599754780005243447567583878115768832695649101839715134352984317212370002468818327451604093499319971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1091171368349360543084892544198464421875134035161625811699300884617136612522207583451594797438079693596533714039900894759904732011032765582365291173077767519 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (544650765306092749164102081730387914614425205417693017441491768336120217343087509957885563614035934412274006654262468182580187717758196264530907810307681690290765661493597 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G014082P04AtanShifted.lo) = N3.frac (544650765306092749164102081730387914614425205417693017441491768336120217343087509957885563614035934412274006654262468182580187717758196264530907810307681690290765661493597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G014082P04AtanPositive.lo = N3.frac (544650765305765340128216118354945085085725436273575971666243417926764364599754780005243447567583878115768832695649101839715134352984317212370002468818327451604093499319971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_11d47525f37ab5ab
  have hBridge46 : q11EdgeS001G014082P04AtanPositive.hi = N3.frac (544650765306092749164102081730387914614425205417693017441491768336120217343087509957885563614035934412274006654262468182580187717758196264530907810307681690290765661493597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c4cc6f029244d755
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (544650765305765340128216118354945085085725436273575971666243417926764364599754780005243447567583878115768832695649101839715134352984317212370002468818327451604093499319971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (544650765305765340128216118354945085085725436273575971666243417926764364599754780005243447567583878115768832695649101839715134352984317212370002468818327451604093499319971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G014082P04AtanShifted.hi) = q11EdgeS001G014082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (544650765306092749164102081730387914614425205417693017441491768336120217343087509957885563614035934412274006654262468182580187717758196264530907810307681690290765661493597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (544650765306092749164102081730387914614425205417693017441491768336120217343087509957885563614035934412274006654262468182580187717758196264530907810307681690290765661493597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G014082P04AtanShifted.lo) = q11EdgeS001G014082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G014082P04AtanValue_exact : atanI q11EdgeS001G014082P04AtanArgument = q11EdgeS001G014082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G014082P04AtanArgument q11EdgeS001G014082P04AtanMagnitude q11EdgeS001G014082P04AtanPositive q11EdgeS001G014082P04AtanValue
    q11EdgeS001G014082P04AtanMagnitude_exact q11EdgeS001G014082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P04AtanArgument = N3.frac (20685315337108534211) (1197250357500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1197250357500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197250357499999999 rfl
  have hInt7 : (0 : Int) * 1197250357500000000 ≤ (20685315337108534211 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20685315337108534211 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G014082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G014082P04AtanPositive.lo = N3.frac (544650765305765340128216118354945085085725436273575971666243417926764364599754780005243447567583878115768832695649101839715134352984317212370002468818327451604093499319971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_11d47525f37ab5ab
  have hBridge10 : q11EdgeS001G014082P04AtanPositive.hi = N3.frac (544650765306092749164102081730387914614425205417693017441491768336120217343087509957885563614035934412274006654262468182580187717758196264530907810307681690290765661493597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c4cc6f029244d755
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1663540848455 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (544650765305765340128216118354945085085725436273575971666243417926764364599754780005243447567583878115768832695649101839715134352984317212370002468818327451604093499319971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 21520124364614809466458486083335077654111339465333095500656221211712648079035552454197042699649610873827106860415798896470753634401434837181173484186705742201263275114496 rfl
  have hInt13 : (544650765305765340128216118354945085085725436273575971666243417926764364599754780005243447567583878115768832695649101839715134352984317212370002468818327451604093499319971 : Int) * 1099511627776 < ((1663540848455 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 338464934064783897893756674789709853526549405075706585754897635418879019057313483983100079636337578478862567667235430104042408770650829640570739419288494257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G014082P04AtanPositive.lo) = N3.frac (1663540848455) 1099511627776 := root129_rdn_cert (1663540848455 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1663540848457 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (544650765306092749164102081730387914614425205417693017441491768336120217343087509957885563614035934412274006654262468182580187717758196264530907810307681690290765661493597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 21525107930762491349308245138252226917001929535911023494791954035446022350050922224489968476456340762165515807331518503591246036534212650242287734179647210190240871350271 rfl
  have hInt17 : (544650765306092749164102081730387914614425205417693017441491768336120217343087509957885563614035934412274006654262468182580187717758196264530907810307681690290765661493597 : Int) * 1099511627776 ≤ (1663540848457 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 338459950498636216010906915734792704263658815005128657760761902595145644786298114212807153859530848590524158720319710496921916368518051827509625169295552789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G014082P04AtanPositive.hi) = N3.frac (1663540848457) 1099511627776 := root129_rup_cert (1663540848457 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G014082P04AtanValue.lo = N3.frac (1663540848455) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G014082P04AtanValue.hi = N3.frac (1663540848457) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1663540848455 : Int) * 1099511627776 = (1663540848455 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G014082P04AtanPositive.lo) = q11EdgeS001G014082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1663540848457 : Int) * 1099511627776 = (1663540848457 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G014082P04AtanPositive.hi) = q11EdgeS001G014082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G014082P04 : EV := ⟨⟨((-742530671135 : Rat) / 1099511627776), ((-742530669819 : Rat) / 1099511627776)⟩, ⟨((69216974557 : Rat) / 137438953472), ((138433949313 : Rat) / 274877906944)⟩, ⟨((1663540848455 : Rat) / 1099511627776), ((1663540848457 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G014082P04AtU_exact : edge q11EdgeS001G014082P04U q11EdgeS001G014082Y = q11EdgeS001G014082P04 := by
  refine q11Edge082_exact q11EdgeS001G014082P04U q11EdgeS001G014082Y q11EdgeS001G014082P04LogArgument q11EdgeS001G014082P04AtanArgument q11EdgeS001G014082P04LogValue q11EdgeS001G014082P04AtanValue q11EdgeS001G014082P04
    q11EdgeS001G014082P04LogArgument_exact q11EdgeS001G014082P04AtanArgument_exact q11EdgeS001G014082P04LogValue_exact q11EdgeS001G014082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P04U = N3.frac (20685315337108534211) (12521866988326445000) := rfl
  have hBridge5 : q11EdgeS001G014082Y = N3.frac (239450071500000) (2504373397665289) := rfl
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
  have hInt17 : 0 < (12521866988326445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12521866988326444999 rfl
  have hInt18 : (0 : Int) * 12521866988326445000 ≤ (20685315337108534211 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20685315337108534211 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G014082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (2504373397665289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2504373397665288 rfl
  have hInt22 : (0 : Int) * 2504373397665289 ≤ (239450071500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 239450071500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G014082P04LogValue.lo = N3.frac (69216974557) (68719476736) := rfl
  have hBridge25 : q11EdgeS001G014082P04LogValue.hi = N3.frac (138433949313) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (69216974557 : Int) * (137438953472 : Int) = (69216974557 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P04LogValue.lo) = N3.frac (69216974557) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (138433949313 : Int) * (274877906944 : Int) = (138433949313 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P04LogValue.hi) = N3.frac (138433949313) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G014082P04AtanValue.lo = N3.frac (1663540848455) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G014082P04AtanValue.hi = N3.frac (1663540848457) (1099511627776) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((69216974557 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-68221978915 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P04LogValue.lo) - (1 : Rat)) = N3.frac (-68221978915) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (344198458878234208300433408000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (20685315337108534211 : Int) * (-68221978915 : Int) * (344198458878234208300433408000 : Int) = (-282238629355668907601879632213 : Int) * 12521866988326445000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS001G014082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P04LogValue.lo) - (1 : Rat))) = N3.frac (-282238629355668907601879632213) (344198458878234208300433408000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (86049614719558552075108352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (239450071500000 : Int) * (1663540848455 : Int) * (86049614719558552075108352 : Int) = (12447967972053762954140625 : Int) * 2504373397665289 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G014082Y * q11EdgeS001G014082P04AtanValue.lo) = N3.frac (12447967972053762954140625) (86049614719558552075108352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (344198458878234208300433408000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (86049614719558552075108352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (344198458878234208300433408000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-282238629355668907601879632213 : Int) * 86049614719558552075108352 + (12447967972053762954140625 : Int) * 344198458878234208300433408000) * (344198458878234208300433408000 : Int) = (-232446757467453855785317132213 : Int) * 344198458878234208300433408000 * 86049614719558552075108352 := rfl
  have hBridge57 : ((q11EdgeS001G014082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082P04AtanValue.lo)) = N3.frac (-232446757467453855785317132213) (344198458878234208300433408000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((138433949313 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-136443957631 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P04LogValue.hi) - (1 : Rat)) = N3.frac (-136443957631) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3441984588782342083004334080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (20685315337108534211 : Int) * (-136443957631 : Int) * (3441984588782342083004334080000 : Int) = (-2822386289440311323934198014141 : Int) * 12521866988326445000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS001G014082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P04LogValue.hi) - (1 : Rat))) = N3.frac (-2822386289440311323934198014141) (3441984588782342083004334080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (86049614719558552075108352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (239450071500000 : Int) * (1663540848457 : Int) * (86049614719558552075108352 : Int) = (12447967972068728583609375 : Int) * 2504373397665289 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G014082Y * q11EdgeS001G014082P04AtanValue.hi) = N3.frac (12447967972068728583609375) (86049614719558552075108352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3441984588782342083004334080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (86049614719558552075108352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3441984588782342083004334080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2822386289440311323934198014141 : Int) * 86049614719558552075108352 + (12447967972068728583609375 : Int) * 3441984588782342083004334080000) * (3441984588782342083004334080000 : Int) = (-2324467570557562180589823014141 : Int) * 3441984588782342083004334080000 * 86049614719558552075108352 := rfl
  have hBridge77 : ((q11EdgeS001G014082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082P04AtanValue.hi)) = N3.frac (-2324467570557562180589823014141) (3441984588782342083004334080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (344198458878234208300433408000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-742530671135 : Int) * 344198458878234208300433408000 ≤ (-232446757467453855785317132213 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 194673616354611313719442931712 rfl
  have hInt80 : (-232446757467453855785317132213 : Int) * 1099511627776 < ((-742530671135 : Int)+1) * 344198458878234208300433408000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 149524842523622894580990476287 rfl
  have hBridge81 : (rdn ((q11EdgeS001G014082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082P04AtanValue.lo))) = N3.frac (-742530671135) 1099511627776 := root129_rdn_cert (-742530671135 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3441984588782342083004334080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-742530669819 : Int)-1) * 3441984588782342083004334080000 < (-2324467570557562180589823014141 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2400399994929848327535889219583 rfl
  have hInt84 : (-2324467570557562180589823014141 : Int) * 1099511627776 ≤ (-742530669819 : Int) * 3441984588782342083004334080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1041584593852493755468444860416 rfl
  have hBridge85 : (rup ((q11EdgeS001G014082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082P04AtanValue.hi))) = N3.frac (-742530669819) 1099511627776 := root129_rup_cert (-742530669819 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G014082P04.g.lo = N3.frac (-742530671135) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-742530671135 : Int) * 1099511627776 = (-742530671135 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G014082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082P04AtanValue.lo))) = q11EdgeS001G014082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G014082P04.g.hi = N3.frac (-742530669819) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-742530669819 : Int) * 1099511627776 = (-742530669819 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G014082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082P04AtanValue.hi))) = q11EdgeS001G014082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G014082P04.l.lo = N3.frac (69216974557) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (69216974557 : Int) * 137438953472 = (69216974557 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P04LogValue.lo) = q11EdgeS001G014082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G014082P04.l.hi = N3.frac (138433949313) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (138433949313 : Int) * 274877906944 = (138433949313 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P04LogValue.hi) = q11EdgeS001G014082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G014082P04.a.lo = N3.frac (1663540848455) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1663540848455 : Int) * 1099511627776 = (1663540848455 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G014082P04AtanValue.lo = q11EdgeS001G014082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G014082P04.a.hi = N3.frac (1663540848457) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1663540848457 : Int) * 1099511627776 = (1663540848457 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G014082P04AtanValue.hi = q11EdgeS001G014082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G014082P04_exact : edge (q11EdgeS001G014082X - pinnedEdge 4) q11EdgeS001G014082Y = q11EdgeS001G014082P04 := by
  rw [q11EdgeS001G014082P04U_exact]
  exact q11EdgeS001G014082P04AtU_exact

end Li2Lean.P0.Q11Data
end
