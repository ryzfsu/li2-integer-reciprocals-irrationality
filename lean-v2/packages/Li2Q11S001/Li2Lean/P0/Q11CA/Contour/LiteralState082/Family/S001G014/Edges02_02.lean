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
def q11EdgeS001G014082P02U : Rat := ((23815782084190145461 : Rat) / 12521866988326445000)
def q11EdgeS001G014082P02LogArgument : Rat := ((568624884700166186589161596744338902521 : Rat) / 156797152873339593881901886338025000000)
def q11EdgeS001G014082P02AtanArgument : Rat := ((23815782084190145461 : Rat) / 1197250357500000000)
theorem q11EdgeS001G014082P02U_exact : q11EdgeS001G014082X - pinnedEdge 2 = q11EdgeS001G014082P02U := by
  have hBridge1 : q11EdgeS001G014082X = N3.frac (30076715578353367961) (12521866988326445000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((30076715578353367961 : Int) * 32 - (16 : Int) * 12521866988326445000) * (12521866988326445000 : Int) = (23815782084190145461 : Int) * 12521866988326445000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G014082X - pinnedEdge 2) = N3.frac (23815782084190145461) (12521866988326445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G014082P02U = N3.frac (23815782084190145461) (12521866988326445000) := rfl
  have hInt9 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (23815782084190145461 : Int) * 12521866988326445000 = (23815782084190145461 : Int) * 12521866988326445000 := rfl
  have hBridge12 : (q11EdgeS001G014082X - pinnedEdge 2) = q11EdgeS001G014082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G014082P02LogArgument_exact : q11EdgeS001G014082P02U ^ 2 + q11EdgeS001G014082Y ^ 2 = q11EdgeS001G014082P02LogArgument := by
  have hBridge1 : q11EdgeS001G014082P02U = N3.frac (23815782084190145461) (12521866988326445000) := rfl
  have hInt2 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23815782084190145461 : Int) * (23815782084190145461 : Int) * (156797152873339593881901886338025000000 : Int) = (567191476281632308782911596744338902521 : Int) * 12521866988326445000 * 12521866988326445000 := rfl
  have hBridge6 : (q11EdgeS001G014082P02U * q11EdgeS001G014082P02U) = N3.frac (567191476281632308782911596744338902521) (156797152873339593881901886338025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P02U ^ 2) = (q11EdgeS001G014082P02U * q11EdgeS001G014082P02U) := pow_two q11EdgeS001G014082P02U
  have hBridge8 : (q11EdgeS001G014082P02U ^ 2) = N3.frac (567191476281632308782911596744338902521) (156797152873339593881901886338025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((567191476281632308782911596744338902521 : Int) * 6271886114933583755276075453521 + (57336336741355112250000000000 : Int) * 156797152873339593881901886338025000000) * (156797152873339593881901886338025000000 : Int) = (568624884700166186589161596744338902521 : Int) * 156797152873339593881901886338025000000 * 6271886114933583755276075453521 := rfl
  have hBridge21 : ((q11EdgeS001G014082P02U ^ 2) + (q11EdgeS001G014082Y ^ 2)) = N3.frac (568624884700166186589161596744338902521) (156797152873339593881901886338025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G014082P02LogArgument = N3.frac (568624884700166186589161596744338902521) (156797152873339593881901886338025000000) := rfl
  have hInt23 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (568624884700166186589161596744338902521 : Int) * 156797152873339593881901886338025000000 = (568624884700166186589161596744338902521 : Int) * 156797152873339593881901886338025000000 := rfl
  have hBridge26 : ((q11EdgeS001G014082P02U ^ 2) + (q11EdgeS001G014082Y ^ 2)) = q11EdgeS001G014082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G014082P02AtanArgument_exact : q11EdgeS001G014082P02U / q11EdgeS001G014082Y = q11EdgeS001G014082P02AtanArgument := by
  have hBridge1 : q11EdgeS001G014082P02U = N3.frac (23815782084190145461) (12521866988326445000) := rfl
  have hBridge2 : q11EdgeS001G014082Y = N3.frac (239450071500000) (2504373397665289) := rfl
  have hInt3 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1197250357500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (239450071500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23815782084190145461 : Int) * 2504373397665289 * (1197250357500000000 : Int) = (23815782084190145461 : Int) * 12521866988326445000 * (239450071500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G014082P02U / q11EdgeS001G014082Y) = N3.frac (23815782084190145461) (1197250357500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G014082P02AtanArgument = N3.frac (23815782084190145461) (1197250357500000000) := rfl
  have hInt10 : (1197250357500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1197250357500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (23815782084190145461 : Int) * 1197250357500000000 = (23815782084190145461 : Int) * 1197250357500000000 := rfl
  have hBridge13 : (q11EdgeS001G014082P02U / q11EdgeS001G014082Y) = q11EdgeS001G014082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G014082P02LogK : Int := 2
def q11EdgeS001G014082P02LogDown : Rat := ((996844746721 : Rat) / 1099511627776)
def q11EdgeS001G014082P02LogUp : Rat := ((498422373361 : Rat) / 549755813888)
def q11EdgeS001G014082P02LogY : Rat := ((-102666881055 : Rat) / 2096356374497)
theorem q11EdgeS001G014082P02LogK_exact : logRed q11EdgeS001G014082P02LogArgument = q11EdgeS001G014082P02LogK := by
  have hBridge1 : q11EdgeS001G014082P02LogArgument = N3.frac (568624884700166186589161596744338902521) (156797152873339593881901886338025000000) := rfl
  have hInt2 : (156797152873339593881901886338025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (69078597398435719685246987823526399881 : Int) * 568624884700166186589161596744338902521 + (-250513537785120737726760329529133590869 : Int) * 156797152873339593881901886338025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G014082P02LogArgument.num = (568624884700166186589161596744338902521 : Int) ∧ q11EdgeS001G014082P02LogArgument.den = (156797152873339593881901886338025000000 : Nat) := N3.canonical hInt2 (69078597398435719685246987823526399881) (-250513537785120737726760329529133590869) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 128 ≤ 568624884700166186589161596744338902521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (568624884700166186589161596744338902521 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 568624884700166186589161596744338902521 = 128 := N3.log2 hInt5 hInt6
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
  have hInt21 : (568624884700166186589161596744338902521 : Int) * 1 * (627188611493358375527607545352100000000 : Int) = (568624884700166186589161596744338902521 : Int) * 156797152873339593881901886338025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G014082P02LogArgument / pow2z (2 : Int)) = N3.frac (568624884700166186589161596744338902521) (627188611493358375527607545352100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (568624884700166186589161596744338902521 : Int) * 3 ≤ (4 : Int) * 627188611493358375527607545352100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 802879791872934942342945391175383292437 rfl
  have hBridge42 : (q11EdgeS001G014082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (627188611493358375527607545352100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 627188611493358375527607545352099999999 rfl
  have hInt45 : (2 : Int) * 627188611493358375527607545352100000000 ≤ (568624884700166186589161596744338902521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 451497431113781808712269699528816707563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G014082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (128 : Int) - 126 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G014082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G014082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 568624884700166186589161596744338902521 : Int) - (Nat.log2 156797152873339593881901886338025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G014082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G014082P02LogDown_exact : rdn (q11EdgeS001G014082P02LogArgument / pow2z q11EdgeS001G014082P02LogK) = q11EdgeS001G014082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G014082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G014082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G014082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P02LogArgument = N3.frac (568624884700166186589161596744338902521) (156797152873339593881901886338025000000) := rfl
  have hInt10 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (627188611493358375527607545352100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (568624884700166186589161596744338902521 : Int) * 1 * (627188611493358375527607545352100000000 : Int) = (568624884700166186589161596744338902521 : Int) * 156797152873339593881901886338025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P02LogArgument / pow2z q11EdgeS001G014082P02LogK) = N3.frac (568624884700166186589161596744338902521) (627188611493358375527607545352100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (627188611493358375527607545352100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (996844746721 : Int) * 627188611493358375527607545352100000000 ≤ (568624884700166186589161596744338902521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 227542087861660305872723558402000023296 rfl
  have hInt18 : (568624884700166186589161596744338902521 : Int) * 1099511627776 < ((996844746721 : Int)+1) * 627188611493358375527607545352100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399646523631698069654883986950099976703 rfl
  have hBridge19 : (rdn (q11EdgeS001G014082P02LogArgument / pow2z q11EdgeS001G014082P02LogK)) = N3.frac (996844746721) 1099511627776 := root129_rdn_cert (996844746721 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G014082P02LogDown = N3.frac (996844746721) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (996844746721 : Int) * 1099511627776 = (996844746721 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G014082P02LogArgument / pow2z q11EdgeS001G014082P02LogK)) = q11EdgeS001G014082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G014082P02LogUp_exact : rup (q11EdgeS001G014082P02LogArgument / pow2z q11EdgeS001G014082P02LogK) = q11EdgeS001G014082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G014082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G014082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G014082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P02LogArgument = N3.frac (568624884700166186589161596744338902521) (156797152873339593881901886338025000000) := rfl
  have hInt10 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (627188611493358375527607545352100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (568624884700166186589161596744338902521 : Int) * 1 * (627188611493358375527607545352100000000 : Int) = (568624884700166186589161596744338902521 : Int) * 156797152873339593881901886338025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P02LogArgument / pow2z q11EdgeS001G014082P02LogK) = N3.frac (568624884700166186589161596744338902521) (627188611493358375527607545352100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (627188611493358375527607545352100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((996844746722 : Int)-1) * 627188611493358375527607545352100000000 < (568624884700166186589161596744338902521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 227542087861660305872723558402000023295 rfl
  have hInt18 : (568624884700166186589161596744338902521 : Int) * 1099511627776 ≤ (996844746722 : Int) * 627188611493358375527607545352100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 399646523631698069654883986950099976704 rfl
  have hBridge19 : (rup (q11EdgeS001G014082P02LogArgument / pow2z q11EdgeS001G014082P02LogK)) = N3.frac (996844746722) 1099511627776 := root129_rup_cert (996844746722 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G014082P02LogUp = N3.frac (498422373361) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (996844746722 : Int) * 549755813888 = (498422373361 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G014082P02LogArgument / pow2z q11EdgeS001G014082P02LogK)) = q11EdgeS001G014082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G014082P02LogY_exact : logCoordinate q11EdgeS001G014082P02LogDown = q11EdgeS001G014082P02LogY := by
  have hBridge1 : q11EdgeS001G014082P02LogDown = N3.frac (996844746721) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((996844746721 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-102666881055 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G014082P02LogDown - (1 : Rat)) = N3.frac (-102666881055) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((996844746721 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2096356374497 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G014082P02LogDown + (1 : Rat)) = N3.frac (2096356374497) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2096356374497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2096356374497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-102666881055 : Int) * 1099511627776 * (2096356374497 : Int) = (-102666881055 : Int) * 1099511627776 * (2096356374497 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G014082P02LogDown - (1 : Rat)) / (q11EdgeS001G014082P02LogDown + (1 : Rat))) = N3.frac (-102666881055) (2096356374497) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G014082P02LogDown = ((q11EdgeS001G014082P02LogDown - (1 : Rat)) / (q11EdgeS001G014082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G014082P02LogDown = N3.frac (-102666881055) (2096356374497) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G014082P02LogY = N3.frac (-102666881055) (2096356374497) := rfl
  have hInt23 : (2096356374497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2096356374497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-102666881055 : Int) * 2096356374497 = (-102666881055 : Int) * 2096356374497 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G014082P02LogDown = q11EdgeS001G014082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G014082P02LogH0 : Rat := ((18046433749823239585752269787845806303383258319235834572536051366174406456497906084188661036113022369615532228800458861944964 : Rat) / 18031996692637927874652083247116567648586391159652972344054435889392978389352404901822079647103242665182163268010518553214539)
def q11EdgeS001G014082P02LogH1 : Rat := ((4109028883950098794314701410233914099696413540570013187474059378931926903135296382258674012557575531 : Rat) / 12309342249217415162213944330651920012958128130947333895660930379775567030802068910177300502166900513)
def q11EdgeS001G014082P02LogH2 : Rat := ((935250913173560325471437696971016436053407387170596891043516418160687786144 : Rat) / 4668242088126945296978351041570770179317214327644461928038671684105285135095)
def q11EdgeS001G014082P02LogH3 : Rat := ((30406476007388660825538327275772430992254129775313 : Rat) / 212448240552368870231653665565936420640202275594891)
def q11EdgeS001G014082P02LogH4 : Rat := ((48436674934026320893250324 : Rat) / 435076294840526405088297891)
def q11EdgeS001G014082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G014082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G014082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G014082P02LogP1 : Rat := ((10540488465561517913025 : Rat) / 4394710048894206112003009)
def q11EdgeS001G014082P02LogP2 : Rat := ((111101897092635402395577073879897951464650625 : Rat) / 19313476413851715475604878687812401876382025054081)
def q11EdgeS001G014082P02LogP3 : Rat := ((1171068264806926200789788460499912676805856305273943986010761890625 : Rat) / 84877128875035369035970018937650366896676624138990216873430394256459729729)
def q11EdgeS001G014082P02LogP4 : Rat := ((12343631537582546879595232412522111826450540044662291005238019401929916952638953312890625 : Rat) / 373010371188406520067089222140967273119943276695373754413967587265926273660668754853857590974754561)
def q11EdgeS001G014082P02LogP5 : Rat := ((130107905845030219589828214690677982125161251343237641400447558021664970375654984328754561449715378580087890625 : Rat) / 1639272426603447988604734840646960695326035559968452031277675989944816217213854991074734513373022060471105751637319868474049)
def q11EdgeS001G014082P02LogP6 : Rat := ((1371400880837905026921155896250772624251109502493600915131076209510580491420440991038079459844579967299217787679532880789824462890625 : Rat) / 7204127006069362810073424866982987010053965046518480240047381325646088906829498825294178780951139961581677998925957863665344558439559424671726413441)
theorem q11EdgeS001G014082P02LogH6_exact : hsum (q11EdgeS001G014082P02LogY ^ 2) 6 0 = q11EdgeS001G014082P02LogH6 := by
  have hBridge1 : q11EdgeS001G014082P02LogY = N3.frac (-102666881055) (2096356374497) := rfl
  have hInt2 : (2096356374497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096356374497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4394710048894206112003009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102666881055 : Int) * (-102666881055 : Int) * (4394710048894206112003009 : Int) = (10540488465561517913025 : Int) * 2096356374497 * 2096356374497 := rfl
  have hBridge6 : (q11EdgeS001G014082P02LogY * q11EdgeS001G014082P02LogY) = N3.frac (10540488465561517913025) (4394710048894206112003009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P02LogY ^ 2) = (q11EdgeS001G014082P02LogY * q11EdgeS001G014082P02LogY) := pow_two q11EdgeS001G014082P02LogY
  have hBridge8 : (q11EdgeS001G014082P02LogY ^ 2) = N3.frac (10540488465561517913025) (4394710048894206112003009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G014082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G014082P02LogH5_exact : hsum (q11EdgeS001G014082P02LogY ^ 2) 5 1 = q11EdgeS001G014082P02LogH5 := by
  have hBridge1 : q11EdgeS001G014082P02LogY = N3.frac (-102666881055) (2096356374497) := rfl
  have hInt2 : (2096356374497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096356374497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4394710048894206112003009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102666881055 : Int) * (-102666881055 : Int) * (4394710048894206112003009 : Int) = (10540488465561517913025 : Int) * 2096356374497 * 2096356374497 := rfl
  have hBridge6 : (q11EdgeS001G014082P02LogY * q11EdgeS001G014082P02LogY) = N3.frac (10540488465561517913025) (4394710048894206112003009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P02LogY ^ 2) = (q11EdgeS001G014082P02LogY * q11EdgeS001G014082P02LogY) := pow_two q11EdgeS001G014082P02LogY
  have hBridge8 : (q11EdgeS001G014082P02LogY ^ 2) = N3.frac (10540488465561517913025) (4394710048894206112003009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4394710048894206112003009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10540488465561517913025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4394710048894206112003009 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G014082P02LogY ^ 2) * q11EdgeS001G014082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G014082P02LogY ^ 2) * q11EdgeS001G014082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G014082P02LogY ^ 2) * q11EdgeS001G014082P02LogH6)) = q11EdgeS001G014082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082P02LogY ^ 2) 5 0 q11EdgeS001G014082P02LogH6 q11EdgeS001G014082P02LogH5 q11EdgeS001G014082P02LogH6_exact hBridge32
theorem q11EdgeS001G014082P02LogH4_exact : hsum (q11EdgeS001G014082P02LogY ^ 2) 4 2 = q11EdgeS001G014082P02LogH4 := by
  have hBridge1 : q11EdgeS001G014082P02LogY = N3.frac (-102666881055) (2096356374497) := rfl
  have hInt2 : (2096356374497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096356374497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4394710048894206112003009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102666881055 : Int) * (-102666881055 : Int) * (4394710048894206112003009 : Int) = (10540488465561517913025 : Int) * 2096356374497 * 2096356374497 := rfl
  have hBridge6 : (q11EdgeS001G014082P02LogY * q11EdgeS001G014082P02LogY) = N3.frac (10540488465561517913025) (4394710048894206112003009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P02LogY ^ 2) = (q11EdgeS001G014082P02LogY * q11EdgeS001G014082P02LogY) := pow_two q11EdgeS001G014082P02LogY
  have hBridge8 : (q11EdgeS001G014082P02LogY ^ 2) = N3.frac (10540488465561517913025) (4394710048894206112003009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P02LogH4 = N3.frac (48436674934026320893250324) (435076294840526405088297891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4394710048894206112003009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48341810537836267232033099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10540488465561517913025 : Int) * (1 : Int) * (48341810537836267232033099 : Int) = (10540488465561517913025 : Int) * 4394710048894206112003009 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G014082P02LogY ^ 2) * q11EdgeS001G014082P02LogH5) = N3.frac (10540488465561517913025) (48341810537836267232033099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48341810537836267232033099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (435076294840526405088297891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48341810537836267232033099 + (10540488465561517913025 : Int) * 9) * (435076294840526405088297891 : Int) = (48436674934026320893250324 : Int) * 9 * 48341810537836267232033099 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G014082P02LogY ^ 2) * q11EdgeS001G014082P02LogH5)) = N3.frac (48436674934026320893250324) (435076294840526405088297891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (435076294840526405088297891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (435076294840526405088297891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48436674934026320893250324 : Int) * 435076294840526405088297891 = (48436674934026320893250324 : Int) * 435076294840526405088297891 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G014082P02LogY ^ 2) * q11EdgeS001G014082P02LogH5)) = q11EdgeS001G014082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082P02LogY ^ 2) 4 1 q11EdgeS001G014082P02LogH5 q11EdgeS001G014082P02LogH4 q11EdgeS001G014082P02LogH5_exact hBridge32
theorem q11EdgeS001G014082P02LogH3_exact : hsum (q11EdgeS001G014082P02LogY ^ 2) 3 3 = q11EdgeS001G014082P02LogH3 := by
  have hBridge1 : q11EdgeS001G014082P02LogY = N3.frac (-102666881055) (2096356374497) := rfl
  have hInt2 : (2096356374497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096356374497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4394710048894206112003009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102666881055 : Int) * (-102666881055 : Int) * (4394710048894206112003009 : Int) = (10540488465561517913025 : Int) * 2096356374497 * 2096356374497 := rfl
  have hBridge6 : (q11EdgeS001G014082P02LogY * q11EdgeS001G014082P02LogY) = N3.frac (10540488465561517913025) (4394710048894206112003009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P02LogY ^ 2) = (q11EdgeS001G014082P02LogY * q11EdgeS001G014082P02LogY) := pow_two q11EdgeS001G014082P02LogY
  have hBridge8 : (q11EdgeS001G014082P02LogY ^ 2) = N3.frac (10540488465561517913025) (4394710048894206112003009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P02LogH3 = N3.frac (30406476007388660825538327275772430992254129775313) (212448240552368870231653665565936420640202275594891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082P02LogH4 = N3.frac (48436674934026320893250324) (435076294840526405088297891) := rfl
  have hInt19 : (4394710048894206112003009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (435076294840526405088297891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (212448240552368870231653665565936420640202275594891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10540488465561517913025 : Int) * (48436674934026320893250324 : Int) * (212448240552368870231653665565936420640202275594891 : Int) = (56727357050250792444946480638656615082376118900 : Int) * 4394710048894206112003009 * 435076294840526405088297891 := rfl
  have hBridge23 : ((q11EdgeS001G014082P02LogY ^ 2) * q11EdgeS001G014082P02LogH4) = N3.frac (56727357050250792444946480638656615082376118900) (212448240552368870231653665565936420640202275594891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (212448240552368870231653665565936420640202275594891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (212448240552368870231653665565936420640202275594891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 212448240552368870231653665565936420640202275594891 + (56727357050250792444946480638656615082376118900 : Int) * 7) * (212448240552368870231653665565936420640202275594891 : Int) = (30406476007388660825538327275772430992254129775313 : Int) * 7 * 212448240552368870231653665565936420640202275594891 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G014082P02LogY ^ 2) * q11EdgeS001G014082P02LogH4)) = N3.frac (30406476007388660825538327275772430992254129775313) (212448240552368870231653665565936420640202275594891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (212448240552368870231653665565936420640202275594891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (212448240552368870231653665565936420640202275594891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30406476007388660825538327275772430992254129775313 : Int) * 212448240552368870231653665565936420640202275594891 = (30406476007388660825538327275772430992254129775313 : Int) * 212448240552368870231653665565936420640202275594891 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G014082P02LogY ^ 2) * q11EdgeS001G014082P02LogH4)) = q11EdgeS001G014082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082P02LogY ^ 2) 3 2 q11EdgeS001G014082P02LogH4 q11EdgeS001G014082P02LogH3 q11EdgeS001G014082P02LogH4_exact hBridge32
theorem q11EdgeS001G014082P02LogH2_exact : hsum (q11EdgeS001G014082P02LogY ^ 2) 2 4 = q11EdgeS001G014082P02LogH2 := by
  have hBridge1 : q11EdgeS001G014082P02LogY = N3.frac (-102666881055) (2096356374497) := rfl
  have hInt2 : (2096356374497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096356374497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4394710048894206112003009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102666881055 : Int) * (-102666881055 : Int) * (4394710048894206112003009 : Int) = (10540488465561517913025 : Int) * 2096356374497 * 2096356374497 := rfl
  have hBridge6 : (q11EdgeS001G014082P02LogY * q11EdgeS001G014082P02LogY) = N3.frac (10540488465561517913025) (4394710048894206112003009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P02LogY ^ 2) = (q11EdgeS001G014082P02LogY * q11EdgeS001G014082P02LogY) := pow_two q11EdgeS001G014082P02LogY
  have hBridge8 : (q11EdgeS001G014082P02LogY ^ 2) = N3.frac (10540488465561517913025) (4394710048894206112003009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P02LogH2 = N3.frac (935250913173560325471437696971016436053407387170596891043516418160687786144) (4668242088126945296978351041570770179317214327644461928038671684105285135095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082P02LogH3 = N3.frac (30406476007388660825538327275772430992254129775313) (212448240552368870231653665565936420640202275594891) := rfl
  have hInt19 : (4394710048894206112003009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (212448240552368870231653665565936420640202275594891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (933648417625389059395670208314154035863442865528892385607734336821057027019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10540488465561517913025 : Int) * (30406476007388660825538327275772430992254129775313 : Int) * (933648417625389059395670208314154035863442865528892385607734336821057027019 : Int) = (320499109634253215153497731372480037992904328340901087156416267926151825 : Int) * 4394710048894206112003009 * 212448240552368870231653665565936420640202275594891 := rfl
  have hBridge23 : ((q11EdgeS001G014082P02LogY ^ 2) * q11EdgeS001G014082P02LogH3) = N3.frac (320499109634253215153497731372480037992904328340901087156416267926151825) (933648417625389059395670208314154035863442865528892385607734336821057027019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (933648417625389059395670208314154035863442865528892385607734336821057027019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4668242088126945296978351041570770179317214327644461928038671684105285135095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 933648417625389059395670208314154035863442865528892385607734336821057027019 + (320499109634253215153497731372480037992904328340901087156416267926151825 : Int) * 5) * (4668242088126945296978351041570770179317214327644461928038671684105285135095 : Int) = (935250913173560325471437696971016436053407387170596891043516418160687786144 : Int) * 5 * 933648417625389059395670208314154035863442865528892385607734336821057027019 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G014082P02LogY ^ 2) * q11EdgeS001G014082P02LogH3)) = N3.frac (935250913173560325471437696971016436053407387170596891043516418160687786144) (4668242088126945296978351041570770179317214327644461928038671684105285135095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4668242088126945296978351041570770179317214327644461928038671684105285135095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4668242088126945296978351041570770179317214327644461928038671684105285135095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (935250913173560325471437696971016436053407387170596891043516418160687786144 : Int) * 4668242088126945296978351041570770179317214327644461928038671684105285135095 = (935250913173560325471437696971016436053407387170596891043516418160687786144 : Int) * 4668242088126945296978351041570770179317214327644461928038671684105285135095 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G014082P02LogY ^ 2) * q11EdgeS001G014082P02LogH3)) = q11EdgeS001G014082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082P02LogY ^ 2) 2 3 q11EdgeS001G014082P02LogH3 q11EdgeS001G014082P02LogH2 q11EdgeS001G014082P02LogH3_exact hBridge32
theorem q11EdgeS001G014082P02LogH1_exact : hsum (q11EdgeS001G014082P02LogY ^ 2) 1 5 = q11EdgeS001G014082P02LogH1 := by
  have hBridge1 : q11EdgeS001G014082P02LogY = N3.frac (-102666881055) (2096356374497) := rfl
  have hInt2 : (2096356374497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096356374497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4394710048894206112003009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102666881055 : Int) * (-102666881055 : Int) * (4394710048894206112003009 : Int) = (10540488465561517913025 : Int) * 2096356374497 * 2096356374497 := rfl
  have hBridge6 : (q11EdgeS001G014082P02LogY * q11EdgeS001G014082P02LogY) = N3.frac (10540488465561517913025) (4394710048894206112003009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P02LogY ^ 2) = (q11EdgeS001G014082P02LogY * q11EdgeS001G014082P02LogY) := pow_two q11EdgeS001G014082P02LogY
  have hBridge8 : (q11EdgeS001G014082P02LogY ^ 2) = N3.frac (10540488465561517913025) (4394710048894206112003009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P02LogH1 = N3.frac (4109028883950098794314701410233914099696413540570013187474059378931926903135296382258674012557575531) (12309342249217415162213944330651920012958128130947333895660930379775567030802068910177300502166900513) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082P02LogH2 = N3.frac (935250913173560325471437696971016436053407387170596891043516418160687786144) (4668242088126945296978351041570770179317214327644461928038671684105285135095) := rfl
  have hInt19 : (4394710048894206112003009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4668242088126945296978351041570770179317214327644461928038671684105285135095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4103114083072471720737981443550640004319376043649111298553643459925189010267356303392433500722300171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10540488465561517913025 : Int) * (935250913173560325471437696971016436053407387170596891043516418160687786144 : Int) * (4103114083072471720737981443550640004319376043649111298553643459925189010267356303392433500722300171 : Int) = (1971600292542357858906655561091365125679165640300629640138639668912630955980026288746837278425120 : Int) * 4394710048894206112003009 * 4668242088126945296978351041570770179317214327644461928038671684105285135095 := rfl
  have hBridge23 : ((q11EdgeS001G014082P02LogY ^ 2) * q11EdgeS001G014082P02LogH2) = N3.frac (1971600292542357858906655561091365125679165640300629640138639668912630955980026288746837278425120) (4103114083072471720737981443550640004319376043649111298553643459925189010267356303392433500722300171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4103114083072471720737981443550640004319376043649111298553643459925189010267356303392433500722300171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12309342249217415162213944330651920012958128130947333895660930379775567030802068910177300502166900513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4103114083072471720737981443550640004319376043649111298553643459925189010267356303392433500722300171 + (1971600292542357858906655561091365125679165640300629640138639668912630955980026288746837278425120 : Int) * 3) * (12309342249217415162213944330651920012958128130947333895660930379775567030802068910177300502166900513 : Int) = (4109028883950098794314701410233914099696413540570013187474059378931926903135296382258674012557575531 : Int) * 3 * 4103114083072471720737981443550640004319376043649111298553643459925189010267356303392433500722300171 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G014082P02LogY ^ 2) * q11EdgeS001G014082P02LogH2)) = N3.frac (4109028883950098794314701410233914099696413540570013187474059378931926903135296382258674012557575531) (12309342249217415162213944330651920012958128130947333895660930379775567030802068910177300502166900513) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12309342249217415162213944330651920012958128130947333895660930379775567030802068910177300502166900513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12309342249217415162213944330651920012958128130947333895660930379775567030802068910177300502166900513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4109028883950098794314701410233914099696413540570013187474059378931926903135296382258674012557575531 : Int) * 12309342249217415162213944330651920012958128130947333895660930379775567030802068910177300502166900513 = (4109028883950098794314701410233914099696413540570013187474059378931926903135296382258674012557575531 : Int) * 12309342249217415162213944330651920012958128130947333895660930379775567030802068910177300502166900513 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G014082P02LogY ^ 2) * q11EdgeS001G014082P02LogH2)) = q11EdgeS001G014082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082P02LogY ^ 2) 1 4 q11EdgeS001G014082P02LogH2 q11EdgeS001G014082P02LogH1 q11EdgeS001G014082P02LogH2_exact hBridge32
theorem q11EdgeS001G014082P02LogH0_exact : hsum (q11EdgeS001G014082P02LogY ^ 2) 0 6 = q11EdgeS001G014082P02LogH0 := by
  have hBridge1 : q11EdgeS001G014082P02LogY = N3.frac (-102666881055) (2096356374497) := rfl
  have hInt2 : (2096356374497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2096356374497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4394710048894206112003009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-102666881055 : Int) * (-102666881055 : Int) * (4394710048894206112003009 : Int) = (10540488465561517913025 : Int) * 2096356374497 * 2096356374497 := rfl
  have hBridge6 : (q11EdgeS001G014082P02LogY * q11EdgeS001G014082P02LogY) = N3.frac (10540488465561517913025) (4394710048894206112003009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P02LogY ^ 2) = (q11EdgeS001G014082P02LogY * q11EdgeS001G014082P02LogY) := pow_two q11EdgeS001G014082P02LogY
  have hBridge8 : (q11EdgeS001G014082P02LogY ^ 2) = N3.frac (10540488465561517913025) (4394710048894206112003009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P02LogH0 = N3.frac (18046433749823239585752269787845806303383258319235834572536051366174406456497906084188661036113022369615532228800458861944964) (18031996692637927874652083247116567648586391159652972344054435889392978389352404901822079647103242665182163268010518553214539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082P02LogH1 = N3.frac (4109028883950098794314701410233914099696413540570013187474059378931926903135296382258674012557575531) (12309342249217415162213944330651920012958128130947333895660930379775567030802068910177300502166900513) := rfl
  have hInt19 : (4394710048894206112003009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12309342249217415162213944330651920012958128130947333895660930379775567030802068910177300502166900513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18031996692637927874652083247116567648586391159652972344054435889392978389352404901822079647103242665182163268010518553214539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10540488465561517913025 : Int) * (4109028883950098794314701410233914099696413540570013187474059378931926903135296382258674012557575531 : Int) * (18031996692637927874652083247116567648586391159652972344054435889392978389352404901822079647103242665182163268010518553214539 : Int) = (14437057185311711100186540729238654796867159582862228481615476781428067145501182366581389009779704433368960789940308730425 : Int) * 4394710048894206112003009 * 12309342249217415162213944330651920012958128130947333895660930379775567030802068910177300502166900513 := rfl
  have hBridge23 : ((q11EdgeS001G014082P02LogY ^ 2) * q11EdgeS001G014082P02LogH1) = N3.frac (14437057185311711100186540729238654796867159582862228481615476781428067145501182366581389009779704433368960789940308730425) (18031996692637927874652083247116567648586391159652972344054435889392978389352404901822079647103242665182163268010518553214539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18031996692637927874652083247116567648586391159652972344054435889392978389352404901822079647103242665182163268010518553214539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18031996692637927874652083247116567648586391159652972344054435889392978389352404901822079647103242665182163268010518553214539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18031996692637927874652083247116567648586391159652972344054435889392978389352404901822079647103242665182163268010518553214539 + (14437057185311711100186540729238654796867159582862228481615476781428067145501182366581389009779704433368960789940308730425 : Int) * 1) * (18031996692637927874652083247116567648586391159652972344054435889392978389352404901822079647103242665182163268010518553214539 : Int) = (18046433749823239585752269787845806303383258319235834572536051366174406456497906084188661036113022369615532228800458861944964 : Int) * 1 * 18031996692637927874652083247116567648586391159652972344054435889392978389352404901822079647103242665182163268010518553214539 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G014082P02LogY ^ 2) * q11EdgeS001G014082P02LogH1)) = N3.frac (18046433749823239585752269787845806303383258319235834572536051366174406456497906084188661036113022369615532228800458861944964) (18031996692637927874652083247116567648586391159652972344054435889392978389352404901822079647103242665182163268010518553214539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18031996692637927874652083247116567648586391159652972344054435889392978389352404901822079647103242665182163268010518553214539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18031996692637927874652083247116567648586391159652972344054435889392978389352404901822079647103242665182163268010518553214539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18046433749823239585752269787845806303383258319235834572536051366174406456497906084188661036113022369615532228800458861944964 : Int) * 18031996692637927874652083247116567648586391159652972344054435889392978389352404901822079647103242665182163268010518553214539 = (18046433749823239585752269787845806303383258319235834572536051366174406456497906084188661036113022369615532228800458861944964 : Int) * 18031996692637927874652083247116567648586391159652972344054435889392978389352404901822079647103242665182163268010518553214539 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G014082P02LogY ^ 2) * q11EdgeS001G014082P02LogH1)) = q11EdgeS001G014082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082P02LogY ^ 2) 0 5 q11EdgeS001G014082P02LogH1 q11EdgeS001G014082P02LogH0 q11EdgeS001G014082P02LogH1_exact hBridge32
theorem q11EdgeS001G014082P02LogP0_exact : (q11EdgeS001G014082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G014082P02LogP0 := by
  have hBridge1 : q11EdgeS001G014082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G014082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G014082P02LogP1_exact : (q11EdgeS001G014082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G014082P02LogP1 := by
  have hBridge1 : q11EdgeS001G014082P02LogP1 = N3.frac (10540488465561517913025) (4394710048894206112003009) := rfl
  have hBridge2 : q11EdgeS001G014082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G014082P02LogY = N3.frac (-102666881055) (2096356374497) := rfl
  have hInt4 : (2096356374497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2096356374497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4394710048894206112003009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102666881055 : Int) * (-102666881055 : Int) * (4394710048894206112003009 : Int) = (10540488465561517913025 : Int) * 2096356374497 * 2096356374497 := rfl
  have hBridge8 : (q11EdgeS001G014082P02LogY * q11EdgeS001G014082P02LogY) = N3.frac (10540488465561517913025) (4394710048894206112003009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P02LogY ^ 2) = (q11EdgeS001G014082P02LogY * q11EdgeS001G014082P02LogY) := pow_two q11EdgeS001G014082P02LogY
  have hBridge10 : (q11EdgeS001G014082P02LogY ^ 2) = N3.frac (10540488465561517913025) (4394710048894206112003009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4394710048894206112003009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4394710048894206112003009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10540488465561517913025 : Int) * (4394710048894206112003009 : Int) = (10540488465561517913025 : Int) * 1 * 4394710048894206112003009 := rfl
  have hBridge15 : (q11EdgeS001G014082P02LogP0 * (q11EdgeS001G014082P02LogY ^ 2)) = N3.frac (10540488465561517913025) (4394710048894206112003009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4394710048894206112003009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4394710048894206112003009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10540488465561517913025 : Int) * 4394710048894206112003009 = (10540488465561517913025 : Int) * 4394710048894206112003009 := rfl
  have hBridge19 : (q11EdgeS001G014082P02LogP0 * (q11EdgeS001G014082P02LogY ^ 2)) = q11EdgeS001G014082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P02LogY ^ 2) 0 q11EdgeS001G014082P02LogP0 q11EdgeS001G014082P02LogP1 q11EdgeS001G014082P02LogP0_exact hBridge19
theorem q11EdgeS001G014082P02LogP2_exact : (q11EdgeS001G014082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G014082P02LogP2 := by
  have hBridge1 : q11EdgeS001G014082P02LogP2 = N3.frac (111101897092635402395577073879897951464650625) (19313476413851715475604878687812401876382025054081) := rfl
  have hBridge2 : q11EdgeS001G014082P02LogP1 = N3.frac (10540488465561517913025) (4394710048894206112003009) := rfl
  have hBridge3 : q11EdgeS001G014082P02LogY = N3.frac (-102666881055) (2096356374497) := rfl
  have hInt4 : (2096356374497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2096356374497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4394710048894206112003009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102666881055 : Int) * (-102666881055 : Int) * (4394710048894206112003009 : Int) = (10540488465561517913025 : Int) * 2096356374497 * 2096356374497 := rfl
  have hBridge8 : (q11EdgeS001G014082P02LogY * q11EdgeS001G014082P02LogY) = N3.frac (10540488465561517913025) (4394710048894206112003009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P02LogY ^ 2) = (q11EdgeS001G014082P02LogY * q11EdgeS001G014082P02LogY) := pow_two q11EdgeS001G014082P02LogY
  have hBridge10 : (q11EdgeS001G014082P02LogY ^ 2) = N3.frac (10540488465561517913025) (4394710048894206112003009) := hBridge9.trans hBridge8
  have hInt11 : (4394710048894206112003009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4394710048894206112003009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19313476413851715475604878687812401876382025054081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10540488465561517913025 : Int) * (10540488465561517913025 : Int) * (19313476413851715475604878687812401876382025054081 : Int) = (111101897092635402395577073879897951464650625 : Int) * 4394710048894206112003009 * 4394710048894206112003009 := rfl
  have hBridge15 : (q11EdgeS001G014082P02LogP1 * (q11EdgeS001G014082P02LogY ^ 2)) = N3.frac (111101897092635402395577073879897951464650625) (19313476413851715475604878687812401876382025054081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19313476413851715475604878687812401876382025054081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19313476413851715475604878687812401876382025054081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (111101897092635402395577073879897951464650625 : Int) * 19313476413851715475604878687812401876382025054081 = (111101897092635402395577073879897951464650625 : Int) * 19313476413851715475604878687812401876382025054081 := rfl
  have hBridge19 : (q11EdgeS001G014082P02LogP1 * (q11EdgeS001G014082P02LogY ^ 2)) = q11EdgeS001G014082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P02LogY ^ 2) 1 q11EdgeS001G014082P02LogP1 q11EdgeS001G014082P02LogP2 q11EdgeS001G014082P02LogP1_exact hBridge19
theorem q11EdgeS001G014082P02LogP3_exact : (q11EdgeS001G014082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G014082P02LogP3 := by
  have hBridge1 : q11EdgeS001G014082P02LogP3 = N3.frac (1171068264806926200789788460499912676805856305273943986010761890625) (84877128875035369035970018937650366896676624138990216873430394256459729729) := rfl
  have hBridge2 : q11EdgeS001G014082P02LogP2 = N3.frac (111101897092635402395577073879897951464650625) (19313476413851715475604878687812401876382025054081) := rfl
  have hBridge3 : q11EdgeS001G014082P02LogY = N3.frac (-102666881055) (2096356374497) := rfl
  have hInt4 : (2096356374497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2096356374497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4394710048894206112003009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102666881055 : Int) * (-102666881055 : Int) * (4394710048894206112003009 : Int) = (10540488465561517913025 : Int) * 2096356374497 * 2096356374497 := rfl
  have hBridge8 : (q11EdgeS001G014082P02LogY * q11EdgeS001G014082P02LogY) = N3.frac (10540488465561517913025) (4394710048894206112003009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P02LogY ^ 2) = (q11EdgeS001G014082P02LogY * q11EdgeS001G014082P02LogY) := pow_two q11EdgeS001G014082P02LogY
  have hBridge10 : (q11EdgeS001G014082P02LogY ^ 2) = N3.frac (10540488465561517913025) (4394710048894206112003009) := hBridge9.trans hBridge8
  have hInt11 : (19313476413851715475604878687812401876382025054081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4394710048894206112003009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (84877128875035369035970018937650366896676624138990216873430394256459729729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (111101897092635402395577073879897951464650625 : Int) * (10540488465561517913025 : Int) * (84877128875035369035970018937650366896676624138990216873430394256459729729 : Int) = (1171068264806926200789788460499912676805856305273943986010761890625 : Int) * 19313476413851715475604878687812401876382025054081 * 4394710048894206112003009 := rfl
  have hBridge15 : (q11EdgeS001G014082P02LogP2 * (q11EdgeS001G014082P02LogY ^ 2)) = N3.frac (1171068264806926200789788460499912676805856305273943986010761890625) (84877128875035369035970018937650366896676624138990216873430394256459729729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (84877128875035369035970018937650366896676624138990216873430394256459729729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (84877128875035369035970018937650366896676624138990216873430394256459729729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1171068264806926200789788460499912676805856305273943986010761890625 : Int) * 84877128875035369035970018937650366896676624138990216873430394256459729729 = (1171068264806926200789788460499912676805856305273943986010761890625 : Int) * 84877128875035369035970018937650366896676624138990216873430394256459729729 := rfl
  have hBridge19 : (q11EdgeS001G014082P02LogP2 * (q11EdgeS001G014082P02LogY ^ 2)) = q11EdgeS001G014082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P02LogY ^ 2) 2 q11EdgeS001G014082P02LogP2 q11EdgeS001G014082P02LogP3 q11EdgeS001G014082P02LogP2_exact hBridge19
theorem q11EdgeS001G014082P02LogP4_exact : (q11EdgeS001G014082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G014082P02LogP4 := by
  have hBridge1 : q11EdgeS001G014082P02LogP4 = N3.frac (12343631537582546879595232412522111826450540044662291005238019401929916952638953312890625) (373010371188406520067089222140967273119943276695373754413967587265926273660668754853857590974754561) := rfl
  have hBridge2 : q11EdgeS001G014082P02LogP3 = N3.frac (1171068264806926200789788460499912676805856305273943986010761890625) (84877128875035369035970018937650366896676624138990216873430394256459729729) := rfl
  have hBridge3 : q11EdgeS001G014082P02LogY = N3.frac (-102666881055) (2096356374497) := rfl
  have hInt4 : (2096356374497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2096356374497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4394710048894206112003009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102666881055 : Int) * (-102666881055 : Int) * (4394710048894206112003009 : Int) = (10540488465561517913025 : Int) * 2096356374497 * 2096356374497 := rfl
  have hBridge8 : (q11EdgeS001G014082P02LogY * q11EdgeS001G014082P02LogY) = N3.frac (10540488465561517913025) (4394710048894206112003009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P02LogY ^ 2) = (q11EdgeS001G014082P02LogY * q11EdgeS001G014082P02LogY) := pow_two q11EdgeS001G014082P02LogY
  have hBridge10 : (q11EdgeS001G014082P02LogY ^ 2) = N3.frac (10540488465561517913025) (4394710048894206112003009) := hBridge9.trans hBridge8
  have hInt11 : (84877128875035369035970018937650366896676624138990216873430394256459729729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4394710048894206112003009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (373010371188406520067089222140967273119943276695373754413967587265926273660668754853857590974754561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1171068264806926200789788460499912676805856305273943986010761890625 : Int) * (10540488465561517913025 : Int) * (373010371188406520067089222140967273119943276695373754413967587265926273660668754853857590974754561 : Int) = (12343631537582546879595232412522111826450540044662291005238019401929916952638953312890625 : Int) * 84877128875035369035970018937650366896676624138990216873430394256459729729 * 4394710048894206112003009 := rfl
  have hBridge15 : (q11EdgeS001G014082P02LogP3 * (q11EdgeS001G014082P02LogY ^ 2)) = N3.frac (12343631537582546879595232412522111826450540044662291005238019401929916952638953312890625) (373010371188406520067089222140967273119943276695373754413967587265926273660668754853857590974754561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (373010371188406520067089222140967273119943276695373754413967587265926273660668754853857590974754561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (373010371188406520067089222140967273119943276695373754413967587265926273660668754853857590974754561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12343631537582546879595232412522111826450540044662291005238019401929916952638953312890625 : Int) * 373010371188406520067089222140967273119943276695373754413967587265926273660668754853857590974754561 = (12343631537582546879595232412522111826450540044662291005238019401929916952638953312890625 : Int) * 373010371188406520067089222140967273119943276695373754413967587265926273660668754853857590974754561 := rfl
  have hBridge19 : (q11EdgeS001G014082P02LogP3 * (q11EdgeS001G014082P02LogY ^ 2)) = q11EdgeS001G014082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P02LogY ^ 2) 3 q11EdgeS001G014082P02LogP3 q11EdgeS001G014082P02LogP4 q11EdgeS001G014082P02LogP3_exact hBridge19
theorem q11EdgeS001G014082P02LogP5_exact : (q11EdgeS001G014082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G014082P02LogP5 := by
  have hBridge1 : q11EdgeS001G014082P02LogP5 = N3.frac (130107905845030219589828214690677982125161251343237641400447558021664970375654984328754561449715378580087890625) (1639272426603447988604734840646960695326035559968452031277675989944816217213854991074734513373022060471105751637319868474049) := rfl
  have hBridge2 : q11EdgeS001G014082P02LogP4 = N3.frac (12343631537582546879595232412522111826450540044662291005238019401929916952638953312890625) (373010371188406520067089222140967273119943276695373754413967587265926273660668754853857590974754561) := rfl
  have hBridge3 : q11EdgeS001G014082P02LogY = N3.frac (-102666881055) (2096356374497) := rfl
  have hInt4 : (2096356374497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2096356374497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4394710048894206112003009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102666881055 : Int) * (-102666881055 : Int) * (4394710048894206112003009 : Int) = (10540488465561517913025 : Int) * 2096356374497 * 2096356374497 := rfl
  have hBridge8 : (q11EdgeS001G014082P02LogY * q11EdgeS001G014082P02LogY) = N3.frac (10540488465561517913025) (4394710048894206112003009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P02LogY ^ 2) = (q11EdgeS001G014082P02LogY * q11EdgeS001G014082P02LogY) := pow_two q11EdgeS001G014082P02LogY
  have hBridge10 : (q11EdgeS001G014082P02LogY ^ 2) = N3.frac (10540488465561517913025) (4394710048894206112003009) := hBridge9.trans hBridge8
  have hInt11 : (373010371188406520067089222140967273119943276695373754413967587265926273660668754853857590974754561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4394710048894206112003009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1639272426603447988604734840646960695326035559968452031277675989944816217213854991074734513373022060471105751637319868474049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12343631537582546879595232412522111826450540044662291005238019401929916952638953312890625 : Int) * (10540488465561517913025 : Int) * (1639272426603447988604734840646960695326035559968452031277675989944816217213854991074734513373022060471105751637319868474049 : Int) = (130107905845030219589828214690677982125161251343237641400447558021664970375654984328754561449715378580087890625 : Int) * 373010371188406520067089222140967273119943276695373754413967587265926273660668754853857590974754561 * 4394710048894206112003009 := rfl
  have hBridge15 : (q11EdgeS001G014082P02LogP4 * (q11EdgeS001G014082P02LogY ^ 2)) = N3.frac (130107905845030219589828214690677982125161251343237641400447558021664970375654984328754561449715378580087890625) (1639272426603447988604734840646960695326035559968452031277675989944816217213854991074734513373022060471105751637319868474049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1639272426603447988604734840646960695326035559968452031277675989944816217213854991074734513373022060471105751637319868474049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1639272426603447988604734840646960695326035559968452031277675989944816217213854991074734513373022060471105751637319868474049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (130107905845030219589828214690677982125161251343237641400447558021664970375654984328754561449715378580087890625 : Int) * 1639272426603447988604734840646960695326035559968452031277675989944816217213854991074734513373022060471105751637319868474049 = (130107905845030219589828214690677982125161251343237641400447558021664970375654984328754561449715378580087890625 : Int) * 1639272426603447988604734840646960695326035559968452031277675989944816217213854991074734513373022060471105751637319868474049 := rfl
  have hBridge19 : (q11EdgeS001G014082P02LogP4 * (q11EdgeS001G014082P02LogY ^ 2)) = q11EdgeS001G014082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P02LogY ^ 2) 4 q11EdgeS001G014082P02LogP4 q11EdgeS001G014082P02LogP5 q11EdgeS001G014082P02LogP4_exact hBridge19
theorem q11EdgeS001G014082P02LogP6_exact : (q11EdgeS001G014082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G014082P02LogP6 := by
  have hBridge1 : q11EdgeS001G014082P02LogP6 = N3.frac (1371400880837905026921155896250772624251109502493600915131076209510580491420440991038079459844579967299217787679532880789824462890625) (7204127006069362810073424866982987010053965046518480240047381325646088906829498825294178780951139961581677998925957863665344558439559424671726413441) := rfl
  have hBridge2 : q11EdgeS001G014082P02LogP5 = N3.frac (130107905845030219589828214690677982125161251343237641400447558021664970375654984328754561449715378580087890625) (1639272426603447988604734840646960695326035559968452031277675989944816217213854991074734513373022060471105751637319868474049) := rfl
  have hBridge3 : q11EdgeS001G014082P02LogY = N3.frac (-102666881055) (2096356374497) := rfl
  have hInt4 : (2096356374497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2096356374497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4394710048894206112003009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-102666881055 : Int) * (-102666881055 : Int) * (4394710048894206112003009 : Int) = (10540488465561517913025 : Int) * 2096356374497 * 2096356374497 := rfl
  have hBridge8 : (q11EdgeS001G014082P02LogY * q11EdgeS001G014082P02LogY) = N3.frac (10540488465561517913025) (4394710048894206112003009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P02LogY ^ 2) = (q11EdgeS001G014082P02LogY * q11EdgeS001G014082P02LogY) := pow_two q11EdgeS001G014082P02LogY
  have hBridge10 : (q11EdgeS001G014082P02LogY ^ 2) = N3.frac (10540488465561517913025) (4394710048894206112003009) := hBridge9.trans hBridge8
  have hInt11 : (1639272426603447988604734840646960695326035559968452031277675989944816217213854991074734513373022060471105751637319868474049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4394710048894206112003009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7204127006069362810073424866982987010053965046518480240047381325646088906829498825294178780951139961581677998925957863665344558439559424671726413441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (130107905845030219589828214690677982125161251343237641400447558021664970375654984328754561449715378580087890625 : Int) * (10540488465561517913025 : Int) * (7204127006069362810073424866982987010053965046518480240047381325646088906829498825294178780951139961581677998925957863665344558439559424671726413441 : Int) = (1371400880837905026921155896250772624251109502493600915131076209510580491420440991038079459844579967299217787679532880789824462890625 : Int) * 1639272426603447988604734840646960695326035559968452031277675989944816217213854991074734513373022060471105751637319868474049 * 4394710048894206112003009 := rfl
  have hBridge15 : (q11EdgeS001G014082P02LogP5 * (q11EdgeS001G014082P02LogY ^ 2)) = N3.frac (1371400880837905026921155896250772624251109502493600915131076209510580491420440991038079459844579967299217787679532880789824462890625) (7204127006069362810073424866982987010053965046518480240047381325646088906829498825294178780951139961581677998925957863665344558439559424671726413441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7204127006069362810073424866982987010053965046518480240047381325646088906829498825294178780951139961581677998925957863665344558439559424671726413441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7204127006069362810073424866982987010053965046518480240047381325646088906829498825294178780951139961581677998925957863665344558439559424671726413441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1371400880837905026921155896250772624251109502493600915131076209510580491420440991038079459844579967299217787679532880789824462890625 : Int) * 7204127006069362810073424866982987010053965046518480240047381325646088906829498825294178780951139961581677998925957863665344558439559424671726413441 = (1371400880837905026921155896250772624251109502493600915131076209510580491420440991038079459844579967299217787679532880789824462890625 : Int) * 7204127006069362810073424866982987010053965046518480240047381325646088906829498825294178780951139961581677998925957863665344558439559424671726413441 := rfl
  have hBridge19 : (q11EdgeS001G014082P02LogP5 * (q11EdgeS001G014082P02LogY ^ 2)) = q11EdgeS001G014082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P02LogY ^ 2) 5 q11EdgeS001G014082P02LogP5 q11EdgeS001G014082P02LogP6 q11EdgeS001G014082P02LogP5_exact hBridge19
def q11EdgeS001G014082P02LogPositive : QI := ⟨((177058207507 : Rat) / 137438953472), ((708232830029 : Rat) / 549755813888)⟩
theorem q11EdgeS001G014082P02LogPositive_exact : logPos q11EdgeS001G014082P02LogArgument q11EdgeS001G014082P02LogK = q11EdgeS001G014082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G014082P02LogArgument q11EdgeS001G014082P02LogK q11EdgeS001G014082P02LogDown q11EdgeS001G014082P02LogUp q11EdgeS001G014082P02LogY q11EdgeS001G014082P02LogH0 q11EdgeS001G014082P02LogP6 q11EdgeS001G014082P02LogPositive
    q11EdgeS001G014082P02LogDown_exact q11EdgeS001G014082P02LogUp_exact q11EdgeS001G014082P02LogY_exact q11EdgeS001G014082P02LogH0_exact q11EdgeS001G014082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P02LogDown = N3.frac (996844746721) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G014082P02LogUp = N3.frac (498422373361) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G014082P02LogY = N3.frac (-102666881055) (2096356374497) := rfl
  have hBridge7 : q11EdgeS001G014082P02LogH0 = N3.frac (18046433749823239585752269787845806303383258319235834572536051366174406456497906084188661036113022369615532228800458861944964) (18031996692637927874652083247116567648586391159652972344054435889392978389352404901822079647103242665182163268010518553214539) := rfl
  have hBridge8 : q11EdgeS001G014082P02LogP6 = N3.frac (1371400880837905026921155896250772624251109502493600915131076209510580491420440991038079459844579967299217787679532880789824462890625) (7204127006069362810073424866982987010053965046518480240047381325646088906829498825294178780951139961581677998925957863665344558439559424671726413441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (996844746721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 996844746720 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G014082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2096356374497 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2096356374496 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-102666881055 : Int) * 1 < (0 : Int) * 2096356374497 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102666881054 rfl
  have hBridge16 : q11EdgeS001G014082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G014082P02LogY) = N3.frac (102666881055) (2096356374497) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-102666881055) (2096356374497))
  have hInt18 : (2096356374497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (18031996692637927874652083247116567648586391159652972344054435889392978389352404901822079647103242665182163268010518553214539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37801491211520341330420217901173519084933207318543196607851764934698383874391478007671706118346126981833687442598056012277784743069211883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-102666881055 : Int) * (18046433749823239585752269787845806303383258319235834572536051366174406456497906084188661036113022369615532228800458861944964 : Int) * (37801491211520341330420217901173519084933207318543196607851764934698383874391478007671706118346126981833687442598056012277784743069211883 : Int) = (-1852771067260040165825195755005035480430018225939324646552215555310398038054494555801958078774328727157872093414775755308724284944257020 : Int) * 2096356374497 * 18031996692637927874652083247116567648586391159652972344054435889392978389352404901822079647103242665182163268010518553214539 := rfl
  have hBridge22 : (q11EdgeS001G014082P02LogY * q11EdgeS001G014082P02LogH0) = N3.frac (-1852771067260040165825195755005035480430018225939324646552215555310398038054494555801958078774328727157872093414775755308724284944257020) (37801491211520341330420217901173519084933207318543196607851764934698383874391478007671706118346126981833687442598056012277784743069211883) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (37801491211520341330420217901173519084933207318543196607851764934698383874391478007671706118346126981833687442598056012277784743069211883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37801491211520341330420217901173519084933207318543196607851764934698383874391478007671706118346126981833687442598056012277784743069211883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1852771067260040165825195755005035480430018225939324646552215555310398038054494555801958078774328727157872093414775755308724284944257020 : Int) * (37801491211520341330420217901173519084933207318543196607851764934698383874391478007671706118346126981833687442598056012277784743069211883 : Int) = (-3705542134520080331650391510010070960860036451878649293104431110620796076108989111603916157548657454315744186829551510617448569888514040 : Int) * 1 * 37801491211520341330420217901173519084933207318543196607851764934698383874391478007671706118346126981833687442598056012277784743069211883 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G014082P02LogY * q11EdgeS001G014082P02LogH0)) = N3.frac (-3705542134520080331650391510010070960860036451878649293104431110620796076108989111603916157548657454315744186829551510617448569888514040) (37801491211520341330420217901173519084933207318543196607851764934698383874391478007671706118346126981833687442598056012277784743069211883) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2096356374497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7204127006069362810073424866982987010053965046518480240047381325646088906829498825294178780951139961581677998925957863665344558439559424671726413441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15102417571859496535032448944516379126976376253239043188136062583330296666848818180325225028713678895160582355570090887016469126232662139206807558463047650414177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (102666881055 : Int) * (1371400880837905026921155896250772624251109502493600915131076209510580491420440991038079459844579967299217787679532880789824462890625 : Int) * (15102417571859496535032448944516379126976376253239043188136062583330296666848818180325225028713678895160582355570090887016469126232662139206807558463047650414177 : Int) = (140797451111707424134300885263489993465838867744290751052401350935963027076665863222552824879502140289144582202234846730010402585921058349609375 : Int) * 2096356374497 * 7204127006069362810073424866982987010053965046518480240047381325646088906829498825294178780951139961581677998925957863665344558439559424671726413441 := rfl
  have hBridge32 : ((-q11EdgeS001G014082P02LogY) * q11EdgeS001G014082P02LogP6) = N3.frac (140797451111707424134300885263489993465838867744290751052401350935963027076665863222552824879502140289144582202234846730010402585921058349609375) (15102417571859496535032448944516379126976376253239043188136062583330296666848818180325225028713678895160582355570090887016469126232662139206807558463047650414177) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2096356374497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2096356374497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4394710048894206112003009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-102666881055 : Int) * (-102666881055 : Int) * (4394710048894206112003009 : Int) = (10540488465561517913025 : Int) * 2096356374497 * 2096356374497 := rfl
  have hBridge37 : (q11EdgeS001G014082P02LogY * q11EdgeS001G014082P02LogY) = N3.frac (10540488465561517913025) (4394710048894206112003009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G014082P02LogY ^ 2) = (q11EdgeS001G014082P02LogY * q11EdgeS001G014082P02LogY) := pow_two q11EdgeS001G014082P02LogY
  have hBridge39 : (q11EdgeS001G014082P02LogY ^ 2) = N3.frac (10540488465561517913025) (4394710048894206112003009) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4394710048894206112003009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4394710048894206112003009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4394710048894206112003009 - (10540488465561517913025 : Int) * 1) * (4394710048894206112003009 : Int) = (4384169560428644594089984 : Int) * 1 * 4394710048894206112003009 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G014082P02LogY ^ 2)) = N3.frac (4384169560428644594089984) (4394710048894206112003009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (15102417571859496535032448944516379126976376253239043188136062583330296666848818180325225028713678895160582355570090887016469126232662139206807558463047650414177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4394710048894206112003009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (15066195191668946057999677777126261017832710023496177292977488338887875487225467262620211081775496142643458893031495336717446790018479385387271118528077314916352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4384169560428644594089984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (140797451111707424134300885263489993465838867744290751052401350935963027076665863222552824879502140289144582202234846730010402585921058349609375 : Int) * 4394710048894206112003009 * (15066195191668946057999677777126261017832710023496177292977488338887875487225467262620211081775496142643458893031495336717446790018479385387271118528077314916352 : Int) = (140797451111707424134300885263489993465838867744290751052401350935963027076665863222552824879502140289144582202234846730010402585921058349609375 : Int) * 15102417571859496535032448944516379126976376253239043188136062583330296666848818180325225028713678895160582355570090887016469126232662139206807558463047650414177 * (4384169560428644594089984 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G014082P02LogY) * q11EdgeS001G014082P02LogP6) / ((1 : Rat) - (q11EdgeS001G014082P02LogY ^ 2))) = N3.frac (140797451111707424134300885263489993465838867744290751052401350935963027076665863222552824879502140289144582202234846730010402585921058349609375) (15066195191668946057999677777126261017832710023496177292977488338887875487225467262620211081775496142643458893031495336717446790018479385387271118528077314916352) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15066195191668946057999677777126261017832710023496177292977488338887875487225467262620211081775496142643458893031495336717446790018479385387271118528077314916352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7533097595834473028999838888563130508916355011748088646488744169443937743612733631310105540887748071321729446515747668358723395009239692693635559264038657458176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (140797451111707424134300885263489993465838867744290751052401350935963027076665863222552824879502140289144582202234846730010402585921058349609375 : Int) * (7533097595834473028999838888563130508916355011748088646488744169443937743612733631310105540887748071321729446515747668358723395009239692693635559264038657458176 : Int) = (140797451111707424134300885263489993465838867744290751052401350935963027076665863222552824879502140289144582202234846730010402585921058349609375 : Int) * 1 * 15066195191668946057999677777126261017832710023496177292977488338887875487225467262620211081775496142643458893031495336717446790018479385387271118528077314916352 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G014082P02LogY) * q11EdgeS001G014082P02LogP6) / ((1 : Rat) - (q11EdgeS001G014082P02LogY ^ 2)))) = N3.frac (140797451111707424134300885263489993465838867744290751052401350935963027076665863222552824879502140289144582202234846730010402585921058349609375) (7533097595834473028999838888563130508916355011748088646488744169443937743612733631310105540887748071321729446515747668358723395009239692693635559264038657458176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G014082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G014082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G014082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G014082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((498422373361 : Int) * 1099511627776 - (996844746721 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G014082P02LogUp - q11EdgeS001G014082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (996844746721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (996844746721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (996844746721 : Int) = (1 : Int) * 1099511627776 * (996844746721 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G014082P02LogUp - q11EdgeS001G014082P02LogDown) / q11EdgeS001G014082P02LogDown) = N3.frac (1) (996844746721) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (37801491211520341330420217901173519084933207318543196607851764934698383874391478007671706118346126981833687442598056012277784743069211883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7533097595834473028999838888563130508916355011748088646488744169443937743612733631310105540887748071321729446515747668358723395009239692693635559264038657458176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (82864073554179203318998227774194435598079905129228975111376185863883315179740069944411160949765228784539023911673224351945957345101636619629991151904425232039936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3705542134520080331650391510010070960860036451878649293104431110620796076108989111603916157548657454315744186829551510617448569888514040 : Int) * 7533097595834473028999838888563130508916355011748088646488744169443937743612733631310105540887748071321729446515747668358723395009239692693635559264038657458176 - (140797451111707424134300885263489993465838867744290751052401350935963027076665863222552824879502140289144582202234846730010402585921058349609375 : Int) * 37801491211520341330420217901173519084933207318543196607851764934698383874391478007671706118346126981833687442598056012277784743069211883) * (82864073554179203318998227774194435598079905129228975111376185863883315179740069944411160949765228784539023911673224351945957345101636619629991151904425232039936 : Int) = (-8122862515524362550227484099936120840987270831081210867140904417147097131838961623855280066486225866310687371481631554811202226757878601358311254157615749390805 : Int) * 37801491211520341330420217901173519084933207318543196607851764934698383874391478007671706118346126981833687442598056012277784743069211883 * 7533097595834473028999838888563130508916355011748088646488744169443937743612733631310105540887748071321729446515747668358723395009239692693635559264038657458176 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G014082P02LogY * q11EdgeS001G014082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G014082P02LogY) * q11EdgeS001G014082P02LogP6) / ((1 : Rat) - (q11EdgeS001G014082P02LogY ^ 2))))) = N3.frac (-8122862515524362550227484099936120840987270831081210867140904417147097131838961623855280066486225866310687371481631554811202226757878601358311254157615749390805) (82864073554179203318998227774194435598079905129228975111376185863883315179740069944411160949765228784539023911673224351945957345101636619629991151904425232039936) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G014082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (82864073554179203318998227774194435598079905129228975111376185863883315179740069944411160949765228784539023911673224351945957345101636619629991151904425232039936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (39512669350709535274027933013055055426635696949591147952735989505712182607526812526898937678225149528760444598995792556736925766516512212576861930801594368000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-8122862515524362550227484099936120840987270831081210867140904417147097131838961623855280066486225866310687371481631554811202226757878601358311254157615749390805 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 82864073554179203318998227774194435598079905129228975111376185863883315179740069944411160949765228784539023911673224351945957345101636619629991151904425232039936) * (39512669350709535274027933013055055426635696949591147952735989505712182607526812526898937678225149528760444598995792556736925766516512212576861930801594368000000000000000000000 : Int) = (50902908035306034112877312538753037826064119995440031211706410199655881529050813833758353590268427437579333270887896855913249989245400740878415250378140865345020695826171861287 : Int) * 82864073554179203318998227774194435598079905129228975111376185863883315179740069944411160949765228784539023911673224351945957345101636619629991151904425232039936 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G014082P02LogY * q11EdgeS001G014082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G014082P02LogY) * q11EdgeS001G014082P02LogP6) / ((1 : Rat) - (q11EdgeS001G014082P02LogY ^ 2))))) + ((q11EdgeS001G014082P02LogK : Rat) * L2.lo)) = N3.frac (50902908035306034112877312538753037826064119995440031211706410199655881529050813833758353590268427437579333270887896855913249989245400740878415250378140865345020695826171861287) (39512669350709535274027933013055055426635696949591147952735989505712182607526812526898937678225149528760444598995792556736925766516512212576861930801594368000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (37801491211520341330420217901173519084933207318543196607851764934698383874391478007671706118346126981833687442598056012277784743069211883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7533097595834473028999838888563130508916355011748088646488744169443937743612733631310105540887748071321729446515747668358723395009239692693635559264038657458176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (82864073554179203318998227774194435598079905129228975111376185863883315179740069944411160949765228784539023911673224351945957345101636619629991151904425232039936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3705542134520080331650391510010070960860036451878649293104431110620796076108989111603916157548657454315744186829551510617448569888514040 : Int) * 7533097595834473028999838888563130508916355011748088646488744169443937743612733631310105540887748071321729446515747668358723395009239692693635559264038657458176 + (140797451111707424134300885263489993465838867744290751052401350935963027076665863222552824879502140289144582202234846730010402585921058349609375 : Int) * 37801491211520341330420217901173519084933207318543196607851764934698383874391478007671706118346126981833687442598056012277784743069211883) * (82864073554179203318998227774194435598079905129228975111376185863883315179740069944411160949765228784539023911673224351945957345101636619629991151904425232039936 : Int) = (-8122862515524359452683559642372789886367795034301354618685814042750573979009241032668684379837234970148540022434545193630393777591250541129454363894332057984555 : Int) * 37801491211520341330420217901173519084933207318543196607851764934698383874391478007671706118346126981833687442598056012277784743069211883 * 7533097595834473028999838888563130508916355011748088646488744169443937743612733631310105540887748071321729446515747668358723395009239692693635559264038657458176 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G014082P02LogY * q11EdgeS001G014082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G014082P02LogY) * q11EdgeS001G014082P02LogP6) / ((1 : Rat) - (q11EdgeS001G014082P02LogY ^ 2))))) = N3.frac (-8122862515524359452683559642372789886367795034301354618685814042750573979009241032668684379837234970148540022434545193630393777591250541129454363894332057984555) (82864073554179203318998227774194435598079905129228975111376185863883315179740069944411160949765228784539023911673224351945957345101636619629991151904425232039936) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (82864073554179203318998227774194435598079905129228975111376185863883315179740069944411160949765228784539023911673224351945957345101636619629991151904425232039936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (996844746721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (82864073554179203318998227774194435598079905129228975111376185863883315179740069944411160949765228784539023911673224351945957345101636619629991151904425232039936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-8122862515524359452683559642372789886367795034301354618685814042750573979009241032668684379837234970148540022434545193630393777591250541129454363894332057984555 : Int) * 996844746721 + (1 : Int) * 82864073554179203318998227774194435598079905129228975111376185863883315179740069944411160949765228784539023911673224351945957345101636619629991151904425232039936) * (82864073554179203318998227774194435598079905129228975111376185863883315179740069944411160949765228784539023911673224351945957345101636619629991151904425232039936 : Int) = (-8122862515441233094414881864732898959866555213761952393135718230248034987797511555874027012825879724128536325284982890307746979334145000040783629710918513860139 : Int) * 82864073554179203318998227774194435598079905129228975111376185863883315179740069944411160949765228784539023911673224351945957345101636619629991151904425232039936 * 996844746721 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G014082P02LogY * q11EdgeS001G014082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G014082P02LogY) * q11EdgeS001G014082P02LogP6) / ((1 : Rat) - (q11EdgeS001G014082P02LogY ^ 2))))) + ((q11EdgeS001G014082P02LogUp - q11EdgeS001G014082P02LogDown) / q11EdgeS001G014082P02LogDown)) = N3.frac (-8122862515441233094414881864732898959866555213761952393135718230248034987797511555874027012825879724128536325284982890307746979334145000040783629710918513860139) (82864073554179203318998227774194435598079905129228975111376185863883315179740069944411160949765228784539023911673224351945957345101636619629991151904425232039936) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G014082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (82864073554179203318998227774194435598079905129228975111376185863883315179740069944411160949765228784539023911673224351945957345101636619629991151904425232039936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (39512669350709535274027933013055055426635696949591147952735989505712182607526812526898937678225149528760444598995792556736925766516512212576861930801594368000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-8122862515441233094414881864732898959866555213761952393135718230248034987797511555874027012825879724128536325284982890307746979334145000040783629710918513860139 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 82864073554179203318998227774194435598079905129228975111376185863883315179740069944411160949765228784539023911673224351945957345101636619629991151904425232039936) * (39512669350709535274027933013055055426635696949591147952735989505712182607526812526898937678225149528760444598995792556736925766516512212576861930801594368000000000000000000000 : Int) = (50902908035345673326428991378585143599874846195957517471739705829709172894800269495393285003928394040892289779570233244535788219782376625326189917706451120762809192942169581273 : Int) * 82864073554179203318998227774194435598079905129228975111376185863883315179740069944411160949765228784539023911673224351945957345101636619629991151904425232039936 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G014082P02LogY * q11EdgeS001G014082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G014082P02LogY) * q11EdgeS001G014082P02LogP6) / ((1 : Rat) - (q11EdgeS001G014082P02LogY ^ 2))))) + ((q11EdgeS001G014082P02LogUp - q11EdgeS001G014082P02LogDown) / q11EdgeS001G014082P02LogDown)) + ((q11EdgeS001G014082P02LogK : Rat) * L2.hi)) = N3.frac (50902908035345673326428991378585143599874846195957517471739705829709172894800269495393285003928394040892289779570233244535788219782376625326189917706451120762809192942169581273) (39512669350709535274027933013055055426635696949591147952735989505712182607526812526898937678225149528760444598995792556736925766516512212576861930801594368000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (39512669350709535274027933013055055426635696949591147952735989505712182607526812526898937678225149528760444598995792556736925766516512212576861930801594368000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1416465660056 : Int) * 39512669350709535274027933013055055426635696949591147952735989505712182607526812526898937678225149528760444598995792556736925766516512212576861930801594368000000000000000000000 ≤ (50902908035306034112877312538753037826064119995440031211706410199655881529050813833758353590268427437579333270887896855913249989245400740878415250378140865345020695826171861287 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4104811905727063346265751443463772381047270768624278922311535528002450941513402681417838837632843390150286217148641304539847513993016600473298737836768516242392346397048307712 rfl
  have hInt115 : (50902908035306034112877312538753037826064119995440031211706410199655881529050813833758353590268427437579333270887896855913249989245400740878415250378140865345020695826171861287 : Int) * 1099511627776 < ((1416465660056 : Int)+1) * 39512669350709535274027933013055055426635696949591147952735989505712182607526812526898937678225149528760444598995792556736925766516512212576861930801594368000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35407857444982471927762181569591283045588426180966869030424453977709731666013409845481098840592306138610158381847151252197078252523495612103563192964825851757607653602951692287 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G014082P02LogY * q11EdgeS001G014082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G014082P02LogY) * q11EdgeS001G014082P02LogP6) / ((1 : Rat) - (q11EdgeS001G014082P02LogY ^ 2))))) + ((q11EdgeS001G014082P02LogK : Rat) * L2.lo))) = N3.frac (1416465660056) 1099511627776 := root129_rdn_cert (1416465660056 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (39512669350709535274027933013055055426635696949591147952735989505712182607526812526898937678225149528760444598995792556736925766516512212576861930801594368000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1416465660058 : Int)-1) * 39512669350709535274027933013055055426635696949591147952735989505712182607526812526898937678225149528760444598995792556736925766516512212576861930801594368000000000000000000000 < (50902908035345673326428991378585143599874846195957517471739705829709172894800269495393285003928394040892289779570233244535788219782376625326189917706451120762809192942169581273 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8175918770984407553611624338848352214044665139956421127297441203880437044149102249905582933834179073799401171317185046304027013106511722903730749002127558341726938508556238847 rfl
  have hInt119 : (50902908035345673326428991378585143599874846195957517471739705829709172894800269495393285003928394040892289779570233244535788219782376625326189917706451120762809192942169581273 : Int) * 1099511627776 ≤ (1416465660058 : Int) * 39512669350709535274027933013055055426635696949591147952735989505712182607526812526898937678225149528760444598995792556736925766516512212576861930801594368000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31336750579725127720416308674206703212591031809634726825438548301831745563377710276993354744390970454961043427678607510432898753410000489673131181799466809658273061491443761152 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G014082P02LogY * q11EdgeS001G014082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G014082P02LogY) * q11EdgeS001G014082P02LogP6) / ((1 : Rat) - (q11EdgeS001G014082P02LogY ^ 2))))) + ((q11EdgeS001G014082P02LogUp - q11EdgeS001G014082P02LogDown) / q11EdgeS001G014082P02LogDown)) + ((q11EdgeS001G014082P02LogK : Rat) * L2.hi))) = N3.frac (1416465660058) 1099511627776 := root129_rup_cert (1416465660058 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G014082P02LogPositive.lo = N3.frac (177058207507) (137438953472) := rfl
  have hBridge122 : q11EdgeS001G014082P02LogPositive.hi = N3.frac (708232830029) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1416465660056 : Int) * 137438953472 = (177058207507 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G014082P02LogY * q11EdgeS001G014082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G014082P02LogY) * q11EdgeS001G014082P02LogP6) / ((1 : Rat) - (q11EdgeS001G014082P02LogY ^ 2))))) + ((q11EdgeS001G014082P02LogK : Rat) * L2.lo))) = q11EdgeS001G014082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1416465660058 : Int) * 549755813888 = (708232830029 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G014082P02LogY * q11EdgeS001G014082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G014082P02LogY) * q11EdgeS001G014082P02LogP6) / ((1 : Rat) - (q11EdgeS001G014082P02LogY ^ 2))))) + ((q11EdgeS001G014082P02LogUp - q11EdgeS001G014082P02LogDown) / q11EdgeS001G014082P02LogDown)) + ((q11EdgeS001G014082P02LogK : Rat) * L2.hi))) = q11EdgeS001G014082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G014082P02LogValue : QI := ⟨((177058207507 : Rat) / 137438953472), ((708232830029 : Rat) / 549755813888)⟩
theorem q11EdgeS001G014082P02LogValue_exact : logI q11EdgeS001G014082P02LogArgument = q11EdgeS001G014082P02LogValue := by
  refine q11LogI082_exact q11EdgeS001G014082P02LogArgument q11EdgeS001G014082P02LogK q11EdgeS001G014082P02LogPositive q11EdgeS001G014082P02LogValue q11EdgeS001G014082P02LogK_exact q11EdgeS001G014082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P02LogArgument = N3.frac (568624884700166186589161596744338902521) (156797152873339593881901886338025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (156797152873339593881901886338025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156797152873339593881901886338024999999 rfl
  have hInt7 : (0 : Int) * 156797152873339593881901886338025000000 < (568624884700166186589161596744338902521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 568624884700166186589161596744338902520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G014082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G014082P02LogPositive.lo = N3.frac (177058207507) (137438953472) := rfl
  have hBridge10 : q11EdgeS001G014082P02LogPositive.hi = N3.frac (708232830029) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G014082P02LogValue.lo = N3.frac (177058207507) (137438953472) := rfl
  have hBridge12 : q11EdgeS001G014082P02LogValue.hi = N3.frac (708232830029) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (177058207507 : Int) * 137438953472 = (177058207507 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS001G014082P02LogPositive.lo = q11EdgeS001G014082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (708232830029 : Int) * 549755813888 = (708232830029 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G014082P02LogPositive.hi = q11EdgeS001G014082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G014082P02AtanMagnitude : Rat := ((23815782084190145461 : Rat) / 1197250357500000000)
def q11EdgeS001G014082P02AtanReduced : Rat := ((1197250357500000000 : Rat) / 23815782084190145461)
def q11EdgeS001G014082P02AtanRatio : Rat := ((1197250357500000000 : Rat) / 23815782084190145461)
def q11EdgeS001G014082P02AtanDown : Rat := ((1727308761 : Rat) / 34359738368)
def q11EdgeS001G014082P02AtanUp : Rat := ((55273880353 : Rat) / 1099511627776)
def q11EdgeS001G014082P02AtanIndex : Nat := 0
theorem q11EdgeS001G014082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G014082P02AtanArgument = q11EdgeS001G014082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G014082P02AtanArgument = N3.frac (23815782084190145461) (1197250357500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1197250357500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197250357499999999 rfl
  have hInt5 : (0 : Int) * 1197250357500000000 ≤ (23815782084190145461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23815782084190145461 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G014082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G014082P02AtanMagnitude = N3.frac (23815782084190145461) (1197250357500000000) := rfl
  have hInt8 : (1197250357500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1197250357500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (23815782084190145461 : Int) * 1197250357500000000 = (23815782084190145461 : Int) * 1197250357500000000 := rfl
  have hBridge11 : q11EdgeS001G014082P02AtanArgument = q11EdgeS001G014082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G014082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G014082P02AtanMagnitude = q11EdgeS001G014082P02AtanReduced := by
  have hBridge1 : q11EdgeS001G014082P02AtanMagnitude = N3.frac (23815782084190145461) (1197250357500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1197250357500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197250357499999999 rfl
  have hInt5 : (1 : Int) * 1197250357500000000 < (23815782084190145461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22618531726690145460 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G014082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1197250357500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23815782084190145461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (23815782084190145461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1197250357500000000 * (23815782084190145461 : Int) = (1197250357500000000 : Int) * 1 * (23815782084190145461 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G014082P02AtanMagnitude) = N3.frac (1197250357500000000) (23815782084190145461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G014082P02AtanReduced = N3.frac (1197250357500000000) (23815782084190145461) := rfl
  have hInt14 : (23815782084190145461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (23815782084190145461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1197250357500000000 : Int) * 23815782084190145461 = (1197250357500000000 : Int) * 23815782084190145461 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G014082P02AtanMagnitude) = q11EdgeS001G014082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G014082P02AtanIndex_exact : atIdx q11EdgeS001G014082P02AtanReduced = q11EdgeS001G014082P02AtanIndex := by
  have hBridge1 : q11EdgeS001G014082P02AtanReduced = N3.frac (1197250357500000000) (23815782084190145461) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (23815782084190145461 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23815782084190145460 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1197250357500000000 : Int) * 8 < (1 : Int) * 23815782084190145461 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14237779224190145460 rfl
  have hBridge13 : q11EdgeS001G014082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G014082P02AtanIndex]
theorem q11EdgeS001G014082P02AtanRatio_exact : (q11EdgeS001G014082P02AtanReduced - (q11EdgeS001G014082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G014082P02AtanReduced * ((q11EdgeS001G014082P02AtanIndex : Rat) / 4)) = q11EdgeS001G014082P02AtanRatio := by
  have hBridge1 : q11EdgeS001G014082P02AtanReduced = N3.frac (1197250357500000000) (23815782084190145461) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G014082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G014082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G014082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G014082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (23815782084190145461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23815782084190145461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1197250357500000000 : Int) * 1 - (0 : Int) * 23815782084190145461) * (23815782084190145461 : Int) = (1197250357500000000 : Int) * 23815782084190145461 * 1 := rfl
  have hBridge16 : (q11EdgeS001G014082P02AtanReduced - ((q11EdgeS001G014082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1197250357500000000) (23815782084190145461) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (23815782084190145461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1197250357500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 23815782084190145461 * 1 := rfl
  have hBridge22 : (q11EdgeS001G014082P02AtanReduced * ((q11EdgeS001G014082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G014082P02AtanReduced * ((q11EdgeS001G014082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (23815782084190145461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23815782084190145461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1197250357500000000 : Int) * 1 * (23815782084190145461 : Int) = (1197250357500000000 : Int) * 23815782084190145461 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G014082P02AtanReduced - ((q11EdgeS001G014082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G014082P02AtanReduced * ((q11EdgeS001G014082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1197250357500000000) (23815782084190145461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G014082P02AtanRatio = N3.frac (1197250357500000000) (23815782084190145461) := rfl
  have hInt35 : (23815782084190145461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (23815782084190145461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1197250357500000000 : Int) * 23815782084190145461 = (1197250357500000000 : Int) * 23815782084190145461 := rfl
  have hBridge38 : ((q11EdgeS001G014082P02AtanReduced - ((q11EdgeS001G014082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G014082P02AtanReduced * ((q11EdgeS001G014082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G014082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G014082P02AtanDown_exact : rdn q11EdgeS001G014082P02AtanRatio = q11EdgeS001G014082P02AtanDown := by
  have hBridge1 : q11EdgeS001G014082P02AtanRatio = N3.frac (1197250357500000000) (23815782084190145461) := rfl
  have hInt2 : 0 < (23815782084190145461 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (55273880352 : Int) * 23815782084190145461 ≤ (1197250357500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19391638891210117728 rfl
  have hInt4 : (1197250357500000000 : Int) * 1099511627776 < ((55273880352 : Int)+1) * 23815782084190145461 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4424143192980027732 rfl
  have hBridge5 : (rdn q11EdgeS001G014082P02AtanRatio) = N3.frac (55273880352) 1099511627776 := root129_rdn_cert (55273880352 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G014082P02AtanDown = N3.frac (1727308761) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (55273880352 : Int) * 34359738368 = (1727308761 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G014082P02AtanRatio) = q11EdgeS001G014082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G014082P02AtanUp_exact : rup q11EdgeS001G014082P02AtanRatio = q11EdgeS001G014082P02AtanUp := by
  have hBridge1 : q11EdgeS001G014082P02AtanRatio = N3.frac (1197250357500000000) (23815782084190145461) := rfl
  have hInt2 : 0 < (23815782084190145461 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((55273880353 : Int)-1) * 23815782084190145461 < (1197250357500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19391638891210117727 rfl
  have hInt4 : (1197250357500000000 : Int) * 1099511627776 ≤ (55273880353 : Int) * 23815782084190145461 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4424143192980027733 rfl
  have hBridge5 : (rup q11EdgeS001G014082P02AtanRatio) = N3.frac (55273880353) 1099511627776 := root129_rup_cert (55273880353 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G014082P02AtanUp = N3.frac (55273880353) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (55273880353 : Int) * 1099511627776 = (55273880353 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G014082P02AtanRatio) = q11EdgeS001G014082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G014082P02AtanH0 : Rat := ((882254255276797160017969544217066593354494972083810161010350234376948876811421211182325360760616472752061133 : Rat) / (385 * 2 ^ 350))
def q11EdgeS001G014082P02AtanH1 : Rat := ((746795467565727353471475289393315357866300948231431174329516617680013312945213051868201 : Rat) / (1155 * 2 ^ 280))
def q11EdgeS001G014082P02AtanH2 : Rat := ((126475580665000485125922116168565080312751164021508771036656291693 : Rat) / (385 * 2 ^ 210))
def q11EdgeS001G014082P02AtanH3 : Rat := ((15301688480299433103954913915343894793718311 : Rat) / (77 * 2 ^ 140))
def q11EdgeS001G014082P02AtanH4 : Rat := ((12959655467889078141575 : Rat) / (99 * 2 ^ 70))
def q11EdgeS001G014082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G014082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G014082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G014082P02AtanP1 : Rat := ((2983595555827355121 : Rat) / (1 * 2 ^ 70))
def q11EdgeS001G014082P02AtanP2 : Rat := ((8901842440752744148528690806244924641 : Rat) / (1 * 2 ^ 140))
def q11EdgeS001G014082P02AtanP3 : Rat := ((26559497544905223225294383645569720354169927936990436561 : Rat) / (1 * 2 ^ 210))
def q11EdgeS001G014082P02AtanP4 : Rat := ((79242798839986773216235350506481958132995179805035410183779089371768978881 : Rat) / (1 * 2 ^ 280))
def q11EdgeS001G014082P02AtanP5 : Rat := ((236428462450305628249388761997724526556068309058170577521936852353442848600690211461136199601 : Rat) / (1 * 2 ^ 350))
def q11EdgeS001G014082P02AtanP6 : Rat := ((705406909837826579994775311310617874905832442575787580651321821876725316664799127618064750966080300773365506721 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS001G014082P02AtanH6_exact : hsum (-q11EdgeS001G014082P02AtanDown ^ 2) 6 0 = q11EdgeS001G014082P02AtanH6 := by
  have hBridge1 : q11EdgeS001G014082P02AtanDown = N3.frac (1727308761) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1727308761 : Int) * (1727308761 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2983595555827355121 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G014082P02AtanDown * q11EdgeS001G014082P02AtanDown) = N3.frac (2983595555827355121) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P02AtanDown ^ 2) = (q11EdgeS001G014082P02AtanDown * q11EdgeS001G014082P02AtanDown) := pow_two q11EdgeS001G014082P02AtanDown
  have hBridge8 : (q11EdgeS001G014082P02AtanDown ^ 2) = N3.frac (2983595555827355121) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P02AtanDown ^ 2)) = N3.frac (-2983595555827355121) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2983595555827355121) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G014082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G014082P02AtanH5_exact : hsum (-q11EdgeS001G014082P02AtanDown ^ 2) 5 1 = q11EdgeS001G014082P02AtanH5 := by
  have hBridge1 : q11EdgeS001G014082P02AtanDown = N3.frac (1727308761) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1727308761 : Int) * (1727308761 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2983595555827355121 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G014082P02AtanDown * q11EdgeS001G014082P02AtanDown) = N3.frac (2983595555827355121) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P02AtanDown ^ 2) = (q11EdgeS001G014082P02AtanDown * q11EdgeS001G014082P02AtanDown) := pow_two q11EdgeS001G014082P02AtanDown
  have hBridge8 : (q11EdgeS001G014082P02AtanDown ^ 2) = N3.frac (2983595555827355121) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P02AtanDown ^ 2)) = N3.frac (-2983595555827355121) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2983595555827355121) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2983595555827355121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G014082P02AtanDown ^ 2)) * q11EdgeS001G014082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G014082P02AtanDown ^ 2)) * q11EdgeS001G014082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G014082P02AtanDown ^ 2)) * q11EdgeS001G014082P02AtanH6)) = q11EdgeS001G014082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082P02AtanDown ^ 2) 5 0 q11EdgeS001G014082P02AtanH6 q11EdgeS001G014082P02AtanH5 q11EdgeS001G014082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fc82850118c0d284 : q11EdgeS001G014082P02AtanH4 = N3.frac (12959655467889078141575) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS001G014082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P02AtanH4_exact : hsum (-q11EdgeS001G014082P02AtanDown ^ 2) 4 2 = q11EdgeS001G014082P02AtanH4 := by
  have hBridge1 : q11EdgeS001G014082P02AtanDown = N3.frac (1727308761) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1727308761 : Int) * (1727308761 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2983595555827355121 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G014082P02AtanDown * q11EdgeS001G014082P02AtanDown) = N3.frac (2983595555827355121) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P02AtanDown ^ 2) = (q11EdgeS001G014082P02AtanDown * q11EdgeS001G014082P02AtanDown) := pow_two q11EdgeS001G014082P02AtanDown
  have hBridge8 : (q11EdgeS001G014082P02AtanDown ^ 2) = N3.frac (2983595555827355121) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P02AtanDown ^ 2)) = N3.frac (-2983595555827355121) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2983595555827355121) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P02AtanH4 = N3.frac (12959655467889078141575) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_fc82850118c0d284
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2983595555827355121 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-2983595555827355121 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G014082P02AtanDown ^ 2)) * q11EdgeS001G014082P02AtanH5) = N3.frac (-2983595555827355121) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-2983595555827355121 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12959655467889078141575 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G014082P02AtanDown ^ 2)) * q11EdgeS001G014082P02AtanH5)) = N3.frac (12959655467889078141575) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12959655467889078141575 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12959655467889078141575 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G014082P02AtanDown ^ 2)) * q11EdgeS001G014082P02AtanH5)) = q11EdgeS001G014082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082P02AtanDown ^ 2) 4 1 q11EdgeS001G014082P02AtanH5 q11EdgeS001G014082P02AtanH4 q11EdgeS001G014082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6ce0a1d368057b81 : q11EdgeS001G014082P02AtanH3 = N3.frac (15301688480299433103954913915343894793718311) (((77 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS001G014082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P02AtanH3_exact : hsum (-q11EdgeS001G014082P02AtanDown ^ 2) 3 3 = q11EdgeS001G014082P02AtanH3 := by
  have hBridge1 : q11EdgeS001G014082P02AtanDown = N3.frac (1727308761) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1727308761 : Int) * (1727308761 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2983595555827355121 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G014082P02AtanDown * q11EdgeS001G014082P02AtanDown) = N3.frac (2983595555827355121) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P02AtanDown ^ 2) = (q11EdgeS001G014082P02AtanDown * q11EdgeS001G014082P02AtanDown) := pow_two q11EdgeS001G014082P02AtanDown
  have hBridge8 : (q11EdgeS001G014082P02AtanDown ^ 2) = N3.frac (2983595555827355121) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P02AtanDown ^ 2)) = N3.frac (-2983595555827355121) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2983595555827355121) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P02AtanH3 = N3.frac (15301688480299433103954913915343894793718311) (((77 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_6ce0a1d368057b81
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082P02AtanH4 = N3.frac (12959655467889078141575) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_fc82850118c0d284
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2983595555827355121 : Int) * (12959655467889078141575 : Int) * (((11 * 2 ^ 140 : Nat) : Int) : Int) = (-4296263384338615121556056728836248806175 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082P02AtanDown ^ 2)) * q11EdgeS001G014082P02AtanH4) = N3.frac (-4296263384338615121556056728836248806175) (((11 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 140 : Nat) : Int) + (-4296263384338615121556056728836248806175 : Int) * 7) * (((77 * 2 ^ 140 : Nat) : Int) : Int) = (15301688480299433103954913915343894793718311 : Int) * 7 * ((11 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G014082P02AtanDown ^ 2)) * q11EdgeS001G014082P02AtanH4)) = N3.frac (15301688480299433103954913915343894793718311) (((77 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15301688480299433103954913915343894793718311 : Int) * ((77 * 2 ^ 140 : Nat) : Int) = (15301688480299433103954913915343894793718311 : Int) * ((77 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G014082P02AtanDown ^ 2)) * q11EdgeS001G014082P02AtanH4)) = q11EdgeS001G014082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082P02AtanDown ^ 2) 3 2 q11EdgeS001G014082P02AtanH4 q11EdgeS001G014082P02AtanH3 q11EdgeS001G014082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fc9091419c57d7a2 : q11EdgeS001G014082P02AtanH2 = N3.frac (126475580665000485125922116168565080312751164021508771036656291693) (((385 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS001G014082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P02AtanH2_exact : hsum (-q11EdgeS001G014082P02AtanDown ^ 2) 2 4 = q11EdgeS001G014082P02AtanH2 := by
  have hBridge1 : q11EdgeS001G014082P02AtanDown = N3.frac (1727308761) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1727308761 : Int) * (1727308761 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2983595555827355121 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G014082P02AtanDown * q11EdgeS001G014082P02AtanDown) = N3.frac (2983595555827355121) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P02AtanDown ^ 2) = (q11EdgeS001G014082P02AtanDown * q11EdgeS001G014082P02AtanDown) := pow_two q11EdgeS001G014082P02AtanDown
  have hBridge8 : (q11EdgeS001G014082P02AtanDown ^ 2) = N3.frac (2983595555827355121) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P02AtanDown ^ 2)) = N3.frac (-2983595555827355121) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2983595555827355121) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P02AtanH2 = N3.frac (126475580665000485125922116168565080312751164021508771036656291693) (((385 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_fc9091419c57d7a2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082P02AtanH3 = N3.frac (15301688480299433103954913915343894793718311) (((77 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_6ce0a1d368057b81
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2983595555827355121 : Int) * (15301688480299433103954913915343894793718311 : Int) * (((77 * 2 ^ 210 : Nat) : Int) : Int) = (-45654049746476024002102177670181714183899526455375688237320631 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((77 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082P02AtanDown ^ 2)) * q11EdgeS001G014082P02AtanH3) = N3.frac (-45654049746476024002102177670181714183899526455375688237320631) (((77 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 210 : Nat) : Int) + (-45654049746476024002102177670181714183899526455375688237320631 : Int) * 5) * (((385 * 2 ^ 210 : Nat) : Int) : Int) = (126475580665000485125922116168565080312751164021508771036656291693 : Int) * 5 * ((77 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G014082P02AtanDown ^ 2)) * q11EdgeS001G014082P02AtanH3)) = N3.frac (126475580665000485125922116168565080312751164021508771036656291693) (((385 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (126475580665000485125922116168565080312751164021508771036656291693 : Int) * ((385 * 2 ^ 210 : Nat) : Int) = (126475580665000485125922116168565080312751164021508771036656291693 : Int) * ((385 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G014082P02AtanDown ^ 2)) * q11EdgeS001G014082P02AtanH3)) = q11EdgeS001G014082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082P02AtanDown ^ 2) 2 3 q11EdgeS001G014082P02AtanH3 q11EdgeS001G014082P02AtanH2 q11EdgeS001G014082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e0524ac2ae705030 : q11EdgeS001G014082P02AtanH1 = N3.frac (746795467565727353471475289393315357866300948231431174329516617680013312945213051868201) (((1155 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS001G014082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P02AtanH1_exact : hsum (-q11EdgeS001G014082P02AtanDown ^ 2) 1 5 = q11EdgeS001G014082P02AtanH1 := by
  have hBridge1 : q11EdgeS001G014082P02AtanDown = N3.frac (1727308761) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1727308761 : Int) * (1727308761 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2983595555827355121 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G014082P02AtanDown * q11EdgeS001G014082P02AtanDown) = N3.frac (2983595555827355121) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P02AtanDown ^ 2) = (q11EdgeS001G014082P02AtanDown * q11EdgeS001G014082P02AtanDown) := pow_two q11EdgeS001G014082P02AtanDown
  have hBridge8 : (q11EdgeS001G014082P02AtanDown ^ 2) = N3.frac (2983595555827355121) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P02AtanDown ^ 2)) = N3.frac (-2983595555827355121) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2983595555827355121) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P02AtanH1 = N3.frac (746795467565727353471475289393315357866300948231431174329516617680013312945213051868201) (((1155 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_e0524ac2ae705030
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082P02AtanH2 = N3.frac (126475580665000485125922116168565080312751164021508771036656291693) (((385 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_fc9091419c57d7a2
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2983595555827355121 : Int) * (126475580665000485125922116168565080312751164021508771036656291693 : Int) * (((385 * 2 ^ 280 : Nat) : Int) : Int) = (-377351980392779610839181577913140397008561601214180450810386689821612286264073309853 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((385 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082P02AtanDown ^ 2)) * q11EdgeS001G014082P02AtanH2) = N3.frac (-377351980392779610839181577913140397008561601214180450810386689821612286264073309853) (((385 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 280 : Nat) : Int) + (-377351980392779610839181577913140397008561601214180450810386689821612286264073309853 : Int) * 3) * (((1155 * 2 ^ 280 : Nat) : Int) : Int) = (746795467565727353471475289393315357866300948231431174329516617680013312945213051868201 : Int) * 3 * ((385 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G014082P02AtanDown ^ 2)) * q11EdgeS001G014082P02AtanH2)) = N3.frac (746795467565727353471475289393315357866300948231431174329516617680013312945213051868201) (((1155 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (746795467565727353471475289393315357866300948231431174329516617680013312945213051868201 : Int) * ((1155 * 2 ^ 280 : Nat) : Int) = (746795467565727353471475289393315357866300948231431174329516617680013312945213051868201 : Int) * ((1155 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G014082P02AtanDown ^ 2)) * q11EdgeS001G014082P02AtanH2)) = q11EdgeS001G014082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082P02AtanDown ^ 2) 1 4 q11EdgeS001G014082P02AtanH2 q11EdgeS001G014082P02AtanH1 q11EdgeS001G014082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_166a72ea27735aa2 : q11EdgeS001G014082P02AtanH0 = N3.frac (882254255276797160017969544217066593354494972083810161010350234376948876811421211182325360760616472752061133) (((385 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS001G014082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P02AtanH0_exact : hsum (-q11EdgeS001G014082P02AtanDown ^ 2) 0 6 = q11EdgeS001G014082P02AtanH0 := by
  have hBridge1 : q11EdgeS001G014082P02AtanDown = N3.frac (1727308761) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1727308761 : Int) * (1727308761 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2983595555827355121 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G014082P02AtanDown * q11EdgeS001G014082P02AtanDown) = N3.frac (2983595555827355121) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P02AtanDown ^ 2) = (q11EdgeS001G014082P02AtanDown * q11EdgeS001G014082P02AtanDown) := pow_two q11EdgeS001G014082P02AtanDown
  have hBridge8 : (q11EdgeS001G014082P02AtanDown ^ 2) = N3.frac (2983595555827355121) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P02AtanDown ^ 2)) = N3.frac (-2983595555827355121) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2983595555827355121) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P02AtanH0 = N3.frac (882254255276797160017969544217066593354494972083810161010350234376948876811421211182325360760616472752061133) (((385 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_166a72ea27735aa2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082P02AtanH1 = N3.frac (746795467565727353471475289393315357866300948231431174329516617680013312945213051868201) (((1155 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_e0524ac2ae705030
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2983595555827355121 : Int) * (746795467565727353471475289393315357866300948231431174329516617680013312945213051868201 : Int) * (((385 * 2 ^ 350 : Nat) : Int) : Int) = (-742711879380371952196500474236878852182548745978071628621468787016430482645439924631782186781916571469107 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1155 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082P02AtanDown ^ 2)) * q11EdgeS001G014082P02AtanH1) = N3.frac (-742711879380371952196500474236878852182548745978071628621468787016430482645439924631782186781916571469107) (((385 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 350 : Nat) : Int) + (-742711879380371952196500474236878852182548745978071628621468787016430482645439924631782186781916571469107 : Int) * 1) * (((385 * 2 ^ 350 : Nat) : Int) : Int) = (882254255276797160017969544217066593354494972083810161010350234376948876811421211182325360760616472752061133 : Int) * 1 * ((385 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G014082P02AtanDown ^ 2)) * q11EdgeS001G014082P02AtanH1)) = N3.frac (882254255276797160017969544217066593354494972083810161010350234376948876811421211182325360760616472752061133) (((385 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (882254255276797160017969544217066593354494972083810161010350234376948876811421211182325360760616472752061133 : Int) * ((385 * 2 ^ 350 : Nat) : Int) = (882254255276797160017969544217066593354494972083810161010350234376948876811421211182325360760616472752061133 : Int) * ((385 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G014082P02AtanDown ^ 2)) * q11EdgeS001G014082P02AtanH1)) = q11EdgeS001G014082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082P02AtanDown ^ 2) 0 5 q11EdgeS001G014082P02AtanH1 q11EdgeS001G014082P02AtanH0 q11EdgeS001G014082P02AtanH1_exact hBridge33
theorem q11EdgeS001G014082P02AtanP0_exact : (q11EdgeS001G014082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G014082P02AtanP0 := by
  have hBridge1 : q11EdgeS001G014082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G014082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_24bc1165c27226b8 : q11EdgeS001G014082P02AtanP1 = N3.frac (2983595555827355121) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS001G014082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P02AtanP1_exact : (q11EdgeS001G014082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G014082P02AtanP1 := by
  have hBridge1 : q11EdgeS001G014082P02AtanP1 = N3.frac (2983595555827355121) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_24bc1165c27226b8
  have hBridge2 : q11EdgeS001G014082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G014082P02AtanDown = N3.frac (1727308761) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1727308761 : Int) * (1727308761 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2983595555827355121 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G014082P02AtanDown * q11EdgeS001G014082P02AtanDown) = N3.frac (2983595555827355121) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P02AtanDown ^ 2) = (q11EdgeS001G014082P02AtanDown * q11EdgeS001G014082P02AtanDown) := pow_two q11EdgeS001G014082P02AtanDown
  have hBridge10 : (q11EdgeS001G014082P02AtanDown ^ 2) = N3.frac (2983595555827355121) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2983595555827355121 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2983595555827355121 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P02AtanP0 * (q11EdgeS001G014082P02AtanDown ^ 2)) = N3.frac (2983595555827355121) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2983595555827355121 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (2983595555827355121 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082P02AtanP0 * (q11EdgeS001G014082P02AtanDown ^ 2)) = q11EdgeS001G014082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P02AtanDown ^ 2) 0 q11EdgeS001G014082P02AtanP0 q11EdgeS001G014082P02AtanP1 q11EdgeS001G014082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_421a747ee11dc916 : q11EdgeS001G014082P02AtanP2 = N3.frac (8901842440752744148528690806244924641) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS001G014082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P02AtanP2_exact : (q11EdgeS001G014082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G014082P02AtanP2 := by
  have hBridge1 : q11EdgeS001G014082P02AtanP2 = N3.frac (8901842440752744148528690806244924641) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_421a747ee11dc916
  have hBridge2 : q11EdgeS001G014082P02AtanP1 = N3.frac (2983595555827355121) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_24bc1165c27226b8
  have hBridge3 : q11EdgeS001G014082P02AtanDown = N3.frac (1727308761) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1727308761 : Int) * (1727308761 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2983595555827355121 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G014082P02AtanDown * q11EdgeS001G014082P02AtanDown) = N3.frac (2983595555827355121) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P02AtanDown ^ 2) = (q11EdgeS001G014082P02AtanDown * q11EdgeS001G014082P02AtanDown) := pow_two q11EdgeS001G014082P02AtanDown
  have hBridge10 : (q11EdgeS001G014082P02AtanDown ^ 2) = N3.frac (2983595555827355121) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2983595555827355121 : Int) * (2983595555827355121 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (8901842440752744148528690806244924641 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P02AtanP1 * (q11EdgeS001G014082P02AtanDown ^ 2)) = N3.frac (8901842440752744148528690806244924641) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8901842440752744148528690806244924641 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (8901842440752744148528690806244924641 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082P02AtanP1 * (q11EdgeS001G014082P02AtanDown ^ 2)) = q11EdgeS001G014082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P02AtanDown ^ 2) 1 q11EdgeS001G014082P02AtanP1 q11EdgeS001G014082P02AtanP2 q11EdgeS001G014082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d1b5f9a5294c6724 : q11EdgeS001G014082P02AtanP3 = N3.frac (26559497544905223225294383645569720354169927936990436561) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS001G014082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P02AtanP3_exact : (q11EdgeS001G014082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G014082P02AtanP3 := by
  have hBridge1 : q11EdgeS001G014082P02AtanP3 = N3.frac (26559497544905223225294383645569720354169927936990436561) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_d1b5f9a5294c6724
  have hBridge2 : q11EdgeS001G014082P02AtanP2 = N3.frac (8901842440752744148528690806244924641) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_421a747ee11dc916
  have hBridge3 : q11EdgeS001G014082P02AtanDown = N3.frac (1727308761) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1727308761 : Int) * (1727308761 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2983595555827355121 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G014082P02AtanDown * q11EdgeS001G014082P02AtanDown) = N3.frac (2983595555827355121) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P02AtanDown ^ 2) = (q11EdgeS001G014082P02AtanDown * q11EdgeS001G014082P02AtanDown) := pow_two q11EdgeS001G014082P02AtanDown
  have hBridge10 : (q11EdgeS001G014082P02AtanDown ^ 2) = N3.frac (2983595555827355121) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8901842440752744148528690806244924641 : Int) * (2983595555827355121 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (26559497544905223225294383645569720354169927936990436561 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P02AtanP2 * (q11EdgeS001G014082P02AtanDown ^ 2)) = N3.frac (26559497544905223225294383645569720354169927936990436561) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26559497544905223225294383645569720354169927936990436561 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (26559497544905223225294383645569720354169927936990436561 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082P02AtanP2 * (q11EdgeS001G014082P02AtanDown ^ 2)) = q11EdgeS001G014082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P02AtanDown ^ 2) 2 q11EdgeS001G014082P02AtanP2 q11EdgeS001G014082P02AtanP3 q11EdgeS001G014082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_09fb1a2d62fc618f : q11EdgeS001G014082P02AtanP4 = N3.frac (79242798839986773216235350506481958132995179805035410183779089371768978881) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS001G014082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P02AtanP4_exact : (q11EdgeS001G014082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G014082P02AtanP4 := by
  have hBridge1 : q11EdgeS001G014082P02AtanP4 = N3.frac (79242798839986773216235350506481958132995179805035410183779089371768978881) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_09fb1a2d62fc618f
  have hBridge2 : q11EdgeS001G014082P02AtanP3 = N3.frac (26559497544905223225294383645569720354169927936990436561) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_d1b5f9a5294c6724
  have hBridge3 : q11EdgeS001G014082P02AtanDown = N3.frac (1727308761) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1727308761 : Int) * (1727308761 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2983595555827355121 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G014082P02AtanDown * q11EdgeS001G014082P02AtanDown) = N3.frac (2983595555827355121) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P02AtanDown ^ 2) = (q11EdgeS001G014082P02AtanDown * q11EdgeS001G014082P02AtanDown) := pow_two q11EdgeS001G014082P02AtanDown
  have hBridge10 : (q11EdgeS001G014082P02AtanDown ^ 2) = N3.frac (2983595555827355121) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26559497544905223225294383645569720354169927936990436561 : Int) * (2983595555827355121 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (79242798839986773216235350506481958132995179805035410183779089371768978881 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P02AtanP3 * (q11EdgeS001G014082P02AtanDown ^ 2)) = N3.frac (79242798839986773216235350506481958132995179805035410183779089371768978881) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (79242798839986773216235350506481958132995179805035410183779089371768978881 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (79242798839986773216235350506481958132995179805035410183779089371768978881 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082P02AtanP3 * (q11EdgeS001G014082P02AtanDown ^ 2)) = q11EdgeS001G014082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P02AtanDown ^ 2) 3 q11EdgeS001G014082P02AtanP3 q11EdgeS001G014082P02AtanP4 q11EdgeS001G014082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_81b333579f332231 : q11EdgeS001G014082P02AtanP5 = N3.frac (236428462450305628249388761997724526556068309058170577521936852353442848600690211461136199601) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS001G014082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P02AtanP5_exact : (q11EdgeS001G014082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G014082P02AtanP5 := by
  have hBridge1 : q11EdgeS001G014082P02AtanP5 = N3.frac (236428462450305628249388761997724526556068309058170577521936852353442848600690211461136199601) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_81b333579f332231
  have hBridge2 : q11EdgeS001G014082P02AtanP4 = N3.frac (79242798839986773216235350506481958132995179805035410183779089371768978881) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_09fb1a2d62fc618f
  have hBridge3 : q11EdgeS001G014082P02AtanDown = N3.frac (1727308761) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1727308761 : Int) * (1727308761 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2983595555827355121 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G014082P02AtanDown * q11EdgeS001G014082P02AtanDown) = N3.frac (2983595555827355121) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P02AtanDown ^ 2) = (q11EdgeS001G014082P02AtanDown * q11EdgeS001G014082P02AtanDown) := pow_two q11EdgeS001G014082P02AtanDown
  have hBridge10 : (q11EdgeS001G014082P02AtanDown ^ 2) = N3.frac (2983595555827355121) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (79242798839986773216235350506481958132995179805035410183779089371768978881 : Int) * (2983595555827355121 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (236428462450305628249388761997724526556068309058170577521936852353442848600690211461136199601 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P02AtanP4 * (q11EdgeS001G014082P02AtanDown ^ 2)) = N3.frac (236428462450305628249388761997724526556068309058170577521936852353442848600690211461136199601) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (236428462450305628249388761997724526556068309058170577521936852353442848600690211461136199601 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (236428462450305628249388761997724526556068309058170577521936852353442848600690211461136199601 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082P02AtanP4 * (q11EdgeS001G014082P02AtanDown ^ 2)) = q11EdgeS001G014082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P02AtanDown ^ 2) 4 q11EdgeS001G014082P02AtanP4 q11EdgeS001G014082P02AtanP5 q11EdgeS001G014082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_57cd5d8ac791507c : q11EdgeS001G014082P02AtanP6 = N3.frac (705406909837826579994775311310617874905832442575787580651321821876725316664799127618064750966080300773365506721) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS001G014082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P02AtanP6_exact : (q11EdgeS001G014082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G014082P02AtanP6 := by
  have hBridge1 : q11EdgeS001G014082P02AtanP6 = N3.frac (705406909837826579994775311310617874905832442575787580651321821876725316664799127618064750966080300773365506721) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_57cd5d8ac791507c
  have hBridge2 : q11EdgeS001G014082P02AtanP5 = N3.frac (236428462450305628249388761997724526556068309058170577521936852353442848600690211461136199601) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_81b333579f332231
  have hBridge3 : q11EdgeS001G014082P02AtanDown = N3.frac (1727308761) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1727308761 : Int) * (1727308761 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2983595555827355121 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G014082P02AtanDown * q11EdgeS001G014082P02AtanDown) = N3.frac (2983595555827355121) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P02AtanDown ^ 2) = (q11EdgeS001G014082P02AtanDown * q11EdgeS001G014082P02AtanDown) := pow_two q11EdgeS001G014082P02AtanDown
  have hBridge10 : (q11EdgeS001G014082P02AtanDown ^ 2) = N3.frac (2983595555827355121) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (236428462450305628249388761997724526556068309058170577521936852353442848600690211461136199601 : Int) * (2983595555827355121 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (705406909837826579994775311310617874905832442575787580651321821876725316664799127618064750966080300773365506721 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P02AtanP5 * (q11EdgeS001G014082P02AtanDown ^ 2)) = N3.frac (705406909837826579994775311310617874905832442575787580651321821876725316664799127618064750966080300773365506721) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (705406909837826579994775311310617874905832442575787580651321821876725316664799127618064750966080300773365506721 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (705406909837826579994775311310617874905832442575787580651321821876725316664799127618064750966080300773365506721 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082P02AtanP5 * (q11EdgeS001G014082P02AtanDown ^ 2)) = q11EdgeS001G014082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P02AtanDown ^ 2) 5 q11EdgeS001G014082P02AtanP5 q11EdgeS001G014082P02AtanP6 q11EdgeS001G014082P02AtanP5_exact hBridge19
def q11EdgeS001G014082P02AtanSeries : QI := ⟨((23388737856794470621738155709833123493687031975191850688853011912959673519895275961499132320014533578870621707958573442843764276288730180871 : Rat) / (5005 * 2 ^ 455)), ((23388737857217970455794702855533182950830048093213658553942998638856407715297018539371570949121244543323756688968496640534447955631284409081 : Rat) / (5005 * 2 ^ 455))⟩
def q11EdgeS001G014082P02AtanShifted : QI := ⟨((23388737856794470621738155709833123493687031975191850688853011912959673519895275961499132320014533578870621707958573442843764276288730180871 : Rat) / (5005 * 2 ^ 455)), ((23388737857217970455794702855533182950830048093213658553942998638856407715297018539371570949121244543323756688968496640534447955631284409081 : Rat) / (5005 * 2 ^ 455))⟩
def q11EdgeS001G014082P02AtanPositive : QI := ⟨((13504790173244880802396116972429692792975833254604144448218449805226472202456954034131161146033990674452583295902066181144725741732701178036728516612698539 : Rat) / (95462799072265625 * 2 ^ 455)), ((13504790173252958420735364808492386340204658063477295540548077237714920372281466744395135572242325543693374428917818032243643096098083297203421212915813973 : Rat) / (95462799072265625 * 2 ^ 455))⟩
def q11EdgeS001G014082P02AtanValue : QI := ⟨((835940719067 : Rat) / 549755813888), ((208985179767 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_582e0cddeff2e747 : q11EdgeS001G014082P02AtanSeries.lo = N3.frac (23388737856794470621738155709833123493687031975191850688853011912959673519895275961499132320014533578870621707958573442843764276288730180871) (((5005 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G014082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_993bbdbbb0648c41 : q11EdgeS001G014082P02AtanSeries.hi = N3.frac (23388737857217970455794702855533182950830048093213658553942998638856407715297018539371570949121244543323756688968496640534447955631284409081) (((5005 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G014082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P02AtanSeries_exact : atser q11EdgeS001G014082P02AtanRatio = q11EdgeS001G014082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G014082P02AtanRatio q11EdgeS001G014082P02AtanDown q11EdgeS001G014082P02AtanUp q11EdgeS001G014082P02AtanH0 q11EdgeS001G014082P02AtanP6 q11EdgeS001G014082P02AtanSeries
    q11EdgeS001G014082P02AtanDown_exact q11EdgeS001G014082P02AtanUp_exact q11EdgeS001G014082P02AtanH0_exact q11EdgeS001G014082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P02AtanDown = N3.frac (1727308761) (34359738368) := rfl
  have hBridge5 : q11EdgeS001G014082P02AtanUp = N3.frac (55273880353) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G014082P02AtanH0 = N3.frac (882254255276797160017969544217066593354494972083810161010350234376948876811421211182325360760616472752061133) (((385 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_166a72ea27735aa2
  have hBridge7 : q11EdgeS001G014082P02AtanP6 = N3.frac (705406909837826579994775311310617874905832442575787580651321821876725316664799127618064750966080300773365506721) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_57cd5d8ac791507c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt10 : (0 : Int) * 34359738368 ≤ (1727308761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1727308761 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G014082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (1727308761 : Int) * (882254255276797160017969544217066593354494972083810161010350234376948876811421211182325360760616472752061133 : Int) * (((385 * 2 ^ 385 : Nat) : Int) : Int) = (1523925504569142214518957711157316012421643544010815717373998571517707171365477602936461763994298457145552975838486213 : Int) * 34359738368 * ((385 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G014082P02AtanDown * q11EdgeS001G014082P02AtanH0) = N3.frac (1523925504569142214518957711157316012421643544010815717373998571517707171365477602936461763994298457145552975838486213) (((385 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1727308761 : Int) * (705406909837826579994775311310617874905832442575787580651321821876725316664799127618064750966080300773365506721 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (1218455535432814940823642729453332647648046428059187294534022269158149101465606833439840306208993717355349315214387682681 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G014082P02AtanDown * q11EdgeS001G014082P02AtanP6) = N3.frac (1218455535432814940823642729453332647648046428059187294534022269158149101465606833439840306208993717355349315214387682681) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1218455535432814940823642729453332647648046428059187294534022269158149101465606833439840306208993717355349315214387682681 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (1218455535432814940823642729453332647648046428059187294534022269158149101465606833439840306208993717355349315214387682681 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G014082P02AtanDown * q11EdgeS001G014082P02AtanP6) / (13 : Rat)) = N3.frac (1218455535432814940823642729453332647648046428059187294534022269158149101465606833439840306208993717355349315214387682681) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((1523925504569142214518957711157316012421643544010815717373998571517707171365477602936461763994298457145552975838486213 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (1218455535432814940823642729453332647648046428059187294534022269158149101465606833439840306208993717355349315214387682681 : Int) * ((385 * 2 ^ 385 : Nat) : Int)) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (23388737856794470621738155709833123493687031975191850688853011912959673519895275961499132320014533578870621707958573442843764276288730180871 : Int) * ((385 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G014082P02AtanDown * q11EdgeS001G014082P02AtanH0) - ((q11EdgeS001G014082P02AtanDown * q11EdgeS001G014082P02AtanP6) / (13 : Rat))) = N3.frac (23388737856794470621738155709833123493687031975191850688853011912959673519895275961499132320014533578870621707958573442843764276288730180871) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((1523925504569142214518957711157316012421643544010815717373998571517707171365477602936461763994298457145552975838486213 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (1218455535432814940823642729453332647648046428059187294534022269158149101465606833439840306208993717355349315214387682681 : Int) * ((385 * 2 ^ 385 : Nat) : Int)) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (23388737856794471559948917993100627927891933654257989377848761518533890311092423213273940448531795327547657488883735806462736991367245845241 : Int) * ((385 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G014082P02AtanDown * q11EdgeS001G014082P02AtanH0) + ((q11EdgeS001G014082P02AtanDown * q11EdgeS001G014082P02AtanP6) / (13 : Rat))) = N3.frac (23388737856794471559948917993100627927891933654257989377848761518533890311092423213273940448531795327547657488883735806462736991367245845241) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((55273880353 : Int) * 34359738368 - (1727308761 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge43 : (q11EdgeS001G014082P02AtanUp - q11EdgeS001G014082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((23388737856794471559948917993100627927891933654257989377848761518533890311092423213273940448531795327547657488883735806462736991367245845241 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 455 : Nat) : Int)) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (23388737857217970455794702855533182950830048093213658553942998638856407715297018539371570949121244543323756688968496640534447955631284409081 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G014082P02AtanDown * q11EdgeS001G014082P02AtanH0) + ((q11EdgeS001G014082P02AtanDown * q11EdgeS001G014082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G014082P02AtanUp - q11EdgeS001G014082P02AtanDown)) = N3.frac (23388737857217970455794702855533182950830048093213658553942998638856407715297018539371570949121244543323756688968496640534447955631284409081) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G014082P02AtanSeries.lo = N3.frac (23388737856794470621738155709833123493687031975191850688853011912959673519895275961499132320014533578870621707958573442843764276288730180871) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_582e0cddeff2e747
  have hBridge52 : q11EdgeS001G014082P02AtanSeries.hi = N3.frac (23388737857217970455794702855533182950830048093213658553942998638856407715297018539371570949121244543323756688968496640534447955631284409081) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_993bbdbbb0648c41
  have hInt53 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (23388737856794470621738155709833123493687031975191850688853011912959673519895275961499132320014533578870621707958573442843764276288730180871 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) = (23388737856794470621738155709833123493687031975191850688853011912959673519895275961499132320014533578870621707958573442843764276288730180871 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G014082P02AtanDown * q11EdgeS001G014082P02AtanH0) - ((q11EdgeS001G014082P02AtanDown * q11EdgeS001G014082P02AtanP6) / (13 : Rat))) = q11EdgeS001G014082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (23388737857217970455794702855533182950830048093213658553942998638856407715297018539371570949121244543323756688968496640534447955631284409081 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) = (23388737857217970455794702855533182950830048093213658553942998638856407715297018539371570949121244543323756688968496640534447955631284409081 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G014082P02AtanDown * q11EdgeS001G014082P02AtanH0) + ((q11EdgeS001G014082P02AtanDown * q11EdgeS001G014082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G014082P02AtanUp - q11EdgeS001G014082P02AtanDown)) = q11EdgeS001G014082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_122e63f8d103829d : q11EdgeS001G014082P02AtanShifted.lo = N3.frac (23388737856794470621738155709833123493687031975191850688853011912959673519895275961499132320014533578870621707958573442843764276288730180871) (((5005 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G014082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c1e9d560200b6df3 : q11EdgeS001G014082P02AtanShifted.hi = N3.frac (23388737857217970455794702855533182950830048093213658553942998638856407715297018539371570949121244543323756688968496640534447955631284409081) (((5005 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G014082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P02AtanShifted_exact : atanS q11EdgeS001G014082P02AtanReduced = q11EdgeS001G014082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G014082P02AtanReduced q11EdgeS001G014082P02AtanRatio q11EdgeS001G014082P02AtanIndex q11EdgeS001G014082P02AtanSeries q11EdgeS001G014082P02AtanShifted
    q11EdgeS001G014082P02AtanIndex_exact q11EdgeS001G014082P02AtanRatio_exact q11EdgeS001G014082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P02AtanSeries.lo = N3.frac (23388737856794470621738155709833123493687031975191850688853011912959673519895275961499132320014533578870621707958573442843764276288730180871) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_582e0cddeff2e747
  have hBridge5 : q11EdgeS001G014082P02AtanSeries.hi = N3.frac (23388737857217970455794702855533182950830048093213658553942998638856407715297018539371570949121244543323756688968496640534447955631284409081) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_993bbdbbb0648c41
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) + (23388737856794470621738155709833123493687031975191850688853011912959673519895275961499132320014533578870621707958573442843764276288730180871 : Int) * 1) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (23388737856794470621738155709833123493687031975191850688853011912959673519895275961499132320014533578870621707958573442843764276288730180871 : Int) * 1 * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G014082P02AtanSeries.lo) = N3.frac (23388737856794470621738155709833123493687031975191850688853011912959673519895275961499132320014533578870621707958573442843764276288730180871) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) + (23388737857217970455794702855533182950830048093213658553942998638856407715297018539371570949121244543323756688968496640534447955631284409081 : Int) * 1) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (23388737857217970455794702855533182950830048093213658553942998638856407715297018539371570949121244543323756688968496640534447955631284409081 : Int) * 1 * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G014082P02AtanSeries.hi) = N3.frac (23388737857217970455794702855533182950830048093213658553942998638856407715297018539371570949121244543323756688968496640534447955631284409081) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G014082P02AtanShifted.lo = N3.frac (23388737856794470621738155709833123493687031975191850688853011912959673519895275961499132320014533578870621707958573442843764276288730180871) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_122e63f8d103829d
  have hBridge17 : q11EdgeS001G014082P02AtanShifted.hi = N3.frac (23388737857217970455794702855533182950830048093213658553942998638856407715297018539371570949121244543323756688968496640534447955631284409081) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_c1e9d560200b6df3
  have hInt18 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (23388737856794470621738155709833123493687031975191850688853011912959673519895275961499132320014533578870621707958573442843764276288730180871 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) = (23388737856794470621738155709833123493687031975191850688853011912959673519895275961499132320014533578870621707958573442843764276288730180871 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G014082P02AtanSeries.lo) = q11EdgeS001G014082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (23388737857217970455794702855533182950830048093213658553942998638856407715297018539371570949121244543323756688968496640534447955631284409081 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) = (23388737857217970455794702855533182950830048093213658553942998638856407715297018539371570949121244543323756688968496640534447955631284409081 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G014082P02AtanSeries.hi) = q11EdgeS001G014082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G014082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e39e5f292e9ae4da : q11EdgeS001G014082P02AtanPositive.lo = N3.frac (13504790173244880802396116972429692792975833254604144448218449805226472202456954034131161146033990674452583295902066181144725741732701178036728516612698539) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G014082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ec8f233f376ea827 : q11EdgeS001G014082P02AtanPositive.hi = N3.frac (13504790173252958420735364808492386340204658063477295540548077237714920372281466744395135572242325543693374428917818032243643096098083297203421212915813973) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G014082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P02AtanPositive_exact : atanP q11EdgeS001G014082P02AtanMagnitude = q11EdgeS001G014082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G014082P02AtanMagnitude q11EdgeS001G014082P02AtanReduced q11EdgeS001G014082P02AtanShifted q11EdgeS001G014082P02AtanPositive
    q11EdgeS001G014082P02AtanReduced_exact q11EdgeS001G014082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P02AtanMagnitude = N3.frac (23815782084190145461) (1197250357500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1197250357500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197250357499999999 rfl
  have hInt7 : (1 : Int) * 1197250357500000000 < (23815782084190145461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22618531726690145460 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G014082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G014082P02AtanShifted.lo = N3.frac (23388737856794470621738155709833123493687031975191850688853011912959673519895275961499132320014533578870621707958573442843764276288730180871) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_122e63f8d103829d
  have hBridge24 : q11EdgeS001G014082P02AtanShifted.hi = N3.frac (23388737857217970455794702855533182950830048093213658553942998638856407715297018539371570949121244543323756688968496640534447955631284409081) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_c1e9d560200b6df3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) - (23388737857217970455794702855533182950830048093213658553942998638856407715297018539371570949121244543323756688968496640534447955631284409081 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) = (13504790173244880802396116972429692792975833254604144448218449805226472202456954034131161146033990674452583295902066181144725741732701178036728516612698539 : Int) * 100000000000000000000 * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G014082P02AtanShifted.hi) = N3.frac (13504790173244880802396116972429692792975833254604144448218449805226472202456954034131161146033990674452583295902066181144725741732701178036728516612698539) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) - (23388737856794470621738155709833123493687031975191850688853011912959673519895275961499132320014533578870621707958573442843764276288730180871 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) = (13504790173252958420735364808492386340204658063477295540548077237714920372281466744395135572242325543693374428917818032243643096098083297203421212915813973 : Int) * 200000000000000000000 * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G014082P02AtanShifted.lo) = N3.frac (13504790173252958420735364808492386340204658063477295540548077237714920372281466744395135572242325543693374428917818032243643096098083297203421212915813973) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G014082P02AtanPositive.lo = N3.frac (13504790173244880802396116972429692792975833254604144448218449805226472202456954034131161146033990674452583295902066181144725741732701178036728516612698539) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_e39e5f292e9ae4da
  have hBridge46 : q11EdgeS001G014082P02AtanPositive.hi = N3.frac (13504790173252958420735364808492386340204658063477295540548077237714920372281466744395135572242325543693374428917818032243643096098083297203421212915813973) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_ec8f233f376ea827
  have hInt47 : (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (13504790173244880802396116972429692792975833254604144448218449805226472202456954034131161146033990674452583295902066181144725741732701178036728516612698539 : Int) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) = (13504790173244880802396116972429692792975833254604144448218449805226472202456954034131161146033990674452583295902066181144725741732701178036728516612698539 : Int) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G014082P02AtanShifted.hi) = q11EdgeS001G014082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (13504790173252958420735364808492386340204658063477295540548077237714920372281466744395135572242325543693374428917818032243643096098083297203421212915813973 : Int) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) = (13504790173252958420735364808492386340204658063477295540548077237714920372281466744395135572242325543693374428917818032243643096098083297203421212915813973 : Int) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G014082P02AtanShifted.lo) = q11EdgeS001G014082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G014082P02AtanValue_exact : atanI q11EdgeS001G014082P02AtanArgument = q11EdgeS001G014082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G014082P02AtanArgument q11EdgeS001G014082P02AtanMagnitude q11EdgeS001G014082P02AtanPositive q11EdgeS001G014082P02AtanValue
    q11EdgeS001G014082P02AtanMagnitude_exact q11EdgeS001G014082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P02AtanArgument = N3.frac (23815782084190145461) (1197250357500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1197250357500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197250357499999999 rfl
  have hInt7 : (0 : Int) * 1197250357500000000 ≤ (23815782084190145461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23815782084190145461 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G014082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G014082P02AtanPositive.lo = N3.frac (13504790173244880802396116972429692792975833254604144448218449805226472202456954034131161146033990674452583295902066181144725741732701178036728516612698539) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_e39e5f292e9ae4da
  have hBridge10 : q11EdgeS001G014082P02AtanPositive.hi = N3.frac (13504790173252958420735364808492386340204658063477295540548077237714920372281466744395135572242325543693374428917818032243643096098083297203421212915813973) (((95462799072265625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_ec8f233f376ea827
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1671881438134 : Int) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) ≤ (13504790173244880802396116972429692792975833254604144448218449805226472202456954034131161146033990674452583295902066181144725741732701178036728516612698539 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4390021275752253499884200964058122042143536313024181770581518908369786622184142447232757328933366298119211912033404589184627213431620014626028367867019264 rfl
  have hInt13 : (13504790173244880802396116972429692792975833254604144448218449805226472202456954034131161146033990674452583295902066181144725741732701178036728516612698539 : Int) * 1099511627776 < ((1671881438134 : Int)+1) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4491394288455540658317375350589003676704058926819633883004561284254968350978837548488888688699413598442351614918163332097942808910216785373971632132980735 rfl
  have hBridge14 : (rdn q11EdgeS001G014082P02AtanPositive.lo) = N3.frac (1671881438134) 1099511627776 := root129_rdn_cert (1671881438134 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1671881438136 : Int)-1) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) < (13504790173252958420735364808492386340204658063477295540548077237714920372281466744395135572242325543693374428917818032243643096098083297203421212915813973 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4390041000284117358460401550027695874946386902921492363992632235703085977365146463072979088742958361734302035337631357478770500304478409234896705235714047 rfl
  have hInt17 : (13504790173252958420735364808492386340204658063477295540548077237714920372281466744395135572242325543693374428917818032243643096098083297203421212915813973 : Int) * 1099511627776 ≤ (1671881438136 : Int) * ((95462799072265625 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4491374563923676799741174764619429843901208336922323289593447956921668995797833532648666928889821534827261491613936563803799522037358390765103294764285952 rfl
  have hBridge18 : (rup q11EdgeS001G014082P02AtanPositive.hi) = N3.frac (1671881438136) 1099511627776 := root129_rup_cert (1671881438136 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G014082P02AtanValue.lo = N3.frac (835940719067) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G014082P02AtanValue.hi = N3.frac (208985179767) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1671881438134 : Int) * 549755813888 = (835940719067 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G014082P02AtanPositive.lo) = q11EdgeS001G014082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1671881438136 : Int) * 137438953472 = (208985179767 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G014082P02AtanPositive.hi) = q11EdgeS001G014082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G014082P02 : EV := ⟨⟨((-292166892471 : Rat) / 549755813888), ((-584333784939 : Rat) / 1099511627776)⟩, ⟨((177058207507 : Rat) / 274877906944), ((708232830029 : Rat) / 1099511627776)⟩, ⟨((835940719067 : Rat) / 549755813888), ((208985179767 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS001G014082P02AtU_exact : edge q11EdgeS001G014082P02U q11EdgeS001G014082Y = q11EdgeS001G014082P02 := by
  refine q11Edge082_exact q11EdgeS001G014082P02U q11EdgeS001G014082Y q11EdgeS001G014082P02LogArgument q11EdgeS001G014082P02AtanArgument q11EdgeS001G014082P02LogValue q11EdgeS001G014082P02AtanValue q11EdgeS001G014082P02
    q11EdgeS001G014082P02LogArgument_exact q11EdgeS001G014082P02AtanArgument_exact q11EdgeS001G014082P02LogValue_exact q11EdgeS001G014082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P02U = N3.frac (23815782084190145461) (12521866988326445000) := rfl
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
  have hInt18 : (0 : Int) * 12521866988326445000 ≤ (23815782084190145461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23815782084190145461 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G014082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (2504373397665289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2504373397665288 rfl
  have hInt22 : (0 : Int) * 2504373397665289 ≤ (239450071500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 239450071500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G014082P02LogValue.lo = N3.frac (177058207507) (137438953472) := rfl
  have hBridge25 : q11EdgeS001G014082P02LogValue.hi = N3.frac (708232830029) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (177058207507 : Int) * (274877906944 : Int) = (177058207507 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P02LogValue.lo) = N3.frac (177058207507) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (708232830029 : Int) * (1099511627776 : Int) = (708232830029 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P02LogValue.hi) = N3.frac (708232830029) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G014082P02AtanValue.lo = N3.frac (835940719067) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G014082P02AtanValue.hi = N3.frac (208985179767) (137438953472) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((177058207507 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-97819699437 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P02LogValue.lo) - (1 : Rat)) = N3.frac (-97819699437) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3441984588782342083004334080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (23815782084190145461 : Int) * (-97819699437 : Int) * (3441984588782342083004334080000 : Int) = (-2329652645332569458552329805457 : Int) * 12521866988326445000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS001G014082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P02LogValue.lo) - (1 : Rat))) = N3.frac (-2329652645332569458552329805457) (3441984588782342083004334080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (43024807359779276037554176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (239450071500000 : Int) * (835940719067 : Int) * (43024807359779276037554176 : Int) = (6255189529698580102828125 : Int) * 2504373397665289 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G014082Y * q11EdgeS001G014082P02AtanValue.lo) = N3.frac (6255189529698580102828125) (43024807359779276037554176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3441984588782342083004334080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (43024807359779276037554176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3441984588782342083004334080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2329652645332569458552329805457 : Int) * 43024807359779276037554176 + (6255189529698580102828125 : Int) * 3441984588782342083004334080000) * (3441984588782342083004334080000 : Int) = (-1829237482956683050326079805457 : Int) * 3441984588782342083004334080000 * 43024807359779276037554176 := rfl
  have hBridge57 : ((q11EdgeS001G014082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082P02AtanValue.lo)) = N3.frac (-1829237482956683050326079805457) (3441984588782342083004334080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((708232830029 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-391278797747 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P02LogValue.hi) - (1 : Rat)) = N3.frac (-391278797747) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (13767938355129368332017336320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (23815782084190145461 : Int) * (-391278797747 : Int) * (13767938355129368332017336320000 : Int) = (-9318610581306462052125129076367 : Int) * 12521866988326445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G014082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P02LogValue.hi) - (1 : Rat))) = N3.frac (-9318610581306462052125129076367) (13767938355129368332017336320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10756201839944819009388544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (239450071500000 : Int) * (208985179767 : Int) * (10756201839944819009388544 : Int) = (1563797382426515729390625 : Int) * 2504373397665289 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS001G014082Y * q11EdgeS001G014082P02AtanValue.hi) = N3.frac (1563797382426515729390625) (10756201839944819009388544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (13767938355129368332017336320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10756201839944819009388544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (13767938355129368332017336320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-9318610581306462052125129076367 : Int) * 10756201839944819009388544 + (1563797382426515729390625 : Int) * 13767938355129368332017336320000) * (13767938355129368332017336320000 : Int) = (-7316949931800521918505129076367 : Int) * 13767938355129368332017336320000 * 10756201839944819009388544 := rfl
  have hBridge77 : ((q11EdgeS001G014082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082P02AtanValue.hi)) = N3.frac (-7316949931800521918505129076367) (13767938355129368332017336320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3441984588782342083004334080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-584333784942 : Int) * 3441984588782342083004334080000 ≤ (-1829237482956683050326079805457 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 643746415593929073733945786368 rfl
  have hInt80 : (-1829237482956683050326079805457 : Int) * 1099511627776 < ((-584333784942 : Int)+1) * 3441984588782342083004334080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2798238173188413009270388293631 rfl
  have hBridge81 : (rdn ((q11EdgeS001G014082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082P02AtanValue.lo))) = N3.frac (-584333784942) 1099511627776 := root129_rdn_cert (-584333784942 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (13767938355129368332017336320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-584333784939 : Int)-1) * 13767938355129368332017336320000 < (-7316949931800521918505129076367 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3857619657123830201263438430207 rfl
  have hInt84 : (-7316949931800521918505129076367 : Int) * 1099511627776 ≤ (-584333784939 : Int) * 13767938355129368332017336320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9910318698005538130753897889792 rfl
  have hBridge85 : (rup ((q11EdgeS001G014082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082P02AtanValue.hi))) = N3.frac (-584333784939) 1099511627776 := root129_rup_cert (-584333784939 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G014082P02.g.lo = N3.frac (-292166892471) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-584333784942 : Int) * 549755813888 = (-292166892471 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G014082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082P02AtanValue.lo))) = q11EdgeS001G014082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G014082P02.g.hi = N3.frac (-584333784939) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-584333784939 : Int) * 1099511627776 = (-584333784939 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G014082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082P02AtanValue.hi))) = q11EdgeS001G014082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G014082P02.l.lo = N3.frac (177058207507) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (177058207507 : Int) * 274877906944 = (177058207507 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P02LogValue.lo) = q11EdgeS001G014082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G014082P02.l.hi = N3.frac (708232830029) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (708232830029 : Int) * 1099511627776 = (708232830029 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P02LogValue.hi) = q11EdgeS001G014082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G014082P02.a.lo = N3.frac (835940719067) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (835940719067 : Int) * 549755813888 = (835940719067 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G014082P02AtanValue.lo = q11EdgeS001G014082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G014082P02.a.hi = N3.frac (208985179767) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (208985179767 : Int) * 137438953472 = (208985179767 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS001G014082P02AtanValue.hi = q11EdgeS001G014082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G014082P02_exact : edge (q11EdgeS001G014082X - pinnedEdge 2) q11EdgeS001G014082Y = q11EdgeS001G014082P02 := by
  rw [q11EdgeS001G014082P02U_exact]
  exact q11EdgeS001G014082P02AtU_exact

end Li2Lean.P0.Q11Data
end
