/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G038.Coordinates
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
def q11EdgeS002G038082P03U : Rat := ((554675274405101695671 : Rat) / 315095750251416801250)
def q11EdgeS002G038082P03LogArgument : Rat := ((311918526878079504075937024043519500140241 : Rat) / 99285331826503231168149782950782001562500)
def q11EdgeS002G038082P03AtanArgument : Rat := ((554675274405101695671 : Rat) / 65221674631250000000)
theorem q11EdgeS002G038082P03U_exact : q11EdgeS002G038082X - pinnedEdge 3 = q11EdgeS002G038082P03U := by
  have hBridge1 : q11EdgeS002G038082X = N3.frac (3006440473248948785809) (1260383001005667205000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (315095750251416801250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006440473248948785809 : Int) * 32 - (20 : Int) * 1260383001005667205000) * (315095750251416801250 : Int) = (554675274405101695671 : Int) * 1260383001005667205000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G038082X - pinnedEdge 3) = N3.frac (554675274405101695671) (315095750251416801250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G038082P03U = N3.frac (554675274405101695671) (315095750251416801250) := rfl
  have hInt9 : (315095750251416801250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (315095750251416801250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (554675274405101695671 : Int) * 315095750251416801250 = (554675274405101695671 : Int) * 315095750251416801250 := rfl
  have hBridge12 : (q11EdgeS002G038082X - pinnedEdge 3) = q11EdgeS002G038082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G038082P03LogArgument_exact : q11EdgeS002G038082P03U ^ 2 + q11EdgeS002G038082Y ^ 2 = q11EdgeS002G038082P03LogArgument := by
  have hBridge1 : q11EdgeS002G038082P03U = N3.frac (554675274405101695671) (315095750251416801250) := rfl
  have hInt2 : (315095750251416801250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (315095750251416801250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99285331826503231168149782950782001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (554675274405101695671 : Int) * (554675274405101695671 : Int) * (99285331826503231168149782950782001562500 : Int) = (307664660036374864252460461543519500140241 : Int) * 315095750251416801250 * 315095750251416801250 := rfl
  have hBridge6 : (q11EdgeS002G038082P03U * q11EdgeS002G038082P03U) = N3.frac (307664660036374864252460461543519500140241) (99285331826503231168149782950782001562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P03U ^ 2) = (q11EdgeS002G038082P03U * q11EdgeS002G038082P03U) := pow_two q11EdgeS002G038082P03U
  have hBridge8 : (q11EdgeS002G038082P03U ^ 2) = N3.frac (307664660036374864252460461543519500140241) (99285331826503231168149782950782001562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082Y = N3.frac (52177339705000000) (252076600201133441) := rfl
  have hInt10 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63542612368962067947615861088500481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52177339705000000 : Int) * (52177339705000000 : Int) * (63542612368962067947615861088500481 : Int) = (2722474778690969487025000000000000 : Int) * 252076600201133441 * 252076600201133441 := rfl
  have hBridge14 : (q11EdgeS002G038082Y * q11EdgeS002G038082Y) = N3.frac (2722474778690969487025000000000000) (63542612368962067947615861088500481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G038082Y ^ 2) = (q11EdgeS002G038082Y * q11EdgeS002G038082Y) := pow_two q11EdgeS002G038082Y
  have hBridge16 : (q11EdgeS002G038082Y ^ 2) = N3.frac (2722474778690969487025000000000000) (63542612368962067947615861088500481) := hBridge15.trans hBridge14
  have hInt17 : (99285331826503231168149782950782001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63542612368962067947615861088500481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (99285331826503231168149782950782001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((307664660036374864252460461543519500140241 : Int) * 63542612368962067947615861088500481 + (2722474778690969487025000000000000 : Int) * 99285331826503231168149782950782001562500) * (99285331826503231168149782950782001562500 : Int) = (311918526878079504075937024043519500140241 : Int) * 99285331826503231168149782950782001562500 * 63542612368962067947615861088500481 := rfl
  have hBridge21 : ((q11EdgeS002G038082P03U ^ 2) + (q11EdgeS002G038082Y ^ 2)) = N3.frac (311918526878079504075937024043519500140241) (99285331826503231168149782950782001562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G038082P03LogArgument = N3.frac (311918526878079504075937024043519500140241) (99285331826503231168149782950782001562500) := rfl
  have hInt23 : (99285331826503231168149782950782001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99285331826503231168149782950782001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (311918526878079504075937024043519500140241 : Int) * 99285331826503231168149782950782001562500 = (311918526878079504075937024043519500140241 : Int) * 99285331826503231168149782950782001562500 := rfl
  have hBridge26 : ((q11EdgeS002G038082P03U ^ 2) + (q11EdgeS002G038082Y ^ 2)) = q11EdgeS002G038082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G038082P03AtanArgument_exact : q11EdgeS002G038082P03U / q11EdgeS002G038082Y = q11EdgeS002G038082P03AtanArgument := by
  have hBridge1 : q11EdgeS002G038082P03U = N3.frac (554675274405101695671) (315095750251416801250) := rfl
  have hBridge2 : q11EdgeS002G038082Y = N3.frac (52177339705000000) (252076600201133441) := rfl
  have hInt3 : (315095750251416801250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (65221674631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52177339705000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (554675274405101695671 : Int) * 252076600201133441 * (65221674631250000000 : Int) = (554675274405101695671 : Int) * 315095750251416801250 * (52177339705000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G038082P03U / q11EdgeS002G038082Y) = N3.frac (554675274405101695671) (65221674631250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G038082P03AtanArgument = N3.frac (554675274405101695671) (65221674631250000000) := rfl
  have hInt10 : (65221674631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (65221674631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (554675274405101695671 : Int) * 65221674631250000000 = (554675274405101695671 : Int) * 65221674631250000000 := rfl
  have hBridge13 : (q11EdgeS002G038082P03U / q11EdgeS002G038082Y) = q11EdgeS002G038082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G038082P03LogK : Int := 2
def q11EdgeS002G038082P03LogDown : Rat := ((431783377403 : Rat) / 549755813888)
def q11EdgeS002G038082P03LogUp : Rat := ((863566754807 : Rat) / 1099511627776)
def q11EdgeS002G038082P03LogY : Rat := ((-117972436485 : Rat) / 981539191291)
theorem q11EdgeS002G038082P03LogK_exact : logRed q11EdgeS002G038082P03LogArgument = q11EdgeS002G038082P03LogK := by
  have hBridge1 : q11EdgeS002G038082P03LogArgument = N3.frac (311918526878079504075937024043519500140241) (99285331826503231168149782950782001562500) := rfl
  have hInt2 : (99285331826503231168149782950782001562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-18026046419797816118106659905667305784139 : Int) * 311918526878079504075937024043519500140241 + (56631304355456677555649179739957624534383 : Int) * 99285331826503231168149782950782001562500 = 1 := rfl
  have hBridge4 : q11EdgeS002G038082P03LogArgument.num = (311918526878079504075937024043519500140241 : Int) ∧ q11EdgeS002G038082P03LogArgument.den = (99285331826503231168149782950782001562500 : Nat) := N3.canonical hInt2 (-18026046419797816118106659905667305784139) (56631304355456677555649179739957624534383) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 311918526878079504075937024043519500140241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (311918526878079504075937024043519500140241 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 311918526878079504075937024043519500140241 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 99285331826503231168149782950782001562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (99285331826503231168149782950782001562500 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 99285331826503231168149782950782001562500 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (99285331826503231168149782950782001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (198570663653006462336299565901564003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (311918526878079504075937024043519500140241 : Int) * 1 * (198570663653006462336299565901564003125000 : Int) = (311918526878079504075937024043519500140241 : Int) * 99285331826503231168149782950782001562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G038082P03LogArgument / pow2z (1 : Int)) = N3.frac (311918526878079504075937024043519500140241) (198570663653006462336299565901564003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (198570663653006462336299565901564003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198570663653006462336299565901564003124999 rfl
  have hInt41 : (4 : Int) * 198570663653006462336299565901564003125000 < (311918526878079504075937024043519500140241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141472926022212662882612808524302487920722 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G038082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G038082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G038082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 311918526878079504075937024043519500140241 : Int) - (Nat.log2 99285331826503231168149782950782001562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G038082P03LogArgument (1) he hBridge42
theorem q11EdgeS002G038082P03LogDown_exact : rdn (q11EdgeS002G038082P03LogArgument / pow2z q11EdgeS002G038082P03LogK) = q11EdgeS002G038082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G038082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G038082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G038082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P03LogArgument = N3.frac (311918526878079504075937024043519500140241) (99285331826503231168149782950782001562500) := rfl
  have hInt10 : (99285331826503231168149782950782001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (397141327306012924672599131803128006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (311918526878079504075937024043519500140241 : Int) * 1 * (397141327306012924672599131803128006250000 : Int) = (311918526878079504075937024043519500140241 : Int) * 99285331826503231168149782950782001562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P03LogArgument / pow2z q11EdgeS002G038082P03LogK) = N3.frac (311918526878079504075937024043519500140241) (397141327306012924672599131803128006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (397141327306012924672599131803128006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (863566754806 : Int) * 397141327306012924672599131803128006250000 ≤ (311918526878079504075937024043519500140241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 208147169066981737995055426068856653434016 rfl
  have hInt18 : (311918526878079504075937024043519500140241 : Int) * 1099511627776 < ((863566754806 : Int)+1) * 397141327306012924672599131803128006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 188994158239031186677543705734271352815983 rfl
  have hBridge19 : (rdn (q11EdgeS002G038082P03LogArgument / pow2z q11EdgeS002G038082P03LogK)) = N3.frac (863566754806) 1099511627776 := root129_rdn_cert (863566754806 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G038082P03LogDown = N3.frac (431783377403) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (863566754806 : Int) * 549755813888 = (431783377403 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G038082P03LogArgument / pow2z q11EdgeS002G038082P03LogK)) = q11EdgeS002G038082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G038082P03LogUp_exact : rup (q11EdgeS002G038082P03LogArgument / pow2z q11EdgeS002G038082P03LogK) = q11EdgeS002G038082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G038082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G038082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G038082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P03LogArgument = N3.frac (311918526878079504075937024043519500140241) (99285331826503231168149782950782001562500) := rfl
  have hInt10 : (99285331826503231168149782950782001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (397141327306012924672599131803128006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (311918526878079504075937024043519500140241 : Int) * 1 * (397141327306012924672599131803128006250000 : Int) = (311918526878079504075937024043519500140241 : Int) * 99285331826503231168149782950782001562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P03LogArgument / pow2z q11EdgeS002G038082P03LogK) = N3.frac (311918526878079504075937024043519500140241) (397141327306012924672599131803128006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (397141327306012924672599131803128006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((863566754807 : Int)-1) * 397141327306012924672599131803128006250000 < (311918526878079504075937024043519500140241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 208147169066981737995055426068856653434015 rfl
  have hInt18 : (311918526878079504075937024043519500140241 : Int) * 1099511627776 ≤ (863566754807 : Int) * 397141327306012924672599131803128006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 188994158239031186677543705734271352815984 rfl
  have hBridge19 : (rup (q11EdgeS002G038082P03LogArgument / pow2z q11EdgeS002G038082P03LogK)) = N3.frac (863566754807) 1099511627776 := root129_rup_cert (863566754807 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G038082P03LogUp = N3.frac (863566754807) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (863566754807 : Int) * 1099511627776 = (863566754807 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G038082P03LogArgument / pow2z q11EdgeS002G038082P03LogK)) = q11EdgeS002G038082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G038082P03LogY_exact : logCoordinate q11EdgeS002G038082P03LogDown = q11EdgeS002G038082P03LogY := by
  have hBridge1 : q11EdgeS002G038082P03LogDown = N3.frac (431783377403) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((431783377403 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-117972436485 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G038082P03LogDown - (1 : Rat)) = N3.frac (-117972436485) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((431783377403 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (981539191291 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G038082P03LogDown + (1 : Rat)) = N3.frac (981539191291) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (981539191291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (981539191291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-117972436485 : Int) * 549755813888 * (981539191291 : Int) = (-117972436485 : Int) * 549755813888 * (981539191291 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G038082P03LogDown - (1 : Rat)) / (q11EdgeS002G038082P03LogDown + (1 : Rat))) = N3.frac (-117972436485) (981539191291) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G038082P03LogDown = ((q11EdgeS002G038082P03LogDown - (1 : Rat)) / (q11EdgeS002G038082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G038082P03LogDown = N3.frac (-117972436485) (981539191291) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G038082P03LogY = N3.frac (-117972436485) (981539191291) := rfl
  have hInt23 : (981539191291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (981539191291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-117972436485 : Int) * 981539191291 = (-117972436485 : Int) * 981539191291 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G038082P03LogDown = q11EdgeS002G038082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G038082P03LogH0 : Rat := ((64220199014886228542617917191943239370741716310883704153491154254582191988720354530147030105943285049615855812993198302652 : Rat) / 63909758262333954930482587955486514173121798395030604100941749430845907625765304308672022668509528549848441428602620059877)
def q11EdgeS002G038082P03LogH1 : Rat := ((66917373141974729440955434577078455072451443178482712786259550412511316502740637625806256112546637 : Rat) / 199009193467548418201551091903656357268015507177466384640348265581709648780570922224613972815506951)
def q11EdgeS002G038082P03LogH2 : Rat := ((69573737623864448707341663760153257887582597297801261089421288291279726432 : Rat) / 344275881783504270959975071985284446906088849042886308297281857009334107785)
def q11EdgeS002G038082P03LogH3 : Rat := ((10326013803457237161438224079091305819157498553671 : Rat) / 71469592361603285793788182406277475567519026713597)
def q11EdgeS002G038082P03LogH4 : Rat := ((10722868486373959425110516 : Rat) / 95378499219978838734421419)
def q11EdgeS002G038082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G038082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G038082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G038082P03LogP1 : Rat := ((13917495770207359155225 : Rat) / 963419184040190290246681)
def q11EdgeS002G038082P03LogP2 : Rat := ((193696688513739733231472419615755625644800625 : Rat) / 928176524176666049269976394886720461915831515761)
def q11EdgeS002G038082P03LogP3 : Rat := ((2695772843093145105830034862762338925579626026564603453513552015625 : Rat) / 894223069567543560935000186974764797158672335176328073499433394829439241)
def q11EdgeS002G038082P03LogP4 : Rat := ((37518407141188713905808003586580641763635487432448101592342111396143599110299096000390625 : Rat) / 861511660032677135071649748500676871290110420681672660780728422431643501214592736903090791409121)
def q11EdgeS002G038082P03LogP5 : Rat := ((522162272692411503766007567366193468354039368185430423454775142348540372478460614054563123928878426270009765625 : Rat) / 829996860549791622473799843577746937313270109026371481830412330270726073061887068943792502188435435712317421150683377401)
def q11EdgeS002G038082P03LogP6 : Rat := ((7267191221558498742518613924295978872058982924956006868664465423697554699152922466364925258916940249891447004397705579002500244140625 : Rat) / 799634898146799851023074446983076275243653546980612186279402944880189758279371824892411722000781060127547841673875555943083733186797362510656081)
theorem q11EdgeS002G038082P03LogH6_exact : hsum (q11EdgeS002G038082P03LogY ^ 2) 6 0 = q11EdgeS002G038082P03LogH6 := by
  have hBridge1 : q11EdgeS002G038082P03LogY = N3.frac (-117972436485) (981539191291) := rfl
  have hInt2 : (981539191291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (981539191291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (963419184040190290246681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-117972436485 : Int) * (-117972436485 : Int) * (963419184040190290246681 : Int) = (13917495770207359155225 : Int) * 981539191291 * 981539191291 := rfl
  have hBridge6 : (q11EdgeS002G038082P03LogY * q11EdgeS002G038082P03LogY) = N3.frac (13917495770207359155225) (963419184040190290246681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P03LogY ^ 2) = (q11EdgeS002G038082P03LogY * q11EdgeS002G038082P03LogY) := pow_two q11EdgeS002G038082P03LogY
  have hBridge8 : (q11EdgeS002G038082P03LogY ^ 2) = N3.frac (13917495770207359155225) (963419184040190290246681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G038082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G038082P03LogH5_exact : hsum (q11EdgeS002G038082P03LogY ^ 2) 5 1 = q11EdgeS002G038082P03LogH5 := by
  have hBridge1 : q11EdgeS002G038082P03LogY = N3.frac (-117972436485) (981539191291) := rfl
  have hInt2 : (981539191291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (981539191291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (963419184040190290246681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-117972436485 : Int) * (-117972436485 : Int) * (963419184040190290246681 : Int) = (13917495770207359155225 : Int) * 981539191291 * 981539191291 := rfl
  have hBridge6 : (q11EdgeS002G038082P03LogY * q11EdgeS002G038082P03LogY) = N3.frac (13917495770207359155225) (963419184040190290246681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P03LogY ^ 2) = (q11EdgeS002G038082P03LogY * q11EdgeS002G038082P03LogY) := pow_two q11EdgeS002G038082P03LogY
  have hBridge8 : (q11EdgeS002G038082P03LogY ^ 2) = N3.frac (13917495770207359155225) (963419184040190290246681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (963419184040190290246681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13917495770207359155225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 963419184040190290246681 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G038082P03LogY ^ 2) * q11EdgeS002G038082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G038082P03LogY ^ 2) * q11EdgeS002G038082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G038082P03LogY ^ 2) * q11EdgeS002G038082P03LogH6)) = q11EdgeS002G038082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082P03LogY ^ 2) 5 0 q11EdgeS002G038082P03LogH6 q11EdgeS002G038082P03LogH5 q11EdgeS002G038082P03LogH6_exact hBridge32
theorem q11EdgeS002G038082P03LogH4_exact : hsum (q11EdgeS002G038082P03LogY ^ 2) 4 2 = q11EdgeS002G038082P03LogH4 := by
  have hBridge1 : q11EdgeS002G038082P03LogY = N3.frac (-117972436485) (981539191291) := rfl
  have hInt2 : (981539191291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (981539191291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (963419184040190290246681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-117972436485 : Int) * (-117972436485 : Int) * (963419184040190290246681 : Int) = (13917495770207359155225 : Int) * 981539191291 * 981539191291 := rfl
  have hBridge6 : (q11EdgeS002G038082P03LogY * q11EdgeS002G038082P03LogY) = N3.frac (13917495770207359155225) (963419184040190290246681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P03LogY ^ 2) = (q11EdgeS002G038082P03LogY * q11EdgeS002G038082P03LogY) := pow_two q11EdgeS002G038082P03LogY
  have hBridge8 : (q11EdgeS002G038082P03LogY ^ 2) = N3.frac (13917495770207359155225) (963419184040190290246681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P03LogH4 = N3.frac (10722868486373959425110516) (95378499219978838734421419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (963419184040190290246681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10597611024442093192713491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13917495770207359155225 : Int) * (1 : Int) * (10597611024442093192713491 : Int) = (13917495770207359155225 : Int) * 963419184040190290246681 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G038082P03LogY ^ 2) * q11EdgeS002G038082P03LogH5) = N3.frac (13917495770207359155225) (10597611024442093192713491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10597611024442093192713491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (95378499219978838734421419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10597611024442093192713491 + (13917495770207359155225 : Int) * 9) * (95378499219978838734421419 : Int) = (10722868486373959425110516 : Int) * 9 * 10597611024442093192713491 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G038082P03LogY ^ 2) * q11EdgeS002G038082P03LogH5)) = N3.frac (10722868486373959425110516) (95378499219978838734421419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (95378499219978838734421419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (95378499219978838734421419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10722868486373959425110516 : Int) * 95378499219978838734421419 = (10722868486373959425110516 : Int) * 95378499219978838734421419 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G038082P03LogY ^ 2) * q11EdgeS002G038082P03LogH5)) = q11EdgeS002G038082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082P03LogY ^ 2) 4 1 q11EdgeS002G038082P03LogH5 q11EdgeS002G038082P03LogH4 q11EdgeS002G038082P03LogH5_exact hBridge32
theorem q11EdgeS002G038082P03LogH3_exact : hsum (q11EdgeS002G038082P03LogY ^ 2) 3 3 = q11EdgeS002G038082P03LogH3 := by
  have hBridge1 : q11EdgeS002G038082P03LogY = N3.frac (-117972436485) (981539191291) := rfl
  have hInt2 : (981539191291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (981539191291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (963419184040190290246681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-117972436485 : Int) * (-117972436485 : Int) * (963419184040190290246681 : Int) = (13917495770207359155225 : Int) * 981539191291 * 981539191291 := rfl
  have hBridge6 : (q11EdgeS002G038082P03LogY * q11EdgeS002G038082P03LogY) = N3.frac (13917495770207359155225) (963419184040190290246681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P03LogY ^ 2) = (q11EdgeS002G038082P03LogY * q11EdgeS002G038082P03LogY) := pow_two q11EdgeS002G038082P03LogY
  have hBridge8 : (q11EdgeS002G038082P03LogY ^ 2) = N3.frac (13917495770207359155225) (963419184040190290246681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P03LogH3 = N3.frac (10326013803457237161438224079091305819157498553671) (71469592361603285793788182406277475567519026713597) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082P03LogH4 = N3.frac (10722868486373959425110516) (95378499219978838734421419) := rfl
  have hInt19 : (963419184040190290246681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (95378499219978838734421419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10209941765943326541969740343753925081074146673371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13917495770207359155225 : Int) * (10722868486373959425110516 : Int) * (10209941765943326541969740343753925081074146673371 : Int) = (16581719644844374209783390762482962583335982900 : Int) * 963419184040190290246681 * 95378499219978838734421419 := rfl
  have hBridge23 : ((q11EdgeS002G038082P03LogY ^ 2) * q11EdgeS002G038082P03LogH4) = N3.frac (16581719644844374209783390762482962583335982900) (10209941765943326541969740343753925081074146673371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10209941765943326541969740343753925081074146673371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (71469592361603285793788182406277475567519026713597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10209941765943326541969740343753925081074146673371 + (16581719644844374209783390762482962583335982900 : Int) * 7) * (71469592361603285793788182406277475567519026713597 : Int) = (10326013803457237161438224079091305819157498553671 : Int) * 7 * 10209941765943326541969740343753925081074146673371 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G038082P03LogY ^ 2) * q11EdgeS002G038082P03LogH4)) = N3.frac (10326013803457237161438224079091305819157498553671) (71469592361603285793788182406277475567519026713597) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (71469592361603285793788182406277475567519026713597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (71469592361603285793788182406277475567519026713597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10326013803457237161438224079091305819157498553671 : Int) * 71469592361603285793788182406277475567519026713597 = (10326013803457237161438224079091305819157498553671 : Int) * 71469592361603285793788182406277475567519026713597 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G038082P03LogY ^ 2) * q11EdgeS002G038082P03LogH4)) = q11EdgeS002G038082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082P03LogY ^ 2) 3 2 q11EdgeS002G038082P03LogH4 q11EdgeS002G038082P03LogH3 q11EdgeS002G038082P03LogH4_exact hBridge32
theorem q11EdgeS002G038082P03LogH2_exact : hsum (q11EdgeS002G038082P03LogY ^ 2) 2 4 = q11EdgeS002G038082P03LogH2 := by
  have hBridge1 : q11EdgeS002G038082P03LogY = N3.frac (-117972436485) (981539191291) := rfl
  have hInt2 : (981539191291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (981539191291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (963419184040190290246681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-117972436485 : Int) * (-117972436485 : Int) * (963419184040190290246681 : Int) = (13917495770207359155225 : Int) * 981539191291 * 981539191291 := rfl
  have hBridge6 : (q11EdgeS002G038082P03LogY * q11EdgeS002G038082P03LogY) = N3.frac (13917495770207359155225) (963419184040190290246681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P03LogY ^ 2) = (q11EdgeS002G038082P03LogY * q11EdgeS002G038082P03LogY) := pow_two q11EdgeS002G038082P03LogY
  have hBridge8 : (q11EdgeS002G038082P03LogY ^ 2) = N3.frac (13917495770207359155225) (963419184040190290246681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P03LogH2 = N3.frac (69573737623864448707341663760153257887582597297801261089421288291279726432) (344275881783504270959975071985284446906088849042886308297281857009334107785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082P03LogH3 = N3.frac (10326013803457237161438224079091305819157498553671) (71469592361603285793788182406277475567519026713597) := rfl
  have hInt19 : (963419184040190290246681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (71469592361603285793788182406277475567519026713597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68855176356700854191995014397056889381217769808577261659456371401866821557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13917495770207359155225 : Int) * (10326013803457237161438224079091305819157498553671 : Int) * (68855176356700854191995014397056889381217769808577261659456371401866821557 : Int) = (143712253432718903069329872619273701272965497844799885992983377882580975 : Int) * 963419184040190290246681 * 71469592361603285793788182406277475567519026713597 := rfl
  have hBridge23 : ((q11EdgeS002G038082P03LogY ^ 2) * q11EdgeS002G038082P03LogH3) = N3.frac (143712253432718903069329872619273701272965497844799885992983377882580975) (68855176356700854191995014397056889381217769808577261659456371401866821557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68855176356700854191995014397056889381217769808577261659456371401866821557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (344275881783504270959975071985284446906088849042886308297281857009334107785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 68855176356700854191995014397056889381217769808577261659456371401866821557 + (143712253432718903069329872619273701272965497844799885992983377882580975 : Int) * 5) * (344275881783504270959975071985284446906088849042886308297281857009334107785 : Int) = (69573737623864448707341663760153257887582597297801261089421288291279726432 : Int) * 5 * 68855176356700854191995014397056889381217769808577261659456371401866821557 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G038082P03LogY ^ 2) * q11EdgeS002G038082P03LogH3)) = N3.frac (69573737623864448707341663760153257887582597297801261089421288291279726432) (344275881783504270959975071985284446906088849042886308297281857009334107785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (344275881783504270959975071985284446906088849042886308297281857009334107785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (344275881783504270959975071985284446906088849042886308297281857009334107785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (69573737623864448707341663760153257887582597297801261089421288291279726432 : Int) * 344275881783504270959975071985284446906088849042886308297281857009334107785 = (69573737623864448707341663760153257887582597297801261089421288291279726432 : Int) * 344275881783504270959975071985284446906088849042886308297281857009334107785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G038082P03LogY ^ 2) * q11EdgeS002G038082P03LogH3)) = q11EdgeS002G038082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082P03LogY ^ 2) 2 3 q11EdgeS002G038082P03LogH3 q11EdgeS002G038082P03LogH2 q11EdgeS002G038082P03LogH3_exact hBridge32
theorem q11EdgeS002G038082P03LogH1_exact : hsum (q11EdgeS002G038082P03LogY ^ 2) 1 5 = q11EdgeS002G038082P03LogH1 := by
  have hBridge1 : q11EdgeS002G038082P03LogY = N3.frac (-117972436485) (981539191291) := rfl
  have hInt2 : (981539191291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (981539191291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (963419184040190290246681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-117972436485 : Int) * (-117972436485 : Int) * (963419184040190290246681 : Int) = (13917495770207359155225 : Int) * 981539191291 * 981539191291 := rfl
  have hBridge6 : (q11EdgeS002G038082P03LogY * q11EdgeS002G038082P03LogY) = N3.frac (13917495770207359155225) (963419184040190290246681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P03LogY ^ 2) = (q11EdgeS002G038082P03LogY * q11EdgeS002G038082P03LogY) := pow_two q11EdgeS002G038082P03LogY
  have hBridge8 : (q11EdgeS002G038082P03LogY ^ 2) = N3.frac (13917495770207359155225) (963419184040190290246681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P03LogH1 = N3.frac (66917373141974729440955434577078455072451443178482712786259550412511316502740637625806256112546637) (199009193467548418201551091903656357268015507177466384640348265581709648780570922224613972815506951) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082P03LogH2 = N3.frac (69573737623864448707341663760153257887582597297801261089421288291279726432) (344275881783504270959975071985284446906088849042886308297281857009334107785) := rfl
  have hInt19 : (963419184040190290246681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (344275881783504270959975071985284446906088849042886308297281857009334107785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (66336397822516139400517030634552119089338502392488794880116088527236549593523640741537990938502317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13917495770207359155225 : Int) * (69573737623864448707341663760153257887582597297801261089421288291279726432 : Int) * (66336397822516139400517030634552119089338502392488794880116088527236549593523640741537990938502317 : Int) = (193658439819530013479467980842111994370980261997972635381153961758255636405665628089421724681440 : Int) * 963419184040190290246681 * 344275881783504270959975071985284446906088849042886308297281857009334107785 := rfl
  have hBridge23 : ((q11EdgeS002G038082P03LogY ^ 2) * q11EdgeS002G038082P03LogH2) = N3.frac (193658439819530013479467980842111994370980261997972635381153961758255636405665628089421724681440) (66336397822516139400517030634552119089338502392488794880116088527236549593523640741537990938502317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (66336397822516139400517030634552119089338502392488794880116088527236549593523640741537990938502317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (199009193467548418201551091903656357268015507177466384640348265581709648780570922224613972815506951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 66336397822516139400517030634552119089338502392488794880116088527236549593523640741537990938502317 + (193658439819530013479467980842111994370980261997972635381153961758255636405665628089421724681440 : Int) * 3) * (199009193467548418201551091903656357268015507177466384640348265581709648780570922224613972815506951 : Int) = (66917373141974729440955434577078455072451443178482712786259550412511316502740637625806256112546637 : Int) * 3 * 66336397822516139400517030634552119089338502392488794880116088527236549593523640741537990938502317 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G038082P03LogY ^ 2) * q11EdgeS002G038082P03LogH2)) = N3.frac (66917373141974729440955434577078455072451443178482712786259550412511316502740637625806256112546637) (199009193467548418201551091903656357268015507177466384640348265581709648780570922224613972815506951) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (199009193467548418201551091903656357268015507177466384640348265581709648780570922224613972815506951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (199009193467548418201551091903656357268015507177466384640348265581709648780570922224613972815506951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (66917373141974729440955434577078455072451443178482712786259550412511316502740637625806256112546637 : Int) * 199009193467548418201551091903656357268015507177466384640348265581709648780570922224613972815506951 = (66917373141974729440955434577078455072451443178482712786259550412511316502740637625806256112546637 : Int) * 199009193467548418201551091903656357268015507177466384640348265581709648780570922224613972815506951 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G038082P03LogY ^ 2) * q11EdgeS002G038082P03LogH2)) = q11EdgeS002G038082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082P03LogY ^ 2) 1 4 q11EdgeS002G038082P03LogH2 q11EdgeS002G038082P03LogH1 q11EdgeS002G038082P03LogH2_exact hBridge32
theorem q11EdgeS002G038082P03LogH0_exact : hsum (q11EdgeS002G038082P03LogY ^ 2) 0 6 = q11EdgeS002G038082P03LogH0 := by
  have hBridge1 : q11EdgeS002G038082P03LogY = N3.frac (-117972436485) (981539191291) := rfl
  have hInt2 : (981539191291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (981539191291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (963419184040190290246681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-117972436485 : Int) * (-117972436485 : Int) * (963419184040190290246681 : Int) = (13917495770207359155225 : Int) * 981539191291 * 981539191291 := rfl
  have hBridge6 : (q11EdgeS002G038082P03LogY * q11EdgeS002G038082P03LogY) = N3.frac (13917495770207359155225) (963419184040190290246681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P03LogY ^ 2) = (q11EdgeS002G038082P03LogY * q11EdgeS002G038082P03LogY) := pow_two q11EdgeS002G038082P03LogY
  have hBridge8 : (q11EdgeS002G038082P03LogY ^ 2) = N3.frac (13917495770207359155225) (963419184040190290246681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082P03LogH0 = N3.frac (64220199014886228542617917191943239370741716310883704153491154254582191988720354530147030105943285049615855812993198302652) (63909758262333954930482587955486514173121798395030604100941749430845907625765304308672022668509528549848441428602620059877) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082P03LogH1 = N3.frac (66917373141974729440955434577078455072451443178482712786259550412511316502740637625806256112546637) (199009193467548418201551091903656357268015507177466384640348265581709648780570922224613972815506951) := rfl
  have hInt19 : (963419184040190290246681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (199009193467548418201551091903656357268015507177466384640348265581709648780570922224613972815506951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (63909758262333954930482587955486514173121798395030604100941749430845907625765304308672022668509528549848441428602620059877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13917495770207359155225 : Int) * (66917373141974729440955434577078455072451443178482712786259550412511316502740637625806256112546637 : Int) * (63909758262333954930482587955486514173121798395030604100941749430845907625765304308672022668509528549848441428602620059877 : Int) = (310440752552273612135329236456725197619917915853100052549404823736284362955050221475007437433756499767414384390578242775 : Int) * 963419184040190290246681 * 199009193467548418201551091903656357268015507177466384640348265581709648780570922224613972815506951 := rfl
  have hBridge23 : ((q11EdgeS002G038082P03LogY ^ 2) * q11EdgeS002G038082P03LogH1) = N3.frac (310440752552273612135329236456725197619917915853100052549404823736284362955050221475007437433756499767414384390578242775) (63909758262333954930482587955486514173121798395030604100941749430845907625765304308672022668509528549848441428602620059877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (63909758262333954930482587955486514173121798395030604100941749430845907625765304308672022668509528549848441428602620059877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (63909758262333954930482587955486514173121798395030604100941749430845907625765304308672022668509528549848441428602620059877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 63909758262333954930482587955486514173121798395030604100941749430845907625765304308672022668509528549848441428602620059877 + (310440752552273612135329236456725197619917915853100052549404823736284362955050221475007437433756499767414384390578242775 : Int) * 1) * (63909758262333954930482587955486514173121798395030604100941749430845907625765304308672022668509528549848441428602620059877 : Int) = (64220199014886228542617917191943239370741716310883704153491154254582191988720354530147030105943285049615855812993198302652 : Int) * 1 * 63909758262333954930482587955486514173121798395030604100941749430845907625765304308672022668509528549848441428602620059877 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G038082P03LogY ^ 2) * q11EdgeS002G038082P03LogH1)) = N3.frac (64220199014886228542617917191943239370741716310883704153491154254582191988720354530147030105943285049615855812993198302652) (63909758262333954930482587955486514173121798395030604100941749430845907625765304308672022668509528549848441428602620059877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (63909758262333954930482587955486514173121798395030604100941749430845907625765304308672022668509528549848441428602620059877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (63909758262333954930482587955486514173121798395030604100941749430845907625765304308672022668509528549848441428602620059877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (64220199014886228542617917191943239370741716310883704153491154254582191988720354530147030105943285049615855812993198302652 : Int) * 63909758262333954930482587955486514173121798395030604100941749430845907625765304308672022668509528549848441428602620059877 = (64220199014886228542617917191943239370741716310883704153491154254582191988720354530147030105943285049615855812993198302652 : Int) * 63909758262333954930482587955486514173121798395030604100941749430845907625765304308672022668509528549848441428602620059877 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G038082P03LogY ^ 2) * q11EdgeS002G038082P03LogH1)) = q11EdgeS002G038082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082P03LogY ^ 2) 0 5 q11EdgeS002G038082P03LogH1 q11EdgeS002G038082P03LogH0 q11EdgeS002G038082P03LogH1_exact hBridge32
theorem q11EdgeS002G038082P03LogP0_exact : (q11EdgeS002G038082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G038082P03LogP0 := by
  have hBridge1 : q11EdgeS002G038082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G038082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G038082P03LogP1_exact : (q11EdgeS002G038082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G038082P03LogP1 := by
  have hBridge1 : q11EdgeS002G038082P03LogP1 = N3.frac (13917495770207359155225) (963419184040190290246681) := rfl
  have hBridge2 : q11EdgeS002G038082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G038082P03LogY = N3.frac (-117972436485) (981539191291) := rfl
  have hInt4 : (981539191291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (981539191291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (963419184040190290246681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-117972436485 : Int) * (-117972436485 : Int) * (963419184040190290246681 : Int) = (13917495770207359155225 : Int) * 981539191291 * 981539191291 := rfl
  have hBridge8 : (q11EdgeS002G038082P03LogY * q11EdgeS002G038082P03LogY) = N3.frac (13917495770207359155225) (963419184040190290246681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P03LogY ^ 2) = (q11EdgeS002G038082P03LogY * q11EdgeS002G038082P03LogY) := pow_two q11EdgeS002G038082P03LogY
  have hBridge10 : (q11EdgeS002G038082P03LogY ^ 2) = N3.frac (13917495770207359155225) (963419184040190290246681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (963419184040190290246681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (963419184040190290246681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (13917495770207359155225 : Int) * (963419184040190290246681 : Int) = (13917495770207359155225 : Int) * 1 * 963419184040190290246681 := rfl
  have hBridge15 : (q11EdgeS002G038082P03LogP0 * (q11EdgeS002G038082P03LogY ^ 2)) = N3.frac (13917495770207359155225) (963419184040190290246681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (963419184040190290246681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (963419184040190290246681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13917495770207359155225 : Int) * 963419184040190290246681 = (13917495770207359155225 : Int) * 963419184040190290246681 := rfl
  have hBridge19 : (q11EdgeS002G038082P03LogP0 * (q11EdgeS002G038082P03LogY ^ 2)) = q11EdgeS002G038082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P03LogY ^ 2) 0 q11EdgeS002G038082P03LogP0 q11EdgeS002G038082P03LogP1 q11EdgeS002G038082P03LogP0_exact hBridge19
theorem q11EdgeS002G038082P03LogP2_exact : (q11EdgeS002G038082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G038082P03LogP2 := by
  have hBridge1 : q11EdgeS002G038082P03LogP2 = N3.frac (193696688513739733231472419615755625644800625) (928176524176666049269976394886720461915831515761) := rfl
  have hBridge2 : q11EdgeS002G038082P03LogP1 = N3.frac (13917495770207359155225) (963419184040190290246681) := rfl
  have hBridge3 : q11EdgeS002G038082P03LogY = N3.frac (-117972436485) (981539191291) := rfl
  have hInt4 : (981539191291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (981539191291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (963419184040190290246681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-117972436485 : Int) * (-117972436485 : Int) * (963419184040190290246681 : Int) = (13917495770207359155225 : Int) * 981539191291 * 981539191291 := rfl
  have hBridge8 : (q11EdgeS002G038082P03LogY * q11EdgeS002G038082P03LogY) = N3.frac (13917495770207359155225) (963419184040190290246681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P03LogY ^ 2) = (q11EdgeS002G038082P03LogY * q11EdgeS002G038082P03LogY) := pow_two q11EdgeS002G038082P03LogY
  have hBridge10 : (q11EdgeS002G038082P03LogY ^ 2) = N3.frac (13917495770207359155225) (963419184040190290246681) := hBridge9.trans hBridge8
  have hInt11 : (963419184040190290246681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (963419184040190290246681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (928176524176666049269976394886720461915831515761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13917495770207359155225 : Int) * (13917495770207359155225 : Int) * (928176524176666049269976394886720461915831515761 : Int) = (193696688513739733231472419615755625644800625 : Int) * 963419184040190290246681 * 963419184040190290246681 := rfl
  have hBridge15 : (q11EdgeS002G038082P03LogP1 * (q11EdgeS002G038082P03LogY ^ 2)) = N3.frac (193696688513739733231472419615755625644800625) (928176524176666049269976394886720461915831515761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (928176524176666049269976394886720461915831515761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (928176524176666049269976394886720461915831515761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (193696688513739733231472419615755625644800625 : Int) * 928176524176666049269976394886720461915831515761 = (193696688513739733231472419615755625644800625 : Int) * 928176524176666049269976394886720461915831515761 := rfl
  have hBridge19 : (q11EdgeS002G038082P03LogP1 * (q11EdgeS002G038082P03LogY ^ 2)) = q11EdgeS002G038082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P03LogY ^ 2) 1 q11EdgeS002G038082P03LogP1 q11EdgeS002G038082P03LogP2 q11EdgeS002G038082P03LogP1_exact hBridge19
theorem q11EdgeS002G038082P03LogP3_exact : (q11EdgeS002G038082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G038082P03LogP3 := by
  have hBridge1 : q11EdgeS002G038082P03LogP3 = N3.frac (2695772843093145105830034862762338925579626026564603453513552015625) (894223069567543560935000186974764797158672335176328073499433394829439241) := rfl
  have hBridge2 : q11EdgeS002G038082P03LogP2 = N3.frac (193696688513739733231472419615755625644800625) (928176524176666049269976394886720461915831515761) := rfl
  have hBridge3 : q11EdgeS002G038082P03LogY = N3.frac (-117972436485) (981539191291) := rfl
  have hInt4 : (981539191291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (981539191291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (963419184040190290246681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-117972436485 : Int) * (-117972436485 : Int) * (963419184040190290246681 : Int) = (13917495770207359155225 : Int) * 981539191291 * 981539191291 := rfl
  have hBridge8 : (q11EdgeS002G038082P03LogY * q11EdgeS002G038082P03LogY) = N3.frac (13917495770207359155225) (963419184040190290246681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P03LogY ^ 2) = (q11EdgeS002G038082P03LogY * q11EdgeS002G038082P03LogY) := pow_two q11EdgeS002G038082P03LogY
  have hBridge10 : (q11EdgeS002G038082P03LogY ^ 2) = N3.frac (13917495770207359155225) (963419184040190290246681) := hBridge9.trans hBridge8
  have hInt11 : (928176524176666049269976394886720461915831515761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (963419184040190290246681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (894223069567543560935000186974764797158672335176328073499433394829439241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (193696688513739733231472419615755625644800625 : Int) * (13917495770207359155225 : Int) * (894223069567543560935000186974764797158672335176328073499433394829439241 : Int) = (2695772843093145105830034862762338925579626026564603453513552015625 : Int) * 928176524176666049269976394886720461915831515761 * 963419184040190290246681 := rfl
  have hBridge15 : (q11EdgeS002G038082P03LogP2 * (q11EdgeS002G038082P03LogY ^ 2)) = N3.frac (2695772843093145105830034862762338925579626026564603453513552015625) (894223069567543560935000186974764797158672335176328073499433394829439241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (894223069567543560935000186974764797158672335176328073499433394829439241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (894223069567543560935000186974764797158672335176328073499433394829439241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2695772843093145105830034862762338925579626026564603453513552015625 : Int) * 894223069567543560935000186974764797158672335176328073499433394829439241 = (2695772843093145105830034862762338925579626026564603453513552015625 : Int) * 894223069567543560935000186974764797158672335176328073499433394829439241 := rfl
  have hBridge19 : (q11EdgeS002G038082P03LogP2 * (q11EdgeS002G038082P03LogY ^ 2)) = q11EdgeS002G038082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P03LogY ^ 2) 2 q11EdgeS002G038082P03LogP2 q11EdgeS002G038082P03LogP3 q11EdgeS002G038082P03LogP2_exact hBridge19
theorem q11EdgeS002G038082P03LogP4_exact : (q11EdgeS002G038082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G038082P03LogP4 := by
  have hBridge1 : q11EdgeS002G038082P03LogP4 = N3.frac (37518407141188713905808003586580641763635487432448101592342111396143599110299096000390625) (861511660032677135071649748500676871290110420681672660780728422431643501214592736903090791409121) := rfl
  have hBridge2 : q11EdgeS002G038082P03LogP3 = N3.frac (2695772843093145105830034862762338925579626026564603453513552015625) (894223069567543560935000186974764797158672335176328073499433394829439241) := rfl
  have hBridge3 : q11EdgeS002G038082P03LogY = N3.frac (-117972436485) (981539191291) := rfl
  have hInt4 : (981539191291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (981539191291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (963419184040190290246681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-117972436485 : Int) * (-117972436485 : Int) * (963419184040190290246681 : Int) = (13917495770207359155225 : Int) * 981539191291 * 981539191291 := rfl
  have hBridge8 : (q11EdgeS002G038082P03LogY * q11EdgeS002G038082P03LogY) = N3.frac (13917495770207359155225) (963419184040190290246681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P03LogY ^ 2) = (q11EdgeS002G038082P03LogY * q11EdgeS002G038082P03LogY) := pow_two q11EdgeS002G038082P03LogY
  have hBridge10 : (q11EdgeS002G038082P03LogY ^ 2) = N3.frac (13917495770207359155225) (963419184040190290246681) := hBridge9.trans hBridge8
  have hInt11 : (894223069567543560935000186974764797158672335176328073499433394829439241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (963419184040190290246681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (861511660032677135071649748500676871290110420681672660780728422431643501214592736903090791409121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2695772843093145105830034862762338925579626026564603453513552015625 : Int) * (13917495770207359155225 : Int) * (861511660032677135071649748500676871290110420681672660780728422431643501214592736903090791409121 : Int) = (37518407141188713905808003586580641763635487432448101592342111396143599110299096000390625 : Int) * 894223069567543560935000186974764797158672335176328073499433394829439241 * 963419184040190290246681 := rfl
  have hBridge15 : (q11EdgeS002G038082P03LogP3 * (q11EdgeS002G038082P03LogY ^ 2)) = N3.frac (37518407141188713905808003586580641763635487432448101592342111396143599110299096000390625) (861511660032677135071649748500676871290110420681672660780728422431643501214592736903090791409121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (861511660032677135071649748500676871290110420681672660780728422431643501214592736903090791409121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (861511660032677135071649748500676871290110420681672660780728422431643501214592736903090791409121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37518407141188713905808003586580641763635487432448101592342111396143599110299096000390625 : Int) * 861511660032677135071649748500676871290110420681672660780728422431643501214592736903090791409121 = (37518407141188713905808003586580641763635487432448101592342111396143599110299096000390625 : Int) * 861511660032677135071649748500676871290110420681672660780728422431643501214592736903090791409121 := rfl
  have hBridge19 : (q11EdgeS002G038082P03LogP3 * (q11EdgeS002G038082P03LogY ^ 2)) = q11EdgeS002G038082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P03LogY ^ 2) 3 q11EdgeS002G038082P03LogP3 q11EdgeS002G038082P03LogP4 q11EdgeS002G038082P03LogP3_exact hBridge19
theorem q11EdgeS002G038082P03LogP5_exact : (q11EdgeS002G038082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G038082P03LogP5 := by
  have hBridge1 : q11EdgeS002G038082P03LogP5 = N3.frac (522162272692411503766007567366193468354039368185430423454775142348540372478460614054563123928878426270009765625) (829996860549791622473799843577746937313270109026371481830412330270726073061887068943792502188435435712317421150683377401) := rfl
  have hBridge2 : q11EdgeS002G038082P03LogP4 = N3.frac (37518407141188713905808003586580641763635487432448101592342111396143599110299096000390625) (861511660032677135071649748500676871290110420681672660780728422431643501214592736903090791409121) := rfl
  have hBridge3 : q11EdgeS002G038082P03LogY = N3.frac (-117972436485) (981539191291) := rfl
  have hInt4 : (981539191291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (981539191291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (963419184040190290246681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-117972436485 : Int) * (-117972436485 : Int) * (963419184040190290246681 : Int) = (13917495770207359155225 : Int) * 981539191291 * 981539191291 := rfl
  have hBridge8 : (q11EdgeS002G038082P03LogY * q11EdgeS002G038082P03LogY) = N3.frac (13917495770207359155225) (963419184040190290246681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P03LogY ^ 2) = (q11EdgeS002G038082P03LogY * q11EdgeS002G038082P03LogY) := pow_two q11EdgeS002G038082P03LogY
  have hBridge10 : (q11EdgeS002G038082P03LogY ^ 2) = N3.frac (13917495770207359155225) (963419184040190290246681) := hBridge9.trans hBridge8
  have hInt11 : (861511660032677135071649748500676871290110420681672660780728422431643501214592736903090791409121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (963419184040190290246681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (829996860549791622473799843577746937313270109026371481830412330270726073061887068943792502188435435712317421150683377401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37518407141188713905808003586580641763635487432448101592342111396143599110299096000390625 : Int) * (13917495770207359155225 : Int) * (829996860549791622473799843577746937313270109026371481830412330270726073061887068943792502188435435712317421150683377401 : Int) = (522162272692411503766007567366193468354039368185430423454775142348540372478460614054563123928878426270009765625 : Int) * 861511660032677135071649748500676871290110420681672660780728422431643501214592736903090791409121 * 963419184040190290246681 := rfl
  have hBridge15 : (q11EdgeS002G038082P03LogP4 * (q11EdgeS002G038082P03LogY ^ 2)) = N3.frac (522162272692411503766007567366193468354039368185430423454775142348540372478460614054563123928878426270009765625) (829996860549791622473799843577746937313270109026371481830412330270726073061887068943792502188435435712317421150683377401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (829996860549791622473799843577746937313270109026371481830412330270726073061887068943792502188435435712317421150683377401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (829996860549791622473799843577746937313270109026371481830412330270726073061887068943792502188435435712317421150683377401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (522162272692411503766007567366193468354039368185430423454775142348540372478460614054563123928878426270009765625 : Int) * 829996860549791622473799843577746937313270109026371481830412330270726073061887068943792502188435435712317421150683377401 = (522162272692411503766007567366193468354039368185430423454775142348540372478460614054563123928878426270009765625 : Int) * 829996860549791622473799843577746937313270109026371481830412330270726073061887068943792502188435435712317421150683377401 := rfl
  have hBridge19 : (q11EdgeS002G038082P03LogP4 * (q11EdgeS002G038082P03LogY ^ 2)) = q11EdgeS002G038082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P03LogY ^ 2) 4 q11EdgeS002G038082P03LogP4 q11EdgeS002G038082P03LogP5 q11EdgeS002G038082P03LogP4_exact hBridge19
theorem q11EdgeS002G038082P03LogP6_exact : (q11EdgeS002G038082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G038082P03LogP6 := by
  have hBridge1 : q11EdgeS002G038082P03LogP6 = N3.frac (7267191221558498742518613924295978872058982924956006868664465423697554699152922466364925258916940249891447004397705579002500244140625) (799634898146799851023074446983076275243653546980612186279402944880189758279371824892411722000781060127547841673875555943083733186797362510656081) := rfl
  have hBridge2 : q11EdgeS002G038082P03LogP5 = N3.frac (522162272692411503766007567366193468354039368185430423454775142348540372478460614054563123928878426270009765625) (829996860549791622473799843577746937313270109026371481830412330270726073061887068943792502188435435712317421150683377401) := rfl
  have hBridge3 : q11EdgeS002G038082P03LogY = N3.frac (-117972436485) (981539191291) := rfl
  have hInt4 : (981539191291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (981539191291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (963419184040190290246681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-117972436485 : Int) * (-117972436485 : Int) * (963419184040190290246681 : Int) = (13917495770207359155225 : Int) * 981539191291 * 981539191291 := rfl
  have hBridge8 : (q11EdgeS002G038082P03LogY * q11EdgeS002G038082P03LogY) = N3.frac (13917495770207359155225) (963419184040190290246681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P03LogY ^ 2) = (q11EdgeS002G038082P03LogY * q11EdgeS002G038082P03LogY) := pow_two q11EdgeS002G038082P03LogY
  have hBridge10 : (q11EdgeS002G038082P03LogY ^ 2) = N3.frac (13917495770207359155225) (963419184040190290246681) := hBridge9.trans hBridge8
  have hInt11 : (829996860549791622473799843577746937313270109026371481830412330270726073061887068943792502188435435712317421150683377401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (963419184040190290246681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (799634898146799851023074446983076275243653546980612186279402944880189758279371824892411722000781060127547841673875555943083733186797362510656081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (522162272692411503766007567366193468354039368185430423454775142348540372478460614054563123928878426270009765625 : Int) * (13917495770207359155225 : Int) * (799634898146799851023074446983076275243653546980612186279402944880189758279371824892411722000781060127547841673875555943083733186797362510656081 : Int) = (7267191221558498742518613924295978872058982924956006868664465423697554699152922466364925258916940249891447004397705579002500244140625 : Int) * 829996860549791622473799843577746937313270109026371481830412330270726073061887068943792502188435435712317421150683377401 * 963419184040190290246681 := rfl
  have hBridge15 : (q11EdgeS002G038082P03LogP5 * (q11EdgeS002G038082P03LogY ^ 2)) = N3.frac (7267191221558498742518613924295978872058982924956006868664465423697554699152922466364925258916940249891447004397705579002500244140625) (799634898146799851023074446983076275243653546980612186279402944880189758279371824892411722000781060127547841673875555943083733186797362510656081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (799634898146799851023074446983076275243653546980612186279402944880189758279371824892411722000781060127547841673875555943083733186797362510656081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (799634898146799851023074446983076275243653546980612186279402944880189758279371824892411722000781060127547841673875555943083733186797362510656081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7267191221558498742518613924295978872058982924956006868664465423697554699152922466364925258916940249891447004397705579002500244140625 : Int) * 799634898146799851023074446983076275243653546980612186279402944880189758279371824892411722000781060127547841673875555943083733186797362510656081 = (7267191221558498742518613924295978872058982924956006868664465423697554699152922466364925258916940249891447004397705579002500244140625 : Int) * 799634898146799851023074446983076275243653546980612186279402944880189758279371824892411722000781060127547841673875555943083733186797362510656081 := rfl
  have hBridge19 : (q11EdgeS002G038082P03LogP5 * (q11EdgeS002G038082P03LogY ^ 2)) = q11EdgeS002G038082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P03LogY ^ 2) 5 q11EdgeS002G038082P03LogP5 q11EdgeS002G038082P03LogP6 q11EdgeS002G038082P03LogP5_exact hBridge19
def q11EdgeS002G038082P03LogPositive : QI := ⟨((1258659534001 : Rat) / 1099511627776), ((157332441751 : Rat) / 137438953472)⟩
theorem q11EdgeS002G038082P03LogPositive_exact : logPos q11EdgeS002G038082P03LogArgument q11EdgeS002G038082P03LogK = q11EdgeS002G038082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G038082P03LogArgument q11EdgeS002G038082P03LogK q11EdgeS002G038082P03LogDown q11EdgeS002G038082P03LogUp q11EdgeS002G038082P03LogY q11EdgeS002G038082P03LogH0 q11EdgeS002G038082P03LogP6 q11EdgeS002G038082P03LogPositive
    q11EdgeS002G038082P03LogDown_exact q11EdgeS002G038082P03LogUp_exact q11EdgeS002G038082P03LogY_exact q11EdgeS002G038082P03LogH0_exact q11EdgeS002G038082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P03LogDown = N3.frac (431783377403) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G038082P03LogUp = N3.frac (863566754807) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G038082P03LogY = N3.frac (-117972436485) (981539191291) := rfl
  have hBridge7 : q11EdgeS002G038082P03LogH0 = N3.frac (64220199014886228542617917191943239370741716310883704153491154254582191988720354530147030105943285049615855812993198302652) (63909758262333954930482587955486514173121798395030604100941749430845907625765304308672022668509528549848441428602620059877) := rfl
  have hBridge8 : q11EdgeS002G038082P03LogP6 = N3.frac (7267191221558498742518613924295978872058982924956006868664465423697554699152922466364925258916940249891447004397705579002500244140625) (799634898146799851023074446983076275243653546980612186279402944880189758279371824892411722000781060127547841673875555943083733186797362510656081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (431783377403 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 431783377402 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G038082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (981539191291 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 981539191290 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-117972436485 : Int) * 1 < (0 : Int) * 981539191291 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117972436484 rfl
  have hBridge16 : q11EdgeS002G038082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G038082P03LogY) = N3.frac (117972436485) (981539191291) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-117972436485) (981539191291))
  have hInt18 : (981539191291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (63909758262333954930482587955486514173121798395030604100941749430845907625765304308672022668509528549848441428602620059877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (62729932440414575548635521506185010227942579565501880902433552867851251701030566666100454968206062425145915180447396409775404576931207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-117972436485 : Int) * (64220199014886228542617917191943239370741716310883704153491154254582191988720354530147030105943285049615855812993198302652 : Int) * (62729932440414575548635521506185010227942579565501880902433552867851251701030566666100454968206062425145915180447396409775404576931207 : Int) = (-7576213349337725166245186351549513360389978494825616302469265886308035164601387861234452526884777016528056623547258124496622877058220 : Int) * 981539191291 * 63909758262333954930482587955486514173121798395030604100941749430845907625765304308672022668509528549848441428602620059877 := rfl
  have hBridge22 : (q11EdgeS002G038082P03LogY * q11EdgeS002G038082P03LogH0) = N3.frac (-7576213349337725166245186351549513360389978494825616302469265886308035164601387861234452526884777016528056623547258124496622877058220) (62729932440414575548635521506185010227942579565501880902433552867851251701030566666100454968206062425145915180447396409775404576931207) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (62729932440414575548635521506185010227942579565501880902433552867851251701030566666100454968206062425145915180447396409775404576931207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62729932440414575548635521506185010227942579565501880902433552867851251701030566666100454968206062425145915180447396409775404576931207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7576213349337725166245186351549513360389978494825616302469265886308035164601387861234452526884777016528056623547258124496622877058220 : Int) * (62729932440414575548635521506185010227942579565501880902433552867851251701030566666100454968206062425145915180447396409775404576931207 : Int) = (-15152426698675450332490372703099026720779956989651232604938531772616070329202775722468905053769554033056113247094516248993245754116440 : Int) * 1 * 62729932440414575548635521506185010227942579565501880902433552867851251701030566666100454968206062425145915180447396409775404576931207 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G038082P03LogY * q11EdgeS002G038082P03LogH0)) = N3.frac (-15152426698675450332490372703099026720779956989651232604938531772616070329202775722468905053769554033056113247094516248993245754116440) (62729932440414575548635521506185010227942579565501880902433552867851251701030566666100454968206062425145915180447396409775404576931207) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (981539191291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (799634898146799851023074446983076275243653546980612186279402944880189758279371824892411722000781060127547841673875555943083733186797362510656081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (784872991255071080372827771672255741966024226483533760176784612688025304228155392652388664695255354227942953827488320942147436296866301437001131114571390571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (117972436485 : Int) * (7267191221558498742518613924295978872058982924956006868664465423697554699152922466364925258916940249891447004397705579002500244140625 : Int) * (784872991255071080372827771672255741966024226483533760176784612688025304228155392652388664695255354227942953827488320942147436296866301437001131114571390571 : Int) = (857328254809659555613729550114243965824880304288072041732742383973638385595631428965365693939350913520858759871051837098602609708076876220703125 : Int) * 981539191291 * 799634898146799851023074446983076275243653546980612186279402944880189758279371824892411722000781060127547841673875555943083733186797362510656081 := rfl
  have hBridge32 : ((-q11EdgeS002G038082P03LogY) * q11EdgeS002G038082P03LogP6) = N3.frac (857328254809659555613729550114243965824880304288072041732742383973638385595631428965365693939350913520858759871051837098602609708076876220703125) (784872991255071080372827771672255741966024226483533760176784612688025304228155392652388664695255354227942953827488320942147436296866301437001131114571390571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (981539191291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (981539191291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (963419184040190290246681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-117972436485 : Int) * (-117972436485 : Int) * (963419184040190290246681 : Int) = (13917495770207359155225 : Int) * 981539191291 * 981539191291 := rfl
  have hBridge37 : (q11EdgeS002G038082P03LogY * q11EdgeS002G038082P03LogY) = N3.frac (13917495770207359155225) (963419184040190290246681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G038082P03LogY ^ 2) = (q11EdgeS002G038082P03LogY * q11EdgeS002G038082P03LogY) := pow_two q11EdgeS002G038082P03LogY
  have hBridge39 : (q11EdgeS002G038082P03LogY ^ 2) = N3.frac (13917495770207359155225) (963419184040190290246681) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (963419184040190290246681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (963419184040190290246681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 963419184040190290246681 - (13917495770207359155225 : Int) * 1) * (963419184040190290246681 : Int) = (949501688269982931091456 : Int) * 1 * 963419184040190290246681 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G038082P03LogY ^ 2)) = N3.frac (949501688269982931091456) (963419184040190290246681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (784872991255071080372827771672255741966024226483533760176784612688025304228155392652388664695255354227942953827488320942147436296866301437001131114571390571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (963419184040190290246681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (773534763080981947151494706881754236624131402714193694938146007852681559465718103979273851357841471198364777470412252136826144668209672361305683795006980096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (949501688269982931091456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (857328254809659555613729550114243965824880304288072041732742383973638385595631428965365693939350913520858759871051837098602609708076876220703125 : Int) * 963419184040190290246681 * (773534763080981947151494706881754236624131402714193694938146007852681559465718103979273851357841471198364777470412252136826144668209672361305683795006980096 : Int) = (857328254809659555613729550114243965824880304288072041732742383973638385595631428965365693939350913520858759871051837098602609708076876220703125 : Int) * 784872991255071080372827771672255741966024226483533760176784612688025304228155392652388664695255354227942953827488320942147436296866301437001131114571390571 * (949501688269982931091456 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G038082P03LogY) * q11EdgeS002G038082P03LogP6) / ((1 : Rat) - (q11EdgeS002G038082P03LogY ^ 2))) = N3.frac (857328254809659555613729550114243965824880304288072041732742383973638385595631428965365693939350913520858759871051837098602609708076876220703125) (773534763080981947151494706881754236624131402714193694938146007852681559465718103979273851357841471198364777470412252136826144668209672361305683795006980096) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (773534763080981947151494706881754236624131402714193694938146007852681559465718103979273851357841471198364777470412252136826144668209672361305683795006980096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (386767381540490973575747353440877118312065701357096847469073003926340779732859051989636925678920735599182388735206126068413072334104836180652841897503490048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (857328254809659555613729550114243965824880304288072041732742383973638385595631428965365693939350913520858759871051837098602609708076876220703125 : Int) * (386767381540490973575747353440877118312065701357096847469073003926340779732859051989636925678920735599182388735206126068413072334104836180652841897503490048 : Int) = (857328254809659555613729550114243965824880304288072041732742383973638385595631428965365693939350913520858759871051837098602609708076876220703125 : Int) * 1 * 773534763080981947151494706881754236624131402714193694938146007852681559465718103979273851357841471198364777470412252136826144668209672361305683795006980096 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G038082P03LogY) * q11EdgeS002G038082P03LogP6) / ((1 : Rat) - (q11EdgeS002G038082P03LogY ^ 2)))) = N3.frac (857328254809659555613729550114243965824880304288072041732742383973638385595631428965365693939350913520858759871051837098602609708076876220703125) (386767381540490973575747353440877118312065701357096847469073003926340779732859051989636925678920735599182388735206126068413072334104836180652841897503490048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G038082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G038082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G038082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G038082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((863566754807 : Int) * 549755813888 - (431783377403 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G038082P03LogUp - q11EdgeS002G038082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (863566754806 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (431783377403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (863566754806 : Int) = (1 : Int) * 1099511627776 * (431783377403 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G038082P03LogUp - q11EdgeS002G038082P03LogDown) / q11EdgeS002G038082P03LogDown) = N3.frac (1) (863566754806) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (62729932440414575548635521506185010227942579565501880902433552867851251701030566666100454968206062425145915180447396409775404576931207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (386767381540490973575747353440877118312065701357096847469073003926340779732859051989636925678920735599182388735206126068413072334104836180652841897503490048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4254441196945400709333220887849648301432722714928065322159803043189748577061449571886006182468128091591006276087267386752543795675153197987181260872538390528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-15152426698675450332490372703099026720779956989651232604938531772616070329202775722468905053769554033056113247094516248993245754116440 : Int) * 386767381540490973575747353440877118312065701357096847469073003926340779732859051989636925678920735599182388735206126068413072334104836180652841897503490048 - (857328254809659555613729550114243965824880304288072041732742383973638385595631428965365693939350913520858759871051837098602609708076876220703125 : Int) * 62729932440414575548635521506185010227942579565501880902433552867851251701030566666100454968206062425145915180447396409775404576931207) * (4254441196945400709333220887849648301432722714928065322159803043189748577061449571886006182468128091591006276087267386752543795675153197987181260872538390528 : Int) = (-1027661052279395184239806423683635742180612496588313674173268881546931878040104437223431980502996802393727167465894657039167267935869706886667993508007244135 : Int) * 62729932440414575548635521506185010227942579565501880902433552867851251701030566666100454968206062425145915180447396409775404576931207 * 386767381540490973575747353440877118312065701357096847469073003926340779732859051989636925678920735599182388735206126068413072334104836180652841897503490048 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G038082P03LogY * q11EdgeS002G038082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G038082P03LogY) * q11EdgeS002G038082P03LogP6) / ((1 : Rat) - (q11EdgeS002G038082P03LogY ^ 2))))) = N3.frac (-1027661052279395184239806423683635742180612496588313674173268881546931878040104437223431980502996802393727167465894657039167267935869706886667993508007244135) (4254441196945400709333220887849648301432722714928065322159803043189748577061449571886006182468128091591006276087267386752543795675153197987181260872538390528) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G038082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4254441196945400709333220887849648301432722714928065322159803043189748577061449571886006182468128091591006276087267386752543795675153197987181260872538390528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2028675650093746523539171642231773520199166638816864644126798173518060959368443284934046832307876630588057649654039090515396020734383200639334326206464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1027661052279395184239806423683635742180612496588313674173268881546931878040104437223431980502996802393727167465894657039167267935869706886667993508007244135 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 4254441196945400709333220887849648301432722714928065322159803043189748577061449571886006182468128091591006276087267386752543795675153197987181260872538390528) * (2028675650093746523539171642231773520199166638816864644126798173518060959368443284934046832307876630588057649654039090515396020734383200639334326206464000000000000000000000 : Int) = (2322314638501249233192866098719505083888773188782262753337272996600041574304357738951096845379926625693049502263983935920701332855186390200261739954423881042155852816021101 : Int) * 4254441196945400709333220887849648301432722714928065322159803043189748577061449571886006182468128091591006276087267386752543795675153197987181260872538390528 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G038082P03LogY * q11EdgeS002G038082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G038082P03LogY) * q11EdgeS002G038082P03LogP6) / ((1 : Rat) - (q11EdgeS002G038082P03LogY ^ 2))))) + ((q11EdgeS002G038082P03LogK : Rat) * L2.lo)) = N3.frac (2322314638501249233192866098719505083888773188782262753337272996600041574304357738951096845379926625693049502263983935920701332855186390200261739954423881042155852816021101) (2028675650093746523539171642231773520199166638816864644126798173518060959368443284934046832307876630588057649654039090515396020734383200639334326206464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (62729932440414575548635521506185010227942579565501880902433552867851251701030566666100454968206062425145915180447396409775404576931207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (386767381540490973575747353440877118312065701357096847469073003926340779732859051989636925678920735599182388735206126068413072334104836180652841897503490048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (607777313849342958476174412549949757347531816418295046022829006169964082437349938840858026066875441655858039441038198107506256525021885426740180124648341504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-15152426698675450332490372703099026720779956989651232604938531772616070329202775722468905053769554033056113247094516248993245754116440 : Int) * 386767381540490973575747353440877118312065701357096847469073003926340779732859051989636925678920735599182388735206126068413072334104836180652841897503490048 + (857328254809659555613729550114243965824880304288072041732742383973638385595631428965365693939350913520858759871051837098602609708076876220703125 : Int) * 62729932440414575548635521506185010227942579565501880902433552867851251701030566666100454968206062425145915180447396409775404576931207) * (607777313849342958476174412549949757347531816418295046022829006169964082437349938840858026066875441655858039441038198107506256525021885426740180124648341504 : Int) = (-146808721751504851804856273351447670296871304191452329639847328089830220798954913248618298437965536732437349624062252046000589645671492781870043175878825055 : Int) * 62729932440414575548635521506185010227942579565501880902433552867851251701030566666100454968206062425145915180447396409775404576931207 * 386767381540490973575747353440877118312065701357096847469073003926340779732859051989636925678920735599182388735206126068413072334104836180652841897503490048 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G038082P03LogY * q11EdgeS002G038082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G038082P03LogY) * q11EdgeS002G038082P03LogP6) / ((1 : Rat) - (q11EdgeS002G038082P03LogY ^ 2))))) = N3.frac (-146808721751504851804856273351447670296871304191452329639847328089830220798954913248618298437965536732437349624062252046000589645671492781870043175878825055) (607777313849342958476174412549949757347531816418295046022829006169964082437349938840858026066875441655858039441038198107506256525021885426740180124648341504) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (607777313849342958476174412549949757347531816418295046022829006169964082437349938840858026066875441655858039441038198107506256525021885426740180124648341504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (863566754806 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4254441196945400709333220887849648301432722714928065322159803043189748577061449571886006182468128091591006276087267386752543795675153197987181260872538390528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-146808721751504851804856273351447670296871304191452329639847328089830220798954913248618298437965536732437349624062252046000589645671492781870043175878825055 : Int) * 863566754806 + (1 : Int) * 607777313849342958476174412549949757347531816418295046022829006169964082437349938840858026066875441655858039441038198107506256525021885426740180124648341504) * (4254441196945400709333220887849648301432722714928065322159803043189748577061449571886006182468128091591006276087267386752543795675153197987181260872538390528 : Int) = (-1027661052255607370482005432168008237041884833922485139303393770351281231053155101113382431404917628789888130652459788939549059977239499944165259943484460697 : Int) * 607777313849342958476174412549949757347531816418295046022829006169964082437349938840858026066875441655858039441038198107506256525021885426740180124648341504 * 863566754806 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G038082P03LogY * q11EdgeS002G038082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G038082P03LogY) * q11EdgeS002G038082P03LogP6) / ((1 : Rat) - (q11EdgeS002G038082P03LogY ^ 2))))) + ((q11EdgeS002G038082P03LogUp - q11EdgeS002G038082P03LogDown) / q11EdgeS002G038082P03LogDown)) = N3.frac (-1027661052255607370482005432168008237041884833922485139303393770351281231053155101113382431404917628789888130652459788939549059977239499944165259943484460697) (4254441196945400709333220887849648301432722714928065322159803043189748577061449571886006182468128091591006276087267386752543795675153197987181260872538390528) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G038082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4254441196945400709333220887849648301432722714928065322159803043189748577061449571886006182468128091591006276087267386752543795675153197987181260872538390528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2028675650093746523539171642231773520199166638816864644126798173518060959368443284934046832307876630588057649654039090515396020734383200639334326206464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1027661052255607370482005432168008237041884833922485139303393770351281231053155101113382431404917628789888130652459788939549059977239499944165259943484460697 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 4254441196945400709333220887849648301432722714928065322159803043189748577061449571886006182468128091591006276087267386752543795675153197987181260872538390528) * (2028675650093746523539171642231773520199166638816864644126798173518060959368443284934046832307876630588057649654039090515396020734383200639334326206464000000000000000000000 : Int) = (2322314638512592146709058474813139835474444663449586739139322898860586722024346057488059853427126863323708152270455152257333212905275626324304165661226768879553601058277779 : Int) * 4254441196945400709333220887849648301432722714928065322159803043189748577061449571886006182468128091591006276087267386752543795675153197987181260872538390528 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G038082P03LogY * q11EdgeS002G038082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G038082P03LogY) * q11EdgeS002G038082P03LogP6) / ((1 : Rat) - (q11EdgeS002G038082P03LogY ^ 2))))) + ((q11EdgeS002G038082P03LogUp - q11EdgeS002G038082P03LogDown) / q11EdgeS002G038082P03LogDown)) + ((q11EdgeS002G038082P03LogK : Rat) * L2.hi)) = N3.frac (2322314638512592146709058474813139835474444663449586739139322898860586722024346057488059853427126863323708152270455152257333212905275626324304165661226768879553601058277779) (2028675650093746523539171642231773520199166638816864644126798173518060959368443284934046832307876630588057649654039090515396020734383200639334326206464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2028675650093746523539171642231773520199166638816864644126798173518060959368443284934046832307876630588057649654039090515396020734383200639334326206464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1258659534001 : Int) * 2028675650093746523539171642231773520199166638816864644126798173518060959368443284934046832307876630588057649654039090515396020734383200639334326206464000000000000000000000 ≤ (2322314638501249233192866098719505083888773188782262753337272996600041574304357738951096845379926625693049502263983935920701332855186390200261739954423881042155852816021101 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 370814115332457472891793457997998607871532201872118188180479116862212124458321352559518153445258454343414107339385369630284458103852024671317142965705006028834212073701376 rfl
  have hInt115 : (2322314638501249233192866098719505083888773188782262753337272996600041574304357738951096845379926625693049502263983935920701332855186390200261739954423881042155852816021101 : Int) * 1099511627776 < ((1258659534001 : Int)+1) * 2028675650093746523539171642231773520199166638816864644126798173518060959368443284934046832307876630588057649654039090515396020734383200639334326206464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1657861534761289050647378184233774912327634436944746455946319056655848834910121932374528678862618176244643542314653720885111562630531175968017183240758993971165787926298623 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G038082P03LogY * q11EdgeS002G038082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G038082P03LogY) * q11EdgeS002G038082P03LogP6) / ((1 : Rat) - (q11EdgeS002G038082P03LogY ^ 2))))) + ((q11EdgeS002G038082P03LogK : Rat) * L2.lo))) = N3.frac (1258659534001) 1099511627776 := root129_rdn_cert (1258659534001 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2028675650093746523539171642231773520199166638816864644126798173518060959368443284934046832307876630588057649654039090515396020734383200639334326206464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1258659534008 : Int)-1) * 2028675650093746523539171642231773520199166638816864644126798173518060959368443284934046832307876630588057649654039090515396020734383200639334326206464000000000000000000000 < (2322314638512592146709058474813139835474444663449586739139322898860586722024346057488059853427126863323708152270455152257333212905275626324304165661226768879553601058277779 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 670425518681049503930297512970397716116276076151131275493387506496577534529053444429757476297500422444908217395912837706704758499861359005701708601671583829517027459989503 rfl
  have hInt119 : (2322314638512592146709058474813139835474444663449586739139322898860586722024346057488059853427126863323708152270455152257333212905275626324304165661226768879553601058277779 : Int) * 1099511627776 ≤ (1258659534008 : Int) * 2028675650093746523539171642231773520199166638816864644126798173518060959368443284934046832307876630588057649654039090515396020734383200639334326206464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1358250131412697019608874129261375804082890562665733368633410667021483424839389840504289356010376208143149432258126252808691262234521841633632617604792416170482972540010496 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G038082P03LogY * q11EdgeS002G038082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G038082P03LogY) * q11EdgeS002G038082P03LogP6) / ((1 : Rat) - (q11EdgeS002G038082P03LogY ^ 2))))) + ((q11EdgeS002G038082P03LogUp - q11EdgeS002G038082P03LogDown) / q11EdgeS002G038082P03LogDown)) + ((q11EdgeS002G038082P03LogK : Rat) * L2.hi))) = N3.frac (1258659534008) 1099511627776 := root129_rup_cert (1258659534008 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G038082P03LogPositive.lo = N3.frac (1258659534001) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G038082P03LogPositive.hi = N3.frac (157332441751) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1258659534001 : Int) * 1099511627776 = (1258659534001 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G038082P03LogY * q11EdgeS002G038082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G038082P03LogY) * q11EdgeS002G038082P03LogP6) / ((1 : Rat) - (q11EdgeS002G038082P03LogY ^ 2))))) + ((q11EdgeS002G038082P03LogK : Rat) * L2.lo))) = q11EdgeS002G038082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1258659534008 : Int) * 137438953472 = (157332441751 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G038082P03LogY * q11EdgeS002G038082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G038082P03LogY) * q11EdgeS002G038082P03LogP6) / ((1 : Rat) - (q11EdgeS002G038082P03LogY ^ 2))))) + ((q11EdgeS002G038082P03LogUp - q11EdgeS002G038082P03LogDown) / q11EdgeS002G038082P03LogDown)) + ((q11EdgeS002G038082P03LogK : Rat) * L2.hi))) = q11EdgeS002G038082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G038082P03LogValue : QI := ⟨((1258659534001 : Rat) / 1099511627776), ((157332441751 : Rat) / 137438953472)⟩
theorem q11EdgeS002G038082P03LogValue_exact : logI q11EdgeS002G038082P03LogArgument = q11EdgeS002G038082P03LogValue := by
  refine q11LogI082_exact q11EdgeS002G038082P03LogArgument q11EdgeS002G038082P03LogK q11EdgeS002G038082P03LogPositive q11EdgeS002G038082P03LogValue q11EdgeS002G038082P03LogK_exact q11EdgeS002G038082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P03LogArgument = N3.frac (311918526878079504075937024043519500140241) (99285331826503231168149782950782001562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99285331826503231168149782950782001562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99285331826503231168149782950782001562499 rfl
  have hInt7 : (0 : Int) * 99285331826503231168149782950782001562500 < (311918526878079504075937024043519500140241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 311918526878079504075937024043519500140240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G038082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G038082P03LogPositive.lo = N3.frac (1258659534001) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G038082P03LogPositive.hi = N3.frac (157332441751) (137438953472) := rfl
  have hBridge11 : q11EdgeS002G038082P03LogValue.lo = N3.frac (1258659534001) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G038082P03LogValue.hi = N3.frac (157332441751) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1258659534001 : Int) * 1099511627776 = (1258659534001 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G038082P03LogPositive.lo = q11EdgeS002G038082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (157332441751 : Int) * 137438953472 = (157332441751 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS002G038082P03LogPositive.hi = q11EdgeS002G038082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G038082P03AtanMagnitude : Rat := ((554675274405101695671 : Rat) / 65221674631250000000)
def q11EdgeS002G038082P03AtanReduced : Rat := ((65221674631250000000 : Rat) / 554675274405101695671)
def q11EdgeS002G038082P03AtanRatio : Rat := ((65221674631250000000 : Rat) / 554675274405101695671)
def q11EdgeS002G038082P03AtanDown : Rat := ((129286436495 : Rat) / 1099511627776)
def q11EdgeS002G038082P03AtanUp : Rat := ((8080402281 : Rat) / 68719476736)
def q11EdgeS002G038082P03AtanIndex : Nat := 0
theorem q11EdgeS002G038082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G038082P03AtanArgument = q11EdgeS002G038082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G038082P03AtanArgument = N3.frac (554675274405101695671) (65221674631250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (65221674631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65221674631249999999 rfl
  have hInt5 : (0 : Int) * 65221674631250000000 ≤ (554675274405101695671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 554675274405101695671 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G038082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G038082P03AtanMagnitude = N3.frac (554675274405101695671) (65221674631250000000) := rfl
  have hInt8 : (65221674631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (65221674631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (554675274405101695671 : Int) * 65221674631250000000 = (554675274405101695671 : Int) * 65221674631250000000 := rfl
  have hBridge11 : q11EdgeS002G038082P03AtanArgument = q11EdgeS002G038082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G038082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G038082P03AtanMagnitude = q11EdgeS002G038082P03AtanReduced := by
  have hBridge1 : q11EdgeS002G038082P03AtanMagnitude = N3.frac (554675274405101695671) (65221674631250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (65221674631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65221674631249999999 rfl
  have hInt5 : (1 : Int) * 65221674631250000000 < (554675274405101695671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 489453599773851695670 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G038082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (65221674631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (554675274405101695671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (554675274405101695671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 65221674631250000000 * (554675274405101695671 : Int) = (65221674631250000000 : Int) * 1 * (554675274405101695671 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G038082P03AtanMagnitude) = N3.frac (65221674631250000000) (554675274405101695671) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G038082P03AtanReduced = N3.frac (65221674631250000000) (554675274405101695671) := rfl
  have hInt14 : (554675274405101695671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (554675274405101695671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (65221674631250000000 : Int) * 554675274405101695671 = (65221674631250000000 : Int) * 554675274405101695671 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G038082P03AtanMagnitude) = q11EdgeS002G038082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G038082P03AtanIndex_exact : atIdx q11EdgeS002G038082P03AtanReduced = q11EdgeS002G038082P03AtanIndex := by
  have hBridge1 : q11EdgeS002G038082P03AtanReduced = N3.frac (65221674631250000000) (554675274405101695671) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (554675274405101695671 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 554675274405101695670 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (65221674631250000000 : Int) * 8 < (1 : Int) * 554675274405101695671 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32901877355101695670 rfl
  have hBridge13 : q11EdgeS002G038082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G038082P03AtanIndex]
theorem q11EdgeS002G038082P03AtanRatio_exact : (q11EdgeS002G038082P03AtanReduced - (q11EdgeS002G038082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G038082P03AtanReduced * ((q11EdgeS002G038082P03AtanIndex : Rat) / 4)) = q11EdgeS002G038082P03AtanRatio := by
  have hBridge1 : q11EdgeS002G038082P03AtanReduced = N3.frac (65221674631250000000) (554675274405101695671) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G038082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G038082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G038082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G038082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (554675274405101695671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (554675274405101695671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((65221674631250000000 : Int) * 1 - (0 : Int) * 554675274405101695671) * (554675274405101695671 : Int) = (65221674631250000000 : Int) * 554675274405101695671 * 1 := rfl
  have hBridge16 : (q11EdgeS002G038082P03AtanReduced - ((q11EdgeS002G038082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (65221674631250000000) (554675274405101695671) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (554675274405101695671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (65221674631250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 554675274405101695671 * 1 := rfl
  have hBridge22 : (q11EdgeS002G038082P03AtanReduced * ((q11EdgeS002G038082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G038082P03AtanReduced * ((q11EdgeS002G038082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (554675274405101695671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (554675274405101695671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (65221674631250000000 : Int) * 1 * (554675274405101695671 : Int) = (65221674631250000000 : Int) * 554675274405101695671 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G038082P03AtanReduced - ((q11EdgeS002G038082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G038082P03AtanReduced * ((q11EdgeS002G038082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (65221674631250000000) (554675274405101695671) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G038082P03AtanRatio = N3.frac (65221674631250000000) (554675274405101695671) := rfl
  have hInt35 : (554675274405101695671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (554675274405101695671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (65221674631250000000 : Int) * 554675274405101695671 = (65221674631250000000 : Int) * 554675274405101695671 := rfl
  have hBridge38 : ((q11EdgeS002G038082P03AtanReduced - ((q11EdgeS002G038082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G038082P03AtanReduced * ((q11EdgeS002G038082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G038082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G038082P03AtanDown_exact : rdn q11EdgeS002G038082P03AtanRatio = q11EdgeS002G038082P03AtanDown := by
  have hBridge1 : q11EdgeS002G038082P03AtanRatio = N3.frac (65221674631250000000) (554675274405101695671) := rfl
  have hInt2 : 0 < (554675274405101695671 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (129286436495 : Int) * 554675274405101695671 ≤ (65221674631250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 360452776214442086855 rfl
  have hInt4 : (65221674631250000000 : Int) * 1099511627776 < ((129286436495 : Int)+1) * 554675274405101695671 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194222498190659608815 rfl
  have hBridge5 : (rdn q11EdgeS002G038082P03AtanRatio) = N3.frac (129286436495) 1099511627776 := root129_rdn_cert (129286436495 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G038082P03AtanDown = N3.frac (129286436495) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (129286436495 : Int) * 1099511627776 = (129286436495 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G038082P03AtanRatio) = q11EdgeS002G038082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G038082P03AtanUp_exact : rup q11EdgeS002G038082P03AtanRatio = q11EdgeS002G038082P03AtanUp := by
  have hBridge1 : q11EdgeS002G038082P03AtanRatio = N3.frac (65221674631250000000) (554675274405101695671) := rfl
  have hInt2 : 0 < (554675274405101695671 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((129286436496 : Int)-1) * 554675274405101695671 < (65221674631250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 360452776214442086854 rfl
  have hInt4 : (65221674631250000000 : Int) * 1099511627776 ≤ (129286436496 : Int) * 554675274405101695671 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 194222498190659608816 rfl
  have hBridge5 : (rup q11EdgeS002G038082P03AtanRatio) = N3.frac (129286436496) 1099511627776 := root129_rup_cert (129286436496 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G038082P03AtanUp = N3.frac (8080402281) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (129286436496 : Int) * 68719476736 = (8080402281 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G038082P03AtanRatio) = q11EdgeS002G038082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G038082P03AtanH0 : Rat := ((1781319525751405542826808521533635454681815936212375526338978026078799102263097301075688084192768654789561344199059101909793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS002G038082P03AtanH1 : Rat := ((489359751573385201463647189208745235253917314575890926396263838123527602133669165356464537262438591 : Rat) / (693 * 2 ^ 320))
def q11EdgeS002G038082P03AtanH2 : Rat := ((1212461241034557053418948466130696280462041974323714757598105903761660529893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G038082P03AtanH3 : Rat := ((143150311299640920369890758162957016772397477635199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G038082P03AtanH4 : Rat := ((13147749171806739910802711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G038082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G038082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G038082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G038082P03AtanP1 : Rat := ((16714982661575667885025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G038082P03AtanP2 : Rat := ((279390645376775198354706226616899156619250625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G038082P03AtanP3 : Rat := ((4670009793279233474513568278341934685708046274103123361494159390625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G038082P03AtanP4 : Rat := ((78059132724050956518608172975251468192263510034107599406556685721325212213416336562890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G038082P03AtanP5 : Rat := ((1304757050060145571731140716223612476941819958924874437577746478909229632476368398677963814313395948994150390625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G038082P03AtanP6 : Rat := ((21808991469323948970101530875750889154904893618779307501442774074765643199229217267630229528393526342524138638206117284592871337890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G038082P03AtanH6_exact : hsum (-q11EdgeS002G038082P03AtanDown ^ 2) 6 0 = q11EdgeS002G038082P03AtanH6 := by
  have hBridge1 : q11EdgeS002G038082P03AtanDown = N3.frac (129286436495) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (129286436495 : Int) * (129286436495 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16714982661575667885025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082P03AtanDown * q11EdgeS002G038082P03AtanDown) = N3.frac (16714982661575667885025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P03AtanDown ^ 2) = (q11EdgeS002G038082P03AtanDown * q11EdgeS002G038082P03AtanDown) := pow_two q11EdgeS002G038082P03AtanDown
  have hBridge8 : (q11EdgeS002G038082P03AtanDown ^ 2) = N3.frac (16714982661575667885025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P03AtanDown ^ 2)) = N3.frac (-16714982661575667885025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16714982661575667885025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G038082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G038082P03AtanH5_exact : hsum (-q11EdgeS002G038082P03AtanDown ^ 2) 5 1 = q11EdgeS002G038082P03AtanH5 := by
  have hBridge1 : q11EdgeS002G038082P03AtanDown = N3.frac (129286436495) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (129286436495 : Int) * (129286436495 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16714982661575667885025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082P03AtanDown * q11EdgeS002G038082P03AtanDown) = N3.frac (16714982661575667885025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P03AtanDown ^ 2) = (q11EdgeS002G038082P03AtanDown * q11EdgeS002G038082P03AtanDown) := pow_two q11EdgeS002G038082P03AtanDown
  have hBridge8 : (q11EdgeS002G038082P03AtanDown ^ 2) = N3.frac (16714982661575667885025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P03AtanDown ^ 2)) = N3.frac (-16714982661575667885025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16714982661575667885025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-16714982661575667885025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G038082P03AtanDown ^ 2)) * q11EdgeS002G038082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G038082P03AtanDown ^ 2)) * q11EdgeS002G038082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G038082P03AtanDown ^ 2)) * q11EdgeS002G038082P03AtanH6)) = q11EdgeS002G038082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082P03AtanDown ^ 2) 5 0 q11EdgeS002G038082P03AtanH6 q11EdgeS002G038082P03AtanH5 q11EdgeS002G038082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2109e53163e6cb8c : q11EdgeS002G038082P03AtanH4 = N3.frac (13147749171806739910802711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G038082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P03AtanH4_exact : hsum (-q11EdgeS002G038082P03AtanDown ^ 2) 4 2 = q11EdgeS002G038082P03AtanH4 := by
  have hBridge1 : q11EdgeS002G038082P03AtanDown = N3.frac (129286436495) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (129286436495 : Int) * (129286436495 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16714982661575667885025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082P03AtanDown * q11EdgeS002G038082P03AtanDown) = N3.frac (16714982661575667885025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P03AtanDown ^ 2) = (q11EdgeS002G038082P03AtanDown * q11EdgeS002G038082P03AtanDown) := pow_two q11EdgeS002G038082P03AtanDown
  have hBridge8 : (q11EdgeS002G038082P03AtanDown ^ 2) = N3.frac (16714982661575667885025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P03AtanDown ^ 2)) = N3.frac (-16714982661575667885025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16714982661575667885025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P03AtanH4 = N3.frac (13147749171806739910802711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2109e53163e6cb8c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-16714982661575667885025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-16714982661575667885025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G038082P03AtanDown ^ 2)) * q11EdgeS002G038082P03AtanH5) = N3.frac (-16714982661575667885025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-16714982661575667885025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13147749171806739910802711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G038082P03AtanDown ^ 2)) * q11EdgeS002G038082P03AtanH5)) = N3.frac (13147749171806739910802711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13147749171806739910802711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13147749171806739910802711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G038082P03AtanDown ^ 2)) * q11EdgeS002G038082P03AtanH5)) = q11EdgeS002G038082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082P03AtanDown ^ 2) 4 1 q11EdgeS002G038082P03AtanH5 q11EdgeS002G038082P03AtanH4 q11EdgeS002G038082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_334b7c499430980b : q11EdgeS002G038082P03AtanH3 = N3.frac (143150311299640920369890758162957016772397477635199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G038082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P03AtanH3_exact : hsum (-q11EdgeS002G038082P03AtanDown ^ 2) 3 3 = q11EdgeS002G038082P03AtanH3 := by
  have hBridge1 : q11EdgeS002G038082P03AtanDown = N3.frac (129286436495) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (129286436495 : Int) * (129286436495 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16714982661575667885025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082P03AtanDown * q11EdgeS002G038082P03AtanDown) = N3.frac (16714982661575667885025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P03AtanDown ^ 2) = (q11EdgeS002G038082P03AtanDown * q11EdgeS002G038082P03AtanDown) := pow_two q11EdgeS002G038082P03AtanDown
  have hBridge8 : (q11EdgeS002G038082P03AtanDown ^ 2) = N3.frac (16714982661575667885025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P03AtanDown ^ 2)) = N3.frac (-16714982661575667885025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16714982661575667885025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P03AtanH3 = N3.frac (143150311299640920369890758162957016772397477635199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_334b7c499430980b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082P03AtanH4 = N3.frac (13147749171806739910802711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2109e53163e6cb8c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-16714982661575667885025 : Int) * (13147749171806739910802711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-219764399445495504610577182279286024791406302775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082P03AtanDown ^ 2)) * q11EdgeS002G038082P03AtanH4) = N3.frac (-219764399445495504610577182279286024791406302775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-219764399445495504610577182279286024791406302775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143150311299640920369890758162957016772397477635199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G038082P03AtanDown ^ 2)) * q11EdgeS002G038082P03AtanH4)) = N3.frac (143150311299640920369890758162957016772397477635199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143150311299640920369890758162957016772397477635199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143150311299640920369890758162957016772397477635199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G038082P03AtanDown ^ 2)) * q11EdgeS002G038082P03AtanH4)) = q11EdgeS002G038082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082P03AtanDown ^ 2) 3 2 q11EdgeS002G038082P03AtanH4 q11EdgeS002G038082P03AtanH3 q11EdgeS002G038082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_df80cf14c6ac7222 : q11EdgeS002G038082P03AtanH2 = N3.frac (1212461241034557053418948466130696280462041974323714757598105903761660529893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G038082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P03AtanH2_exact : hsum (-q11EdgeS002G038082P03AtanDown ^ 2) 2 4 = q11EdgeS002G038082P03AtanH2 := by
  have hBridge1 : q11EdgeS002G038082P03AtanDown = N3.frac (129286436495) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (129286436495 : Int) * (129286436495 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16714982661575667885025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082P03AtanDown * q11EdgeS002G038082P03AtanDown) = N3.frac (16714982661575667885025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P03AtanDown ^ 2) = (q11EdgeS002G038082P03AtanDown * q11EdgeS002G038082P03AtanDown) := pow_two q11EdgeS002G038082P03AtanDown
  have hBridge8 : (q11EdgeS002G038082P03AtanDown ^ 2) = N3.frac (16714982661575667885025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P03AtanDown ^ 2)) = N3.frac (-16714982661575667885025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16714982661575667885025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P03AtanH2 = N3.frac (1212461241034557053418948466130696280462041974323714757598105903761660529893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_df80cf14c6ac7222
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082P03AtanH3 = N3.frac (143150311299640920369890758162957016772397477635199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_334b7c499430980b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-16714982661575667885025 : Int) * (143150311299640920369890758162957016772397477635199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2392754971372657396455340376829250201280873242217836076033438746824994975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082P03AtanDown ^ 2)) * q11EdgeS002G038082P03AtanH3) = N3.frac (-2392754971372657396455340376829250201280873242217836076033438746824994975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2392754971372657396455340376829250201280873242217836076033438746824994975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1212461241034557053418948466130696280462041974323714757598105903761660529893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G038082P03AtanDown ^ 2)) * q11EdgeS002G038082P03AtanH3)) = N3.frac (1212461241034557053418948466130696280462041974323714757598105903761660529893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1212461241034557053418948466130696280462041974323714757598105903761660529893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1212461241034557053418948466130696280462041974323714757598105903761660529893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G038082P03AtanDown ^ 2)) * q11EdgeS002G038082P03AtanH3)) = q11EdgeS002G038082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082P03AtanDown ^ 2) 2 3 q11EdgeS002G038082P03AtanH3 q11EdgeS002G038082P03AtanH2 q11EdgeS002G038082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7ca35f48a4e01259 : q11EdgeS002G038082P03AtanH1 = N3.frac (489359751573385201463647189208745235253917314575890926396263838123527602133669165356464537262438591) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G038082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P03AtanH1_exact : hsum (-q11EdgeS002G038082P03AtanDown ^ 2) 1 5 = q11EdgeS002G038082P03AtanH1 := by
  have hBridge1 : q11EdgeS002G038082P03AtanDown = N3.frac (129286436495) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (129286436495 : Int) * (129286436495 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16714982661575667885025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082P03AtanDown * q11EdgeS002G038082P03AtanDown) = N3.frac (16714982661575667885025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P03AtanDown ^ 2) = (q11EdgeS002G038082P03AtanDown * q11EdgeS002G038082P03AtanDown) := pow_two q11EdgeS002G038082P03AtanDown
  have hBridge8 : (q11EdgeS002G038082P03AtanDown ^ 2) = N3.frac (16714982661575667885025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P03AtanDown ^ 2)) = N3.frac (-16714982661575667885025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16714982661575667885025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P03AtanH1 = N3.frac (489359751573385201463647189208745235253917314575890926396263838123527602133669165356464537262438591) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7ca35f48a4e01259
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082P03AtanH2 = N3.frac (1212461241034557053418948466130696280462041974323714757598105903761660529893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_df80cf14c6ac7222
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-16714982661575667885025 : Int) * (1212461241034557053418948466130696280462041974323714757598105903761660529893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-4053253724345027569602824916421303219307430088495863461502773283405154521658801698839704819910465 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082P03AtanDown ^ 2)) * q11EdgeS002G038082P03AtanH2) = N3.frac (-4053253724345027569602824916421303219307430088495863461502773283405154521658801698839704819910465) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-4053253724345027569602824916421303219307430088495863461502773283405154521658801698839704819910465 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (489359751573385201463647189208745235253917314575890926396263838123527602133669165356464537262438591 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G038082P03AtanDown ^ 2)) * q11EdgeS002G038082P03AtanH2)) = N3.frac (489359751573385201463647189208745235253917314575890926396263838123527602133669165356464537262438591) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (489359751573385201463647189208745235253917314575890926396263838123527602133669165356464537262438591 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (489359751573385201463647189208745235253917314575890926396263838123527602133669165356464537262438591 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G038082P03AtanDown ^ 2)) * q11EdgeS002G038082P03AtanH2)) = q11EdgeS002G038082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082P03AtanDown ^ 2) 1 4 q11EdgeS002G038082P03AtanH2 q11EdgeS002G038082P03AtanH1 q11EdgeS002G038082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2eaa3e7117fd2f59 : q11EdgeS002G038082P03AtanH0 = N3.frac (1781319525751405542826808521533635454681815936212375526338978026078799102263097301075688084192768654789561344199059101909793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G038082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P03AtanH0_exact : hsum (-q11EdgeS002G038082P03AtanDown ^ 2) 0 6 = q11EdgeS002G038082P03AtanH0 := by
  have hBridge1 : q11EdgeS002G038082P03AtanDown = N3.frac (129286436495) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (129286436495 : Int) * (129286436495 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16714982661575667885025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082P03AtanDown * q11EdgeS002G038082P03AtanDown) = N3.frac (16714982661575667885025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082P03AtanDown ^ 2) = (q11EdgeS002G038082P03AtanDown * q11EdgeS002G038082P03AtanDown) := pow_two q11EdgeS002G038082P03AtanDown
  have hBridge8 : (q11EdgeS002G038082P03AtanDown ^ 2) = N3.frac (16714982661575667885025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082P03AtanDown ^ 2)) = N3.frac (-16714982661575667885025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16714982661575667885025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082P03AtanH0 = N3.frac (1781319525751405542826808521533635454681815936212375526338978026078799102263097301075688084192768654789561344199059101909793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2eaa3e7117fd2f59
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082P03AtanH1 = N3.frac (489359751573385201463647189208745235253917314575890926396263838123527602133669165356464537262438591) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7ca35f48a4e01259
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-16714982661575667885025 : Int) * (489359751573385201463647189208745235253917314575890926396263838123527602133669165356464537262438591 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-8179639762822109804743464664451774228670178218276368052668908003869699794573646802656145630366862395519553978054910999775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082P03AtanDown ^ 2)) * q11EdgeS002G038082P03AtanH1) = N3.frac (-8179639762822109804743464664451774228670178218276368052668908003869699794573646802656145630366862395519553978054910999775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-8179639762822109804743464664451774228670178218276368052668908003869699794573646802656145630366862395519553978054910999775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1781319525751405542826808521533635454681815936212375526338978026078799102263097301075688084192768654789561344199059101909793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G038082P03AtanDown ^ 2)) * q11EdgeS002G038082P03AtanH1)) = N3.frac (1781319525751405542826808521533635454681815936212375526338978026078799102263097301075688084192768654789561344199059101909793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1781319525751405542826808521533635454681815936212375526338978026078799102263097301075688084192768654789561344199059101909793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1781319525751405542826808521533635454681815936212375526338978026078799102263097301075688084192768654789561344199059101909793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G038082P03AtanDown ^ 2)) * q11EdgeS002G038082P03AtanH1)) = q11EdgeS002G038082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082P03AtanDown ^ 2) 0 5 q11EdgeS002G038082P03AtanH1 q11EdgeS002G038082P03AtanH0 q11EdgeS002G038082P03AtanH1_exact hBridge33
theorem q11EdgeS002G038082P03AtanP0_exact : (q11EdgeS002G038082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G038082P03AtanP0 := by
  have hBridge1 : q11EdgeS002G038082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G038082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ddac4f822bc456f3 : q11EdgeS002G038082P03AtanP1 = N3.frac (16714982661575667885025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G038082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P03AtanP1_exact : (q11EdgeS002G038082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G038082P03AtanP1 := by
  have hBridge1 : q11EdgeS002G038082P03AtanP1 = N3.frac (16714982661575667885025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ddac4f822bc456f3
  have hBridge2 : q11EdgeS002G038082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G038082P03AtanDown = N3.frac (129286436495) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (129286436495 : Int) * (129286436495 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16714982661575667885025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082P03AtanDown * q11EdgeS002G038082P03AtanDown) = N3.frac (16714982661575667885025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P03AtanDown ^ 2) = (q11EdgeS002G038082P03AtanDown * q11EdgeS002G038082P03AtanDown) := pow_two q11EdgeS002G038082P03AtanDown
  have hBridge10 : (q11EdgeS002G038082P03AtanDown ^ 2) = N3.frac (16714982661575667885025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (16714982661575667885025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16714982661575667885025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P03AtanP0 * (q11EdgeS002G038082P03AtanDown ^ 2)) = N3.frac (16714982661575667885025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16714982661575667885025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (16714982661575667885025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082P03AtanP0 * (q11EdgeS002G038082P03AtanDown ^ 2)) = q11EdgeS002G038082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P03AtanDown ^ 2) 0 q11EdgeS002G038082P03AtanP0 q11EdgeS002G038082P03AtanP1 q11EdgeS002G038082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8e380b44fc20d711 : q11EdgeS002G038082P03AtanP2 = N3.frac (279390645376775198354706226616899156619250625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G038082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P03AtanP2_exact : (q11EdgeS002G038082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G038082P03AtanP2 := by
  have hBridge1 : q11EdgeS002G038082P03AtanP2 = N3.frac (279390645376775198354706226616899156619250625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8e380b44fc20d711
  have hBridge2 : q11EdgeS002G038082P03AtanP1 = N3.frac (16714982661575667885025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ddac4f822bc456f3
  have hBridge3 : q11EdgeS002G038082P03AtanDown = N3.frac (129286436495) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (129286436495 : Int) * (129286436495 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16714982661575667885025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082P03AtanDown * q11EdgeS002G038082P03AtanDown) = N3.frac (16714982661575667885025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P03AtanDown ^ 2) = (q11EdgeS002G038082P03AtanDown * q11EdgeS002G038082P03AtanDown) := pow_two q11EdgeS002G038082P03AtanDown
  have hBridge10 : (q11EdgeS002G038082P03AtanDown ^ 2) = N3.frac (16714982661575667885025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16714982661575667885025 : Int) * (16714982661575667885025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (279390645376775198354706226616899156619250625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P03AtanP1 * (q11EdgeS002G038082P03AtanDown ^ 2)) = N3.frac (279390645376775198354706226616899156619250625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (279390645376775198354706226616899156619250625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (279390645376775198354706226616899156619250625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082P03AtanP1 * (q11EdgeS002G038082P03AtanDown ^ 2)) = q11EdgeS002G038082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P03AtanDown ^ 2) 1 q11EdgeS002G038082P03AtanP1 q11EdgeS002G038082P03AtanP2 q11EdgeS002G038082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_24f7e04488507617 : q11EdgeS002G038082P03AtanP3 = N3.frac (4670009793279233474513568278341934685708046274103123361494159390625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G038082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P03AtanP3_exact : (q11EdgeS002G038082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G038082P03AtanP3 := by
  have hBridge1 : q11EdgeS002G038082P03AtanP3 = N3.frac (4670009793279233474513568278341934685708046274103123361494159390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_24f7e04488507617
  have hBridge2 : q11EdgeS002G038082P03AtanP2 = N3.frac (279390645376775198354706226616899156619250625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8e380b44fc20d711
  have hBridge3 : q11EdgeS002G038082P03AtanDown = N3.frac (129286436495) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (129286436495 : Int) * (129286436495 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16714982661575667885025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082P03AtanDown * q11EdgeS002G038082P03AtanDown) = N3.frac (16714982661575667885025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P03AtanDown ^ 2) = (q11EdgeS002G038082P03AtanDown * q11EdgeS002G038082P03AtanDown) := pow_two q11EdgeS002G038082P03AtanDown
  have hBridge10 : (q11EdgeS002G038082P03AtanDown ^ 2) = N3.frac (16714982661575667885025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (279390645376775198354706226616899156619250625 : Int) * (16714982661575667885025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4670009793279233474513568278341934685708046274103123361494159390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P03AtanP2 * (q11EdgeS002G038082P03AtanDown ^ 2)) = N3.frac (4670009793279233474513568278341934685708046274103123361494159390625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4670009793279233474513568278341934685708046274103123361494159390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4670009793279233474513568278341934685708046274103123361494159390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082P03AtanP2 * (q11EdgeS002G038082P03AtanDown ^ 2)) = q11EdgeS002G038082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P03AtanDown ^ 2) 2 q11EdgeS002G038082P03AtanP2 q11EdgeS002G038082P03AtanP3 q11EdgeS002G038082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2dc5c39ef6d4b54f : q11EdgeS002G038082P03AtanP4 = N3.frac (78059132724050956518608172975251468192263510034107599406556685721325212213416336562890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G038082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P03AtanP4_exact : (q11EdgeS002G038082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G038082P03AtanP4 := by
  have hBridge1 : q11EdgeS002G038082P03AtanP4 = N3.frac (78059132724050956518608172975251468192263510034107599406556685721325212213416336562890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2dc5c39ef6d4b54f
  have hBridge2 : q11EdgeS002G038082P03AtanP3 = N3.frac (4670009793279233474513568278341934685708046274103123361494159390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_24f7e04488507617
  have hBridge3 : q11EdgeS002G038082P03AtanDown = N3.frac (129286436495) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (129286436495 : Int) * (129286436495 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16714982661575667885025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082P03AtanDown * q11EdgeS002G038082P03AtanDown) = N3.frac (16714982661575667885025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P03AtanDown ^ 2) = (q11EdgeS002G038082P03AtanDown * q11EdgeS002G038082P03AtanDown) := pow_two q11EdgeS002G038082P03AtanDown
  have hBridge10 : (q11EdgeS002G038082P03AtanDown ^ 2) = N3.frac (16714982661575667885025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4670009793279233474513568278341934685708046274103123361494159390625 : Int) * (16714982661575667885025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (78059132724050956518608172975251468192263510034107599406556685721325212213416336562890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P03AtanP3 * (q11EdgeS002G038082P03AtanDown ^ 2)) = N3.frac (78059132724050956518608172975251468192263510034107599406556685721325212213416336562890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (78059132724050956518608172975251468192263510034107599406556685721325212213416336562890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (78059132724050956518608172975251468192263510034107599406556685721325212213416336562890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082P03AtanP3 * (q11EdgeS002G038082P03AtanDown ^ 2)) = q11EdgeS002G038082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P03AtanDown ^ 2) 3 q11EdgeS002G038082P03AtanP3 q11EdgeS002G038082P03AtanP4 q11EdgeS002G038082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5b9336e39379f864 : q11EdgeS002G038082P03AtanP5 = N3.frac (1304757050060145571731140716223612476941819958924874437577746478909229632476368398677963814313395948994150390625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G038082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P03AtanP5_exact : (q11EdgeS002G038082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G038082P03AtanP5 := by
  have hBridge1 : q11EdgeS002G038082P03AtanP5 = N3.frac (1304757050060145571731140716223612476941819958924874437577746478909229632476368398677963814313395948994150390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5b9336e39379f864
  have hBridge2 : q11EdgeS002G038082P03AtanP4 = N3.frac (78059132724050956518608172975251468192263510034107599406556685721325212213416336562890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2dc5c39ef6d4b54f
  have hBridge3 : q11EdgeS002G038082P03AtanDown = N3.frac (129286436495) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (129286436495 : Int) * (129286436495 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16714982661575667885025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082P03AtanDown * q11EdgeS002G038082P03AtanDown) = N3.frac (16714982661575667885025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P03AtanDown ^ 2) = (q11EdgeS002G038082P03AtanDown * q11EdgeS002G038082P03AtanDown) := pow_two q11EdgeS002G038082P03AtanDown
  have hBridge10 : (q11EdgeS002G038082P03AtanDown ^ 2) = N3.frac (16714982661575667885025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (78059132724050956518608172975251468192263510034107599406556685721325212213416336562890625 : Int) * (16714982661575667885025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1304757050060145571731140716223612476941819958924874437577746478909229632476368398677963814313395948994150390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P03AtanP4 * (q11EdgeS002G038082P03AtanDown ^ 2)) = N3.frac (1304757050060145571731140716223612476941819958924874437577746478909229632476368398677963814313395948994150390625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1304757050060145571731140716223612476941819958924874437577746478909229632476368398677963814313395948994150390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1304757050060145571731140716223612476941819958924874437577746478909229632476368398677963814313395948994150390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082P03AtanP4 * (q11EdgeS002G038082P03AtanDown ^ 2)) = q11EdgeS002G038082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P03AtanDown ^ 2) 4 q11EdgeS002G038082P03AtanP4 q11EdgeS002G038082P03AtanP5 q11EdgeS002G038082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_543ed36c929cf269 : q11EdgeS002G038082P03AtanP6 = N3.frac (21808991469323948970101530875750889154904893618779307501442774074765643199229217267630229528393526342524138638206117284592871337890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G038082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P03AtanP6_exact : (q11EdgeS002G038082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G038082P03AtanP6 := by
  have hBridge1 : q11EdgeS002G038082P03AtanP6 = N3.frac (21808991469323948970101530875750889154904893618779307501442774074765643199229217267630229528393526342524138638206117284592871337890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_543ed36c929cf269
  have hBridge2 : q11EdgeS002G038082P03AtanP5 = N3.frac (1304757050060145571731140716223612476941819958924874437577746478909229632476368398677963814313395948994150390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5b9336e39379f864
  have hBridge3 : q11EdgeS002G038082P03AtanDown = N3.frac (129286436495) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (129286436495 : Int) * (129286436495 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16714982661575667885025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082P03AtanDown * q11EdgeS002G038082P03AtanDown) = N3.frac (16714982661575667885025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082P03AtanDown ^ 2) = (q11EdgeS002G038082P03AtanDown * q11EdgeS002G038082P03AtanDown) := pow_two q11EdgeS002G038082P03AtanDown
  have hBridge10 : (q11EdgeS002G038082P03AtanDown ^ 2) = N3.frac (16714982661575667885025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1304757050060145571731140716223612476941819958924874437577746478909229632476368398677963814313395948994150390625 : Int) * (16714982661575667885025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (21808991469323948970101530875750889154904893618779307501442774074765643199229217267630229528393526342524138638206117284592871337890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082P03AtanP5 * (q11EdgeS002G038082P03AtanDown ^ 2)) = N3.frac (21808991469323948970101530875750889154904893618779307501442774074765643199229217267630229528393526342524138638206117284592871337890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21808991469323948970101530875750889154904893618779307501442774074765643199229217267630229528393526342524138638206117284592871337890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (21808991469323948970101530875750889154904893618779307501442774074765643199229217267630229528393526342524138638206117284592871337890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082P03AtanP5 * (q11EdgeS002G038082P03AtanDown ^ 2)) = q11EdgeS002G038082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082P03AtanDown ^ 2) 5 q11EdgeS002G038082P03AtanP5 q11EdgeS002G038082P03AtanP6 q11EdgeS002G038082P03AtanP5_exact hBridge19
def q11EdgeS002G038082P03AtanSeries : QI := ⟨((3619410142389149290496406794879780437217346678508861371274137059054661842821082400366927380495282080826929684776954684336954050068872514210433179503966529767205 : Rat) / (9009 * 2 ^ 520)), ((3619410142421181098198001152884477680644777601763055730446205915919437614517520609868072826855016884370872667836926238501348275529304167832915967805468144056539 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS002G038082P03AtanShifted : QI := ⟨((3619410142389149290496406794879780437217346678508861371274137059054661842821082400366927380495282080826929684776954684336954050068872514210433179503966529767205 : Rat) / (9009 * 2 ^ 520)), ((3619410142421181098198001152884477680644777601763055730446205915919437614517520609868072826855016884370872667836926238501348275529304167832915967805468144056539 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS002G038082P03AtanPositive : QI := ⟨((4287100746355362602185122485254354326639337185176840964725615746119183997689746363668763194425172545869265996089756333746648096478510276366642238789274992302308910978899905557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4287100746358417393431174918583458645328026491817609496325425365394491974200702652269746989849424914031218332645882848599064171387124080349150313385320031708093775266484843499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G038082P03AtanValue : QI := ⟨((1598413346357 : Rat) / 1099511627776), ((1598413346359 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_49e6edf2ce1b5b8e : q11EdgeS002G038082P03AtanSeries.lo = N3.frac (3619410142389149290496406794879780437217346678508861371274137059054661842821082400366927380495282080826929684776954684336954050068872514210433179503966529767205) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_45c381b86f8e2537 : q11EdgeS002G038082P03AtanSeries.hi = N3.frac (3619410142421181098198001152884477680644777601763055730446205915919437614517520609868072826855016884370872667836926238501348275529304167832915967805468144056539) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P03AtanSeries_exact : atser q11EdgeS002G038082P03AtanRatio = q11EdgeS002G038082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G038082P03AtanRatio q11EdgeS002G038082P03AtanDown q11EdgeS002G038082P03AtanUp q11EdgeS002G038082P03AtanH0 q11EdgeS002G038082P03AtanP6 q11EdgeS002G038082P03AtanSeries
    q11EdgeS002G038082P03AtanDown_exact q11EdgeS002G038082P03AtanUp_exact q11EdgeS002G038082P03AtanH0_exact q11EdgeS002G038082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P03AtanDown = N3.frac (129286436495) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G038082P03AtanUp = N3.frac (8080402281) (68719476736) := rfl
  have hBridge6 : q11EdgeS002G038082P03AtanH0 = N3.frac (1781319525751405542826808521533635454681815936212375526338978026078799102263097301075688084192768654789561344199059101909793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2eaa3e7117fd2f59
  have hBridge7 : q11EdgeS002G038082P03AtanP6 = N3.frac (21808991469323948970101530875750889154904893618779307501442774074765643199229217267630229528393526342524138638206117284592871337890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_543ed36c929cf269
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (129286436495 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129286436495 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G038082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (129286436495 : Int) * (1781319525751405542826808521533635454681815936212375526338978026078799102263097301075688084192768654789561344199059101909793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (230300453743362609869669182702783200218201046468400259319116482411837114000600939997527842685416598025677200315698491217812185913095535 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G038082P03AtanDown * q11EdgeS002G038082P03AtanH0) = N3.frac (230300453743362609869669182702783200218201046468400259319116482411837114000600939997527842685416598025677200315698491217812185913095535) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (129286436495 : Int) * (21808991469323948970101530875750889154904893618779307501442774074765643199229217267630229528393526342524138638206117284592871337890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2819606790618747469105652225270049066165395746609041678705358331293820711484976831220033089064923442851856668053010963035038102155901976318359375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G038082P03AtanDown * q11EdgeS002G038082P03AtanP6) = N3.frac (2819606790618747469105652225270049066165395746609041678705358331293820711484976831220033089064923442851856668053010963035038102155901976318359375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2819606790618747469105652225270049066165395746609041678705358331293820711484976831220033089064923442851856668053010963035038102155901976318359375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2819606790618747469105652225270049066165395746609041678705358331293820711484976831220033089064923442851856668053010963035038102155901976318359375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G038082P03AtanDown * q11EdgeS002G038082P03AtanP6) / (13 : Rat)) = N3.frac (2819606790618747469105652225270049066165395746609041678705358331293820711484976831220033089064923442851856668053010963035038102155901976318359375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((230300453743362609869669182702783200218201046468400259319116482411837114000600939997527842685416598025677200315698491217812185913095535 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2819606790618747469105652225270049066165395746609041678705358331293820711484976831220033089064923442851856668053010963035038102155901976318359375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3619410142389149290496406794879780437217346678508861371274137059054661842821082400366927380495282080826929684776954684336954050068872514210433179503966529767205 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G038082P03AtanDown * q11EdgeS002G038082P03AtanH0) - ((q11EdgeS002G038082P03AtanDown * q11EdgeS002G038082P03AtanP6) / (13 : Rat))) = N3.frac (3619410142389149290496406794879780437217346678508861371274137059054661842821082400366927380495282080826929684776954684336954050068872514210433179503966529767205) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((230300453743362609869669182702783200218201046468400259319116482411837114000600939997527842685416598025677200315698491217812185913095535 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2819606790618747469105652225270049066165395746609041678705358331293820711484976831220033089064923442851856668053010963035038102155901976318359375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3619410142393057265508204378871960871201570966514566609778937190821347469468255635873045558383353046688373668668747357678875523263639077020021259643143775860955 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G038082P03AtanDown * q11EdgeS002G038082P03AtanH0) + ((q11EdgeS002G038082P03AtanDown * q11EdgeS002G038082P03AtanP6) / (13 : Rat))) = N3.frac (3619410142393057265508204378871960871201570966514566609778937190821347469468255635873045558383353046688373668668747357678875523263639077020021259643143775860955) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((8080402281 : Int) * 1099511627776 - (129286436495 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G038082P03AtanUp - q11EdgeS002G038082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((3619410142393057265508204378871960871201570966514566609778937190821347469468255635873045558383353046688373668668747357678875523263639077020021259643143775860955 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3619410142421181098198001152884477680644777601763055730446205915919437614517520609868072826855016884370872667836926238501348275529304167832915967805468144056539 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G038082P03AtanDown * q11EdgeS002G038082P03AtanH0) + ((q11EdgeS002G038082P03AtanDown * q11EdgeS002G038082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G038082P03AtanUp - q11EdgeS002G038082P03AtanDown)) = N3.frac (3619410142421181098198001152884477680644777601763055730446205915919437614517520609868072826855016884370872667836926238501348275529304167832915967805468144056539) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G038082P03AtanSeries.lo = N3.frac (3619410142389149290496406794879780437217346678508861371274137059054661842821082400366927380495282080826929684776954684336954050068872514210433179503966529767205) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_49e6edf2ce1b5b8e
  have hBridge52 : q11EdgeS002G038082P03AtanSeries.hi = N3.frac (3619410142421181098198001152884477680644777601763055730446205915919437614517520609868072826855016884370872667836926238501348275529304167832915967805468144056539) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45c381b86f8e2537
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (3619410142389149290496406794879780437217346678508861371274137059054661842821082400366927380495282080826929684776954684336954050068872514210433179503966529767205 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3619410142389149290496406794879780437217346678508861371274137059054661842821082400366927380495282080826929684776954684336954050068872514210433179503966529767205 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G038082P03AtanDown * q11EdgeS002G038082P03AtanH0) - ((q11EdgeS002G038082P03AtanDown * q11EdgeS002G038082P03AtanP6) / (13 : Rat))) = q11EdgeS002G038082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (3619410142421181098198001152884477680644777601763055730446205915919437614517520609868072826855016884370872667836926238501348275529304167832915967805468144056539 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3619410142421181098198001152884477680644777601763055730446205915919437614517520609868072826855016884370872667836926238501348275529304167832915967805468144056539 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G038082P03AtanDown * q11EdgeS002G038082P03AtanH0) + ((q11EdgeS002G038082P03AtanDown * q11EdgeS002G038082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G038082P03AtanUp - q11EdgeS002G038082P03AtanDown)) = q11EdgeS002G038082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8f9c3708437409a9 : q11EdgeS002G038082P03AtanShifted.lo = N3.frac (3619410142389149290496406794879780437217346678508861371274137059054661842821082400366927380495282080826929684776954684336954050068872514210433179503966529767205) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_20e57fc385a3a195 : q11EdgeS002G038082P03AtanShifted.hi = N3.frac (3619410142421181098198001152884477680644777601763055730446205915919437614517520609868072826855016884370872667836926238501348275529304167832915967805468144056539) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P03AtanShifted_exact : atanS q11EdgeS002G038082P03AtanReduced = q11EdgeS002G038082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G038082P03AtanReduced q11EdgeS002G038082P03AtanRatio q11EdgeS002G038082P03AtanIndex q11EdgeS002G038082P03AtanSeries q11EdgeS002G038082P03AtanShifted
    q11EdgeS002G038082P03AtanIndex_exact q11EdgeS002G038082P03AtanRatio_exact q11EdgeS002G038082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P03AtanSeries.lo = N3.frac (3619410142389149290496406794879780437217346678508861371274137059054661842821082400366927380495282080826929684776954684336954050068872514210433179503966529767205) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_49e6edf2ce1b5b8e
  have hBridge5 : q11EdgeS002G038082P03AtanSeries.hi = N3.frac (3619410142421181098198001152884477680644777601763055730446205915919437614517520609868072826855016884370872667836926238501348275529304167832915967805468144056539) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45c381b86f8e2537
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (3619410142389149290496406794879780437217346678508861371274137059054661842821082400366927380495282080826929684776954684336954050068872514210433179503966529767205 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3619410142389149290496406794879780437217346678508861371274137059054661842821082400366927380495282080826929684776954684336954050068872514210433179503966529767205 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G038082P03AtanSeries.lo) = N3.frac (3619410142389149290496406794879780437217346678508861371274137059054661842821082400366927380495282080826929684776954684336954050068872514210433179503966529767205) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (3619410142421181098198001152884477680644777601763055730446205915919437614517520609868072826855016884370872667836926238501348275529304167832915967805468144056539 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3619410142421181098198001152884477680644777601763055730446205915919437614517520609868072826855016884370872667836926238501348275529304167832915967805468144056539 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G038082P03AtanSeries.hi) = N3.frac (3619410142421181098198001152884477680644777601763055730446205915919437614517520609868072826855016884370872667836926238501348275529304167832915967805468144056539) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G038082P03AtanShifted.lo = N3.frac (3619410142389149290496406794879780437217346678508861371274137059054661842821082400366927380495282080826929684776954684336954050068872514210433179503966529767205) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f9c3708437409a9
  have hBridge17 : q11EdgeS002G038082P03AtanShifted.hi = N3.frac (3619410142421181098198001152884477680644777601763055730446205915919437614517520609868072826855016884370872667836926238501348275529304167832915967805468144056539) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_20e57fc385a3a195
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (3619410142389149290496406794879780437217346678508861371274137059054661842821082400366927380495282080826929684776954684336954050068872514210433179503966529767205 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3619410142389149290496406794879780437217346678508861371274137059054661842821082400366927380495282080826929684776954684336954050068872514210433179503966529767205 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G038082P03AtanSeries.lo) = q11EdgeS002G038082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (3619410142421181098198001152884477680644777601763055730446205915919437614517520609868072826855016884370872667836926238501348275529304167832915967805468144056539 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3619410142421181098198001152884477680644777601763055730446205915919437614517520609868072826855016884370872667836926238501348275529304167832915967805468144056539 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G038082P03AtanSeries.hi) = q11EdgeS002G038082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G038082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_db81d7b045f2d75f : q11EdgeS002G038082P03AtanPositive.lo = N3.frac (4287100746355362602185122485254354326639337185176840964725615746119183997689746363668763194425172545869265996089756333746648096478510276366642238789274992302308910978899905557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_531ff6d1a8d63cb6 : q11EdgeS002G038082P03AtanPositive.hi = N3.frac (4287100746358417393431174918583458645328026491817609496325425365394491974200702652269746989849424914031218332645882848599064171387124080349150313385320031708093775266484843499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082P03AtanPositive_exact : atanP q11EdgeS002G038082P03AtanMagnitude = q11EdgeS002G038082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G038082P03AtanMagnitude q11EdgeS002G038082P03AtanReduced q11EdgeS002G038082P03AtanShifted q11EdgeS002G038082P03AtanPositive
    q11EdgeS002G038082P03AtanReduced_exact q11EdgeS002G038082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P03AtanMagnitude = N3.frac (554675274405101695671) (65221674631250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (65221674631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65221674631249999999 rfl
  have hInt7 : (1 : Int) * 65221674631250000000 < (554675274405101695671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 489453599773851695670 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G038082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G038082P03AtanShifted.lo = N3.frac (3619410142389149290496406794879780437217346678508861371274137059054661842821082400366927380495282080826929684776954684336954050068872514210433179503966529767205) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f9c3708437409a9
  have hBridge24 : q11EdgeS002G038082P03AtanShifted.hi = N3.frac (3619410142421181098198001152884477680644777601763055730446205915919437614517520609868072826855016884370872667836926238501348275529304167832915967805468144056539) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_20e57fc385a3a195
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (3619410142421181098198001152884477680644777601763055730446205915919437614517520609868072826855016884370872667836926238501348275529304167832915967805468144056539 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4287100746355362602185122485254354326639337185176840964725615746119183997689746363668763194425172545869265996089756333746648096478510276366642238789274992302308910978899905557 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G038082P03AtanShifted.hi) = N3.frac (4287100746355362602185122485254354326639337185176840964725615746119183997689746363668763194425172545869265996089756333746648096478510276366642238789274992302308910978899905557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (3619410142389149290496406794879780437217346678508861371274137059054661842821082400366927380495282080826929684776954684336954050068872514210433179503966529767205 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4287100746358417393431174918583458645328026491817609496325425365394491974200702652269746989849424914031218332645882848599064171387124080349150313385320031708093775266484843499 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G038082P03AtanShifted.lo) = N3.frac (4287100746358417393431174918583458645328026491817609496325425365394491974200702652269746989849424914031218332645882848599064171387124080349150313385320031708093775266484843499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G038082P03AtanPositive.lo = N3.frac (4287100746355362602185122485254354326639337185176840964725615746119183997689746363668763194425172545869265996089756333746648096478510276366642238789274992302308910978899905557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db81d7b045f2d75f
  have hBridge46 : q11EdgeS002G038082P03AtanPositive.hi = N3.frac (4287100746358417393431174918583458645328026491817609496325425365394491974200702652269746989849424914031218332645882848599064171387124080349150313385320031708093775266484843499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_531ff6d1a8d63cb6
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4287100746355362602185122485254354326639337185176840964725615746119183997689746363668763194425172545869265996089756333746648096478510276366642238789274992302308910978899905557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4287100746355362602185122485254354326639337185176840964725615746119183997689746363668763194425172545869265996089756333746648096478510276366642238789274992302308910978899905557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G038082P03AtanShifted.hi) = q11EdgeS002G038082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4287100746358417393431174918583458645328026491817609496325425365394491974200702652269746989849424914031218332645882848599064171387124080349150313385320031708093775266484843499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4287100746358417393431174918583458645328026491817609496325425365394491974200702652269746989849424914031218332645882848599064171387124080349150313385320031708093775266484843499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G038082P03AtanShifted.lo) = q11EdgeS002G038082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G038082P03AtanValue_exact : atanI q11EdgeS002G038082P03AtanArgument = q11EdgeS002G038082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G038082P03AtanArgument q11EdgeS002G038082P03AtanMagnitude q11EdgeS002G038082P03AtanPositive q11EdgeS002G038082P03AtanValue
    q11EdgeS002G038082P03AtanMagnitude_exact q11EdgeS002G038082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P03AtanArgument = N3.frac (554675274405101695671) (65221674631250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (65221674631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65221674631249999999 rfl
  have hInt7 : (0 : Int) * 65221674631250000000 ≤ (554675274405101695671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 554675274405101695671 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G038082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G038082P03AtanPositive.lo = N3.frac (4287100746355362602185122485254354326639337185176840964725615746119183997689746363668763194425172545869265996089756333746648096478510276366642238789274992302308910978899905557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db81d7b045f2d75f
  have hBridge10 : q11EdgeS002G038082P03AtanPositive.hi = N3.frac (4287100746358417393431174918583458645328026491817609496325425365394491974200702652269746989849424914031218332645882848599064171387124080349150313385320031708093775266484843499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_531ff6d1a8d63cb6
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1598413346357 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4287100746355362602185122485254354326639337185176840964725615746119183997689746363668763194425172545869265996089756333746648096478510276366642238789274992302308910978899905557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2176537579055466692150048686120966685986942707186086517150957073398817624805556292953971869556438323362159943605180291368990893824247387161869250343278884800112748749737951232 rfl
  have hInt13 : (4287100746355362602185122485254354326639337185176840964725615746119183997689746363668763194425172545869265996089756333746648096478510276366642238789274992302308910978899905557 : Int) * 1099511627776 < ((1598413346357 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 772460019598167518544833911751017390245030112094110551694540120118989312375415013540366156619968731815073870125338576603212932597940763439874420161989953599887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G038082P03AtanPositive.lo) = N3.frac (1598413346357) 1099511627776 := root129_rdn_cert (1598413346357 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1598413346359 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4287100746358417393431174918583458645328026491817609496325425365394491974200702652269746989849424914031218332645882848599064171387124080349150313385320031708093775266484843499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2586318475864818785384370245761219954271184550849857349402158617159332665675911648377935668951082025138180460648500352595501127952903766721240508702589970105878453218101428223 rfl
  have hInt17 : (4287100746358417393431174918583458645328026491817609496325425365394491974200702652269746989849424914031218332645882848599064171387124080349150313385320031708093775266484843499 : Int) * 1099511627776 ≤ (1598413346359 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 362679122788815425310512352110764121960788268430339719443338576358474271505059658116402357225325030039053353082018515376702698469284383880503161802678868294121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G038082P03AtanPositive.hi) = N3.frac (1598413346359) 1099511627776 := root129_rup_cert (1598413346359 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G038082P03AtanValue.lo = N3.frac (1598413346357) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G038082P03AtanValue.hi = N3.frac (1598413346359) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1598413346357 : Int) * 1099511627776 = (1598413346357 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G038082P03AtanPositive.lo) = q11EdgeS002G038082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1598413346359 : Int) * 1099511627776 = (1598413346359 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G038082P03AtanPositive.hi) = q11EdgeS002G038082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G038082P03 : EV := ⟨⟨((-248411883243 : Rat) / 549755813888), ((-496823766479 : Rat) / 1099511627776)⟩, ⟨((1258659534001 : Rat) / 2199023255552), ((157332441751 : Rat) / 274877906944)⟩, ⟨((1598413346357 : Rat) / 1099511627776), ((1598413346359 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G038082P03AtU_exact : edge q11EdgeS002G038082P03U q11EdgeS002G038082Y = q11EdgeS002G038082P03 := by
  refine q11Edge082_exact q11EdgeS002G038082P03U q11EdgeS002G038082Y q11EdgeS002G038082P03LogArgument q11EdgeS002G038082P03AtanArgument q11EdgeS002G038082P03LogValue q11EdgeS002G038082P03AtanValue q11EdgeS002G038082P03
    q11EdgeS002G038082P03LogArgument_exact q11EdgeS002G038082P03AtanArgument_exact q11EdgeS002G038082P03LogValue_exact q11EdgeS002G038082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082P03U = N3.frac (554675274405101695671) (315095750251416801250) := rfl
  have hBridge5 : q11EdgeS002G038082Y = N3.frac (52177339705000000) (252076600201133441) := rfl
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
  have hInt17 : 0 < (315095750251416801250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315095750251416801249 rfl
  have hInt18 : (0 : Int) * 315095750251416801250 ≤ (554675274405101695671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 554675274405101695671 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G038082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (252076600201133441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252076600201133440 rfl
  have hInt22 : (0 : Int) * 252076600201133441 ≤ (52177339705000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52177339705000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G038082P03LogValue.lo = N3.frac (1258659534001) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G038082P03LogValue.hi = N3.frac (157332441751) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1258659534001 : Int) * (2199023255552 : Int) = (1258659534001 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P03LogValue.lo) = N3.frac (1258659534001) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (157332441751 : Int) * (274877906944 : Int) = (157332441751 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P03LogValue.hi) = N3.frac (157332441751) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G038082P03AtanValue.lo = N3.frac (1598413346357) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G038082P03AtanValue.hi = N3.frac (1598413346359) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1258659534001 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-940363721551 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P03LogValue.lo) - (1 : Rat)) = N3.frac (-940363721551) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (315095750251416801250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (692902882528470496785245143040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (554675274405101695671 : Int) * (-940363721551 : Int) * (692902882528470496785245143040000 : Int) = (-521596505291903568121802186105721 : Int) * 315095750251416801250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G038082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P03LogValue.lo) - (1 : Rat))) = N3.frac (-521596505291903568121802186105721) (692902882528470496785245143040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4330643015802940604907782144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52177339705000000 : Int) * (1598413346357 : Int) * (4330643015802940604907782144 : Int) = (1303139940029297081323203125 : Int) * 252076600201133441 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G038082Y * q11EdgeS002G038082P03AtanValue.lo) = N3.frac (1303139940029297081323203125) (4330643015802940604907782144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (692902882528470496785245143040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4330643015802940604907782144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (692902882528470496785245143040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-521596505291903568121802186105721 : Int) * 4330643015802940604907782144 + (1303139940029297081323203125 : Int) * 692902882528470496785245143040000) * (692902882528470496785245143040000 : Int) = (-313094114887216035110089686105721 : Int) * 692902882528470496785245143040000 * 4330643015802940604907782144 := rfl
  have hBridge57 : ((q11EdgeS002G038082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082P03AtanValue.lo)) = N3.frac (-313094114887216035110089686105721) (692902882528470496785245143040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((157332441751 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-117545465193 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P03LogValue.hi) - (1 : Rat)) = N3.frac (-117545465193) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (315095750251416801250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (86612860316058812098155642880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (554675274405101695671 : Int) * (-117545465193 : Int) * (86612860316058812098155642880000 : Int) = (-65199563161002605150120809279503 : Int) * 315095750251416801250 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS002G038082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P03LogValue.hi) - (1 : Rat))) = N3.frac (-65199563161002605150120809279503) (86612860316058812098155642880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4330643015802940604907782144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52177339705000000 : Int) * (1598413346359 : Int) * (4330643015802940604907782144 : Int) = (1303139940030927623188984375 : Int) * 252076600201133441 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G038082Y * q11EdgeS002G038082P03AtanValue.hi) = N3.frac (1303139940030927623188984375) (4330643015802940604907782144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (86612860316058812098155642880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4330643015802940604907782144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (86612860316058812098155642880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-65199563161002605150120809279503 : Int) * 4330643015802940604907782144 + (1303139940030927623188984375 : Int) * 86612860316058812098155642880000) * (86612860316058812098155642880000 : Int) = (-39136764360384052686341121779503 : Int) * 86612860316058812098155642880000 * 4330643015802940604907782144 := rfl
  have hBridge77 : ((q11EdgeS002G038082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082P03AtanValue.hi)) = N3.frac (-39136764360384052686341121779503) (86612860316058812098155642880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (692902882528470496785245143040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-496823766486 : Int) * 692902882528470496785245143040000 ≤ (-313094114887216035110089686105721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72257924709568504520441021333504 rfl
  have hInt80 : (-313094114887216035110089686105721 : Int) * 1099511627776 < ((-496823766486 : Int)+1) * 692902882528470496785245143040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 620644957818901992264804121706495 rfl
  have hBridge81 : (rdn ((q11EdgeS002G038082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082P03AtanValue.lo))) = N3.frac (-496823766486) 1099511627776 := root129_rdn_cert (-496823766486 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (86612860316058812098155642880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-496823766479 : Int)-1) * 86612860316058812098155642880000 < (-39136764360384052686341121779503 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58848998129605587520205380124671 rfl
  have hInt84 : (-39136764360384052686341121779503 : Int) * 1099511627776 ≤ (-496823766479 : Int) * 86612860316058812098155642880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27763862186453224577950262755328 rfl
  have hBridge85 : (rup ((q11EdgeS002G038082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082P03AtanValue.hi))) = N3.frac (-496823766479) 1099511627776 := root129_rup_cert (-496823766479 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G038082P03.g.lo = N3.frac (-248411883243) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-496823766486 : Int) * 549755813888 = (-248411883243 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G038082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082P03AtanValue.lo))) = q11EdgeS002G038082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G038082P03.g.hi = N3.frac (-496823766479) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-496823766479 : Int) * 1099511627776 = (-496823766479 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G038082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082P03AtanValue.hi))) = q11EdgeS002G038082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G038082P03.l.lo = N3.frac (1258659534001) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1258659534001 : Int) * 2199023255552 = (1258659534001 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P03LogValue.lo) = q11EdgeS002G038082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G038082P03.l.hi = N3.frac (157332441751) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (157332441751 : Int) * 274877906944 = (157332441751 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082P03LogValue.hi) = q11EdgeS002G038082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G038082P03.a.lo = N3.frac (1598413346357) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1598413346357 : Int) * 1099511627776 = (1598413346357 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G038082P03AtanValue.lo = q11EdgeS002G038082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G038082P03.a.hi = N3.frac (1598413346359) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1598413346359 : Int) * 1099511627776 = (1598413346359 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G038082P03AtanValue.hi = q11EdgeS002G038082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G038082P03_exact : edge (q11EdgeS002G038082X - pinnedEdge 3) q11EdgeS002G038082Y = q11EdgeS002G038082P03 := by
  rw [q11EdgeS002G038082P03U_exact]
  exact q11EdgeS002G038082P03AtU_exact

end Li2Lean.P0.Q11Data
end
