/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G036.Coordinates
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
def q11EdgeS003G036082P03U : Rat := ((34007400065514752631 : Rat) / 20544625495982001250)
def q11EdgeS003G036082P03LogArgument : Rat := ((1260297056842519925662656768551121422161 : Rat) / 422081636770153690859708063955001562500)
def q11EdgeS003G036082P03AtanArgument : Rat := ((34007400065514752631 : Rat) / 10187924107812500000)
theorem q11EdgeS003G036082P03U_exact : q11EdgeS003G036082X - pinnedEdge 3 = q11EdgeS003G036082P03U := by
  have hBridge1 : q11EdgeS003G036082X = N3.frac (187391164002014013649) (82178501983928005000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20544625495982001250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187391164002014013649 : Int) * 32 - (20 : Int) * 82178501983928005000) * (20544625495982001250 : Int) = (34007400065514752631 : Int) * 82178501983928005000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G036082X - pinnedEdge 3) = N3.frac (34007400065514752631) (20544625495982001250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G036082P03U = N3.frac (34007400065514752631) (20544625495982001250) := rfl
  have hInt9 : (20544625495982001250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (20544625495982001250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34007400065514752631 : Int) * 20544625495982001250 = (34007400065514752631 : Int) * 20544625495982001250 := rfl
  have hBridge12 : (q11EdgeS003G036082X - pinnedEdge 3) = q11EdgeS003G036082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G036082P03LogArgument_exact : q11EdgeS003G036082P03U ^ 2 + q11EdgeS003G036082Y ^ 2 = q11EdgeS003G036082P03LogArgument := by
  have hBridge1 : q11EdgeS003G036082P03U = N3.frac (34007400065514752631) (20544625495982001250) := rfl
  have hInt2 : (20544625495982001250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (20544625495982001250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (422081636770153690859708063955001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34007400065514752631 : Int) * (34007400065514752631 : Int) * (422081636770153690859708063955001562500 : Int) = (1156503259215972801539121612301121422161 : Int) * 20544625495982001250 * 20544625495982001250 := rfl
  have hBridge6 : (q11EdgeS003G036082P03U * q11EdgeS003G036082P03U) = N3.frac (1156503259215972801539121612301121422161) (422081636770153690859708063955001562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P03U ^ 2) = (q11EdgeS003G036082P03U * q11EdgeS003G036082P03U) := pow_two q11EdgeS003G036082P03U
  have hBridge8 : (q11EdgeS003G036082P03U ^ 2) = N3.frac (1156503259215972801539121612301121422161) (422081636770153690859708063955001562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082Y = N3.frac (8150339286250000) (16435700396785601) := rfl
  have hInt10 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (270132247532898362150213160931201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8150339286250000 : Int) * (8150339286250000 : Int) * (270132247532898362150213160931201 : Int) = (66428030480990159439062500000000 : Int) * 16435700396785601 * 16435700396785601 := rfl
  have hBridge14 : (q11EdgeS003G036082Y * q11EdgeS003G036082Y) = N3.frac (66428030480990159439062500000000) (270132247532898362150213160931201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G036082Y ^ 2) = (q11EdgeS003G036082Y * q11EdgeS003G036082Y) := pow_two q11EdgeS003G036082Y
  have hBridge16 : (q11EdgeS003G036082Y ^ 2) = N3.frac (66428030480990159439062500000000) (270132247532898362150213160931201) := hBridge15.trans hBridge14
  have hInt17 : (422081636770153690859708063955001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (270132247532898362150213160931201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (422081636770153690859708063955001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1156503259215972801539121612301121422161 : Int) * 270132247532898362150213160931201 + (66428030480990159439062500000000 : Int) * 422081636770153690859708063955001562500) * (422081636770153690859708063955001562500 : Int) = (1260297056842519925662656768551121422161 : Int) * 422081636770153690859708063955001562500 * 270132247532898362150213160931201 := rfl
  have hBridge21 : ((q11EdgeS003G036082P03U ^ 2) + (q11EdgeS003G036082Y ^ 2)) = N3.frac (1260297056842519925662656768551121422161) (422081636770153690859708063955001562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G036082P03LogArgument = N3.frac (1260297056842519925662656768551121422161) (422081636770153690859708063955001562500) := rfl
  have hInt23 : (422081636770153690859708063955001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (422081636770153690859708063955001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1260297056842519925662656768551121422161 : Int) * 422081636770153690859708063955001562500 = (1260297056842519925662656768551121422161 : Int) * 422081636770153690859708063955001562500 := rfl
  have hBridge26 : ((q11EdgeS003G036082P03U ^ 2) + (q11EdgeS003G036082Y ^ 2)) = q11EdgeS003G036082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G036082P03AtanArgument_exact : q11EdgeS003G036082P03U / q11EdgeS003G036082Y = q11EdgeS003G036082P03AtanArgument := by
  have hBridge1 : q11EdgeS003G036082P03U = N3.frac (34007400065514752631) (20544625495982001250) := rfl
  have hBridge2 : q11EdgeS003G036082Y = N3.frac (8150339286250000) (16435700396785601) := rfl
  have hInt3 : (20544625495982001250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10187924107812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8150339286250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34007400065514752631 : Int) * 16435700396785601 * (10187924107812500000 : Int) = (34007400065514752631 : Int) * 20544625495982001250 * (8150339286250000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G036082P03U / q11EdgeS003G036082Y) = N3.frac (34007400065514752631) (10187924107812500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G036082P03AtanArgument = N3.frac (34007400065514752631) (10187924107812500000) := rfl
  have hInt10 : (10187924107812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10187924107812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34007400065514752631 : Int) * 10187924107812500000 = (34007400065514752631 : Int) * 10187924107812500000 := rfl
  have hBridge13 : (q11EdgeS003G036082P03U / q11EdgeS003G036082Y) = q11EdgeS003G036082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G036082P03LogK : Int := 2
def q11EdgeS003G036082P03LogDown : Rat := ((205190055035 : Rat) / 274877906944)
def q11EdgeS003G036082P03LogUp : Rat := ((820760220141 : Rat) / 1099511627776)
def q11EdgeS003G036082P03LogY : Rat := ((-69687851909 : Rat) / 480067961979)
theorem q11EdgeS003G036082P03LogK_exact : logRed q11EdgeS003G036082P03LogArgument = q11EdgeS003G036082P03LogK := by
  have hBridge1 : q11EdgeS003G036082P03LogArgument = N3.frac (1260297056842519925662656768551121422161) (422081636770153690859708063955001562500) := rfl
  have hInt2 : (422081636770153690859708063955001562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-166003829678679319434756591517514292559 : Int) * 1260297056842519925662656768551121422161 + (495672210640509183419971733528578483136 : Int) * 422081636770153690859708063955001562500 = 1 := rfl
  have hBridge4 : q11EdgeS003G036082P03LogArgument.num = (1260297056842519925662656768551121422161 : Int) ∧ q11EdgeS003G036082P03LogArgument.den = (422081636770153690859708063955001562500 : Nat) := N3.canonical hInt2 (-166003829678679319434756591517514292559) (495672210640509183419971733528578483136) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 1260297056842519925662656768551121422161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1260297056842519925662656768551121422161 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1260297056842519925662656768551121422161 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 422081636770153690859708063955001562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (422081636770153690859708063955001562500 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 422081636770153690859708063955001562500 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (422081636770153690859708063955001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (844163273540307381719416127910003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1260297056842519925662656768551121422161 : Int) * 1 * (844163273540307381719416127910003125000 : Int) = (1260297056842519925662656768551121422161 : Int) * 422081636770153690859708063955001562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G036082P03LogArgument / pow2z (1 : Int)) = N3.frac (1260297056842519925662656768551121422161) (844163273540307381719416127910003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (844163273540307381719416127910003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 844163273540307381719416127910003124999 rfl
  have hInt41 : (4 : Int) * 844163273540307381719416127910003125000 < (1260297056842519925662656768551121422161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 404238076366330250110305794013351766482 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G036082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (129 : Int) - 128 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G036082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G036082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1260297056842519925662656768551121422161 : Int) - (Nat.log2 422081636770153690859708063955001562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G036082P03LogArgument (1) he hBridge42
theorem q11EdgeS003G036082P03LogDown_exact : rdn (q11EdgeS003G036082P03LogArgument / pow2z q11EdgeS003G036082P03LogK) = q11EdgeS003G036082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G036082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G036082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G036082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P03LogArgument = N3.frac (1260297056842519925662656768551121422161) (422081636770153690859708063955001562500) := rfl
  have hInt10 : (422081636770153690859708063955001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1688326547080614763438832255820006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1260297056842519925662656768551121422161 : Int) * 1 * (1688326547080614763438832255820006250000 : Int) = (1260297056842519925662656768551121422161 : Int) * 422081636770153690859708063955001562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P03LogArgument / pow2z q11EdgeS003G036082P03LogK) = N3.frac (1260297056842519925662656768551121422161) (1688326547080614763438832255820006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1688326547080614763438832255820006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (820760220140 : Int) * 1688326547080614763438832255820006250000 ≤ (1260297056842519925662656768551121422161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129634788472273335066473984289314543936 rfl
  have hInt18 : (1260297056842519925662656768551121422161 : Int) * 1099511627776 < ((820760220140 : Int)+1) * 1688326547080614763438832255820006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1558691758608341428372358271530691706063 rfl
  have hBridge19 : (rdn (q11EdgeS003G036082P03LogArgument / pow2z q11EdgeS003G036082P03LogK)) = N3.frac (820760220140) 1099511627776 := root129_rdn_cert (820760220140 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G036082P03LogDown = N3.frac (205190055035) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (820760220140 : Int) * 274877906944 = (205190055035 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G036082P03LogArgument / pow2z q11EdgeS003G036082P03LogK)) = q11EdgeS003G036082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G036082P03LogUp_exact : rup (q11EdgeS003G036082P03LogArgument / pow2z q11EdgeS003G036082P03LogK) = q11EdgeS003G036082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G036082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G036082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G036082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P03LogArgument = N3.frac (1260297056842519925662656768551121422161) (422081636770153690859708063955001562500) := rfl
  have hInt10 : (422081636770153690859708063955001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1688326547080614763438832255820006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1260297056842519925662656768551121422161 : Int) * 1 * (1688326547080614763438832255820006250000 : Int) = (1260297056842519925662656768551121422161 : Int) * 422081636770153690859708063955001562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P03LogArgument / pow2z q11EdgeS003G036082P03LogK) = N3.frac (1260297056842519925662656768551121422161) (1688326547080614763438832255820006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1688326547080614763438832255820006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((820760220141 : Int)-1) * 1688326547080614763438832255820006250000 < (1260297056842519925662656768551121422161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129634788472273335066473984289314543935 rfl
  have hInt18 : (1260297056842519925662656768551121422161 : Int) * 1099511627776 ≤ (820760220141 : Int) * 1688326547080614763438832255820006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1558691758608341428372358271530691706064 rfl
  have hBridge19 : (rup (q11EdgeS003G036082P03LogArgument / pow2z q11EdgeS003G036082P03LogK)) = N3.frac (820760220141) 1099511627776 := root129_rup_cert (820760220141 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G036082P03LogUp = N3.frac (820760220141) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (820760220141 : Int) * 1099511627776 = (820760220141 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G036082P03LogArgument / pow2z q11EdgeS003G036082P03LogK)) = q11EdgeS003G036082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G036082P03LogY_exact : logCoordinate q11EdgeS003G036082P03LogDown = q11EdgeS003G036082P03LogY := by
  have hBridge1 : q11EdgeS003G036082P03LogDown = N3.frac (205190055035) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((205190055035 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-69687851909 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G036082P03LogDown - (1 : Rat)) = N3.frac (-69687851909) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((205190055035 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (480067961979 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G036082P03LogDown + (1 : Rat)) = N3.frac (480067961979) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (480067961979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (480067961979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-69687851909 : Int) * 274877906944 * (480067961979 : Int) = (-69687851909 : Int) * 274877906944 * (480067961979 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G036082P03LogDown - (1 : Rat)) / (q11EdgeS003G036082P03LogDown + (1 : Rat))) = N3.frac (-69687851909) (480067961979) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G036082P03LogDown = ((q11EdgeS003G036082P03LogDown - (1 : Rat)) / (q11EdgeS003G036082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G036082P03LogDown = N3.frac (-69687851909) (480067961979) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G036082P03LogY = N3.frac (-69687851909) (480067961979) := rfl
  have hInt23 : (480067961979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (480067961979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-69687851909 : Int) * 480067961979 = (-69687851909 : Int) * 480067961979 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G036082P03LogDown = q11EdgeS003G036082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G036082P03LogH0 : Rat := ((9336904729458914012174635192834936739303659673151689112428219891631005255793047800630069845180747504242085763745572036 : Rat) / 9270949215229675817902498109911926436043525645221984922127547548143192374977031774980450024740977224783503422536181755)
def q11EdgeS003G036082P03LogH1 : Rat := ((13581162794858581833819177464833480119443677143123068630013922459560461356343702943190599966001 : Rat) / 40227102745034695284699151720652984189842044191355718749413174068203078311074055493950456277555)
def q11EdgeS003G036082P03LogH2 : Rat := ((35443675015855048358152363189307522973976876565696095516466414360136736 : Rat) / 174547369173512251497331182094446361333002940571186474297768624349101355)
def q11EdgeS003G036082P03LogH3 : Rat := ((21999898844615444265237398836343504237152784453 : Rat) / 151473916868919652806609918799723173316647026631)
def q11EdgeS003G036082P03LogH4 : Rat := ((31837349378254233580980 : Rat) / 281679747700597387284539)
def q11EdgeS003G036082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G036082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G036082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G036082P03LogP1 : Rat := ((4856396703690714944281 : Rat) / 230465248118670589596441)
def q11EdgeS003G036082P03LogP2 : Rat := ((23584588943618041765715241345339104934606961 : Rat) / 53114230590400397737382698799902930903239866481)
def q11EdgeS003G036082P03LogP3 : Rat := ((114536120003687138960417220875106447403354643345207042215749740041 : Rat) / 12240984331648911143968680302727407158418388040057233262440916512794121)
def q11EdgeS003G036082P03LogP4 : Rat := ((556232835639430379237381730663890610924956420959556330279616161820679881296059549655521 : Rat) / 2821121491210225383602278172617222267859052449783388068140664155432423673763635060614707323361)
def q11EdgeS003G036082P03LogP5 : Rat := ((2701287309483868922602412076550079185416450695630379782888140127595030163106652947561682436052434140259025401 : Rat) / 650170464444678563852902464850966269540714785509074267266087750129522582141246384219408183553263337841959980281758201)
def q11EdgeS003G036082P03LogP6 : Rat := ((13118522785499021180867639114148820729415866291482494494268940995362954388784223101546512604113521392507143916193087771759078681681 : Rat) / 149841697407674139852484887153635796515740642603320163104401170848390272090790633854734361460176965388949001242213831929759932267482532162641)
theorem q11EdgeS003G036082P03LogH6_exact : hsum (q11EdgeS003G036082P03LogY ^ 2) 6 0 = q11EdgeS003G036082P03LogH6 := by
  have hBridge1 : q11EdgeS003G036082P03LogY = N3.frac (-69687851909) (480067961979) := rfl
  have hInt2 : (480067961979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (480067961979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (230465248118670589596441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-69687851909 : Int) * (-69687851909 : Int) * (230465248118670589596441 : Int) = (4856396703690714944281 : Int) * 480067961979 * 480067961979 := rfl
  have hBridge6 : (q11EdgeS003G036082P03LogY * q11EdgeS003G036082P03LogY) = N3.frac (4856396703690714944281) (230465248118670589596441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P03LogY ^ 2) = (q11EdgeS003G036082P03LogY * q11EdgeS003G036082P03LogY) := pow_two q11EdgeS003G036082P03LogY
  have hBridge8 : (q11EdgeS003G036082P03LogY ^ 2) = N3.frac (4856396703690714944281) (230465248118670589596441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G036082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G036082P03LogH5_exact : hsum (q11EdgeS003G036082P03LogY ^ 2) 5 1 = q11EdgeS003G036082P03LogH5 := by
  have hBridge1 : q11EdgeS003G036082P03LogY = N3.frac (-69687851909) (480067961979) := rfl
  have hInt2 : (480067961979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (480067961979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (230465248118670589596441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-69687851909 : Int) * (-69687851909 : Int) * (230465248118670589596441 : Int) = (4856396703690714944281 : Int) * 480067961979 * 480067961979 := rfl
  have hBridge6 : (q11EdgeS003G036082P03LogY * q11EdgeS003G036082P03LogY) = N3.frac (4856396703690714944281) (230465248118670589596441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P03LogY ^ 2) = (q11EdgeS003G036082P03LogY * q11EdgeS003G036082P03LogY) := pow_two q11EdgeS003G036082P03LogY
  have hBridge8 : (q11EdgeS003G036082P03LogY ^ 2) = N3.frac (4856396703690714944281) (230465248118670589596441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (230465248118670589596441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4856396703690714944281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 230465248118670589596441 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G036082P03LogY ^ 2) * q11EdgeS003G036082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G036082P03LogY ^ 2) * q11EdgeS003G036082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G036082P03LogY ^ 2) * q11EdgeS003G036082P03LogH6)) = q11EdgeS003G036082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082P03LogY ^ 2) 5 0 q11EdgeS003G036082P03LogH6 q11EdgeS003G036082P03LogH5 q11EdgeS003G036082P03LogH6_exact hBridge32
theorem q11EdgeS003G036082P03LogH4_exact : hsum (q11EdgeS003G036082P03LogY ^ 2) 4 2 = q11EdgeS003G036082P03LogH4 := by
  have hBridge1 : q11EdgeS003G036082P03LogY = N3.frac (-69687851909) (480067961979) := rfl
  have hInt2 : (480067961979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (480067961979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (230465248118670589596441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-69687851909 : Int) * (-69687851909 : Int) * (230465248118670589596441 : Int) = (4856396703690714944281 : Int) * 480067961979 * 480067961979 := rfl
  have hBridge6 : (q11EdgeS003G036082P03LogY * q11EdgeS003G036082P03LogY) = N3.frac (4856396703690714944281) (230465248118670589596441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P03LogY ^ 2) = (q11EdgeS003G036082P03LogY * q11EdgeS003G036082P03LogY) := pow_two q11EdgeS003G036082P03LogY
  have hBridge8 : (q11EdgeS003G036082P03LogY ^ 2) = N3.frac (4856396703690714944281) (230465248118670589596441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P03LogH4 = N3.frac (31837349378254233580980) (281679747700597387284539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (230465248118670589596441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2535117729305376485560851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4856396703690714944281 : Int) * (1 : Int) * (2535117729305376485560851 : Int) = (4856396703690714944281 : Int) * 230465248118670589596441 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G036082P03LogY ^ 2) * q11EdgeS003G036082P03LogH5) = N3.frac (4856396703690714944281) (2535117729305376485560851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2535117729305376485560851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (281679747700597387284539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2535117729305376485560851 + (4856396703690714944281 : Int) * 9) * (281679747700597387284539 : Int) = (31837349378254233580980 : Int) * 9 * 2535117729305376485560851 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G036082P03LogY ^ 2) * q11EdgeS003G036082P03LogH5)) = N3.frac (31837349378254233580980) (281679747700597387284539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (281679747700597387284539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (281679747700597387284539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31837349378254233580980 : Int) * 281679747700597387284539 = (31837349378254233580980 : Int) * 281679747700597387284539 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G036082P03LogY ^ 2) * q11EdgeS003G036082P03LogH5)) = q11EdgeS003G036082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082P03LogY ^ 2) 4 1 q11EdgeS003G036082P03LogH5 q11EdgeS003G036082P03LogH4 q11EdgeS003G036082P03LogH5_exact hBridge32
theorem q11EdgeS003G036082P03LogH3_exact : hsum (q11EdgeS003G036082P03LogY ^ 2) 3 3 = q11EdgeS003G036082P03LogH3 := by
  have hBridge1 : q11EdgeS003G036082P03LogY = N3.frac (-69687851909) (480067961979) := rfl
  have hInt2 : (480067961979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (480067961979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (230465248118670589596441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-69687851909 : Int) * (-69687851909 : Int) * (230465248118670589596441 : Int) = (4856396703690714944281 : Int) * 480067961979 * 480067961979 := rfl
  have hBridge6 : (q11EdgeS003G036082P03LogY * q11EdgeS003G036082P03LogY) = N3.frac (4856396703690714944281) (230465248118670589596441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P03LogY ^ 2) = (q11EdgeS003G036082P03LogY * q11EdgeS003G036082P03LogY) := pow_two q11EdgeS003G036082P03LogY
  have hBridge8 : (q11EdgeS003G036082P03LogY ^ 2) = N3.frac (4856396703690714944281) (230465248118670589596441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P03LogH3 = N3.frac (21999898844615444265237398836343504237152784453) (151473916868919652806609918799723173316647026631) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082P03LogH4 = N3.frac (31837349378254233580980) (281679747700597387284539) := rfl
  have hInt19 : (230465248118670589596441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (281679747700597387284539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21639130981274236115229988399960453330949575233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4856396703690714944281 : Int) * (31837349378254233580980 : Int) * (21639130981274236115229988399960453330949575233 : Int) = (51538266191601164286772919483292986600458460 : Int) * 230465248118670589596441 * 281679747700597387284539 := rfl
  have hBridge23 : ((q11EdgeS003G036082P03LogY ^ 2) * q11EdgeS003G036082P03LogH4) = N3.frac (51538266191601164286772919483292986600458460) (21639130981274236115229988399960453330949575233) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21639130981274236115229988399960453330949575233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (151473916868919652806609918799723173316647026631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21639130981274236115229988399960453330949575233 + (51538266191601164286772919483292986600458460 : Int) * 7) * (151473916868919652806609918799723173316647026631 : Int) = (21999898844615444265237398836343504237152784453 : Int) * 7 * 21639130981274236115229988399960453330949575233 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G036082P03LogY ^ 2) * q11EdgeS003G036082P03LogH4)) = N3.frac (21999898844615444265237398836343504237152784453) (151473916868919652806609918799723173316647026631) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (151473916868919652806609918799723173316647026631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (151473916868919652806609918799723173316647026631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21999898844615444265237398836343504237152784453 : Int) * 151473916868919652806609918799723173316647026631 = (21999898844615444265237398836343504237152784453 : Int) * 151473916868919652806609918799723173316647026631 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G036082P03LogY ^ 2) * q11EdgeS003G036082P03LogH4)) = q11EdgeS003G036082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082P03LogY ^ 2) 3 2 q11EdgeS003G036082P03LogH4 q11EdgeS003G036082P03LogH3 q11EdgeS003G036082P03LogH4_exact hBridge32
theorem q11EdgeS003G036082P03LogH2_exact : hsum (q11EdgeS003G036082P03LogY ^ 2) 2 4 = q11EdgeS003G036082P03LogH2 := by
  have hBridge1 : q11EdgeS003G036082P03LogY = N3.frac (-69687851909) (480067961979) := rfl
  have hInt2 : (480067961979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (480067961979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (230465248118670589596441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-69687851909 : Int) * (-69687851909 : Int) * (230465248118670589596441 : Int) = (4856396703690714944281 : Int) * 480067961979 * 480067961979 := rfl
  have hBridge6 : (q11EdgeS003G036082P03LogY * q11EdgeS003G036082P03LogY) = N3.frac (4856396703690714944281) (230465248118670589596441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P03LogY ^ 2) = (q11EdgeS003G036082P03LogY * q11EdgeS003G036082P03LogY) := pow_two q11EdgeS003G036082P03LogY
  have hBridge8 : (q11EdgeS003G036082P03LogY ^ 2) = N3.frac (4856396703690714944281) (230465248118670589596441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P03LogH2 = N3.frac (35443675015855048358152363189307522973976876565696095516466414360136736) (174547369173512251497331182094446361333002940571186474297768624349101355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082P03LogH3 = N3.frac (21999898844615444265237398836343504237152784453) (151473916868919652806609918799723173316647026631) := rfl
  have hInt19 : (230465248118670589596441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (151473916868919652806609918799723173316647026631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34909473834702450299466236418889272266600588114237294859553724869820271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4856396703690714944281 : Int) * (21999898844615444265237398836343504237152784453 : Int) * (34909473834702450299466236418889272266600588114237294859553724869820271 : Int) = (106840236230519611737225354083650141475257690291760131382537898063293 : Int) * 230465248118670589596441 * 151473916868919652806609918799723173316647026631 := rfl
  have hBridge23 : ((q11EdgeS003G036082P03LogY ^ 2) * q11EdgeS003G036082P03LogH3) = N3.frac (106840236230519611737225354083650141475257690291760131382537898063293) (34909473834702450299466236418889272266600588114237294859553724869820271) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34909473834702450299466236418889272266600588114237294859553724869820271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (174547369173512251497331182094446361333002940571186474297768624349101355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34909473834702450299466236418889272266600588114237294859553724869820271 + (106840236230519611737225354083650141475257690291760131382537898063293 : Int) * 5) * (174547369173512251497331182094446361333002940571186474297768624349101355 : Int) = (35443675015855048358152363189307522973976876565696095516466414360136736 : Int) * 5 * 34909473834702450299466236418889272266600588114237294859553724869820271 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G036082P03LogY ^ 2) * q11EdgeS003G036082P03LogH3)) = N3.frac (35443675015855048358152363189307522973976876565696095516466414360136736) (174547369173512251497331182094446361333002940571186474297768624349101355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (174547369173512251497331182094446361333002940571186474297768624349101355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (174547369173512251497331182094446361333002940571186474297768624349101355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35443675015855048358152363189307522973976876565696095516466414360136736 : Int) * 174547369173512251497331182094446361333002940571186474297768624349101355 = (35443675015855048358152363189307522973976876565696095516466414360136736 : Int) * 174547369173512251497331182094446361333002940571186474297768624349101355 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G036082P03LogY ^ 2) * q11EdgeS003G036082P03LogH3)) = q11EdgeS003G036082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082P03LogY ^ 2) 2 3 q11EdgeS003G036082P03LogH3 q11EdgeS003G036082P03LogH2 q11EdgeS003G036082P03LogH3_exact hBridge32
theorem q11EdgeS003G036082P03LogH1_exact : hsum (q11EdgeS003G036082P03LogY ^ 2) 1 5 = q11EdgeS003G036082P03LogH1 := by
  have hBridge1 : q11EdgeS003G036082P03LogY = N3.frac (-69687851909) (480067961979) := rfl
  have hInt2 : (480067961979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (480067961979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (230465248118670589596441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-69687851909 : Int) * (-69687851909 : Int) * (230465248118670589596441 : Int) = (4856396703690714944281 : Int) * 480067961979 * 480067961979 := rfl
  have hBridge6 : (q11EdgeS003G036082P03LogY * q11EdgeS003G036082P03LogY) = N3.frac (4856396703690714944281) (230465248118670589596441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P03LogY ^ 2) = (q11EdgeS003G036082P03LogY * q11EdgeS003G036082P03LogY) := pow_two q11EdgeS003G036082P03LogY
  have hBridge8 : (q11EdgeS003G036082P03LogY ^ 2) = N3.frac (4856396703690714944281) (230465248118670589596441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P03LogH1 = N3.frac (13581162794858581833819177464833480119443677143123068630013922459560461356343702943190599966001) (40227102745034695284699151720652984189842044191355718749413174068203078311074055493950456277555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082P03LogH2 = N3.frac (35443675015855048358152363189307522973976876565696095516466414360136736) (174547369173512251497331182094446361333002940571186474297768624349101355) := rfl
  have hInt19 : (230465248118670589596441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (174547369173512251497331182094446361333002940571186474297768624349101355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40227102745034695284699151720652984189842044191355718749413174068203078311074055493950456277555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4856396703690714944281 : Int) * (35443675015855048358152363189307522973976876565696095516466414360136736 : Int) * (40227102745034695284699151720652984189842044191355718749413174068203078311074055493950456277555 : Int) = (172128546513683405586126891282485389496329079337829046876197770159435252652351111873781206816 : Int) * 230465248118670589596441 * 174547369173512251497331182094446361333002940571186474297768624349101355 := rfl
  have hBridge23 : ((q11EdgeS003G036082P03LogY ^ 2) * q11EdgeS003G036082P03LogH2) = N3.frac (172128546513683405586126891282485389496329079337829046876197770159435252652351111873781206816) (40227102745034695284699151720652984189842044191355718749413174068203078311074055493950456277555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40227102745034695284699151720652984189842044191355718749413174068203078311074055493950456277555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40227102745034695284699151720652984189842044191355718749413174068203078311074055493950456277555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40227102745034695284699151720652984189842044191355718749413174068203078311074055493950456277555 + (172128546513683405586126891282485389496329079337829046876197770159435252652351111873781206816 : Int) * 3) * (40227102745034695284699151720652984189842044191355718749413174068203078311074055493950456277555 : Int) = (13581162794858581833819177464833480119443677143123068630013922459560461356343702943190599966001 : Int) * 3 * 40227102745034695284699151720652984189842044191355718749413174068203078311074055493950456277555 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G036082P03LogY ^ 2) * q11EdgeS003G036082P03LogH2)) = N3.frac (13581162794858581833819177464833480119443677143123068630013922459560461356343702943190599966001) (40227102745034695284699151720652984189842044191355718749413174068203078311074055493950456277555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40227102745034695284699151720652984189842044191355718749413174068203078311074055493950456277555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40227102745034695284699151720652984189842044191355718749413174068203078311074055493950456277555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13581162794858581833819177464833480119443677143123068630013922459560461356343702943190599966001 : Int) * 40227102745034695284699151720652984189842044191355718749413174068203078311074055493950456277555 = (13581162794858581833819177464833480119443677143123068630013922459560461356343702943190599966001 : Int) * 40227102745034695284699151720652984189842044191355718749413174068203078311074055493950456277555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G036082P03LogY ^ 2) * q11EdgeS003G036082P03LogH2)) = q11EdgeS003G036082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082P03LogY ^ 2) 1 4 q11EdgeS003G036082P03LogH2 q11EdgeS003G036082P03LogH1 q11EdgeS003G036082P03LogH2_exact hBridge32
theorem q11EdgeS003G036082P03LogH0_exact : hsum (q11EdgeS003G036082P03LogY ^ 2) 0 6 = q11EdgeS003G036082P03LogH0 := by
  have hBridge1 : q11EdgeS003G036082P03LogY = N3.frac (-69687851909) (480067961979) := rfl
  have hInt2 : (480067961979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (480067961979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (230465248118670589596441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-69687851909 : Int) * (-69687851909 : Int) * (230465248118670589596441 : Int) = (4856396703690714944281 : Int) * 480067961979 * 480067961979 := rfl
  have hBridge6 : (q11EdgeS003G036082P03LogY * q11EdgeS003G036082P03LogY) = N3.frac (4856396703690714944281) (230465248118670589596441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P03LogY ^ 2) = (q11EdgeS003G036082P03LogY * q11EdgeS003G036082P03LogY) := pow_two q11EdgeS003G036082P03LogY
  have hBridge8 : (q11EdgeS003G036082P03LogY ^ 2) = N3.frac (4856396703690714944281) (230465248118670589596441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P03LogH0 = N3.frac (9336904729458914012174635192834936739303659673151689112428219891631005255793047800630069845180747504242085763745572036) (9270949215229675817902498109911926436043525645221984922127547548143192374977031774980450024740977224783503422536181755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082P03LogH1 = N3.frac (13581162794858581833819177464833480119443677143123068630013922459560461356343702943190599966001) (40227102745034695284699151720652984189842044191355718749413174068203078311074055493950456277555) := rfl
  have hInt19 : (230465248118670589596441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40227102745034695284699151720652984189842044191355718749413174068203078311074055493950456277555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9270949215229675817902498109911926436043525645221984922127547548143192374977031774980450024740977224783503422536181755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4856396703690714944281 : Int) * (13581162794858581833819177464833480119443677143123068630013922459560461356343702943190599966001 : Int) * (9270949215229675817902498109911926436043525645221984922127547548143192374977031774980450024740977224783503422536181755 : Int) = (65955514229238194272137082923010303260134027929704190300672343487812880816016025649619820439770279458582341209390281 : Int) * 230465248118670589596441 * 40227102745034695284699151720652984189842044191355718749413174068203078311074055493950456277555 := rfl
  have hBridge23 : ((q11EdgeS003G036082P03LogY ^ 2) * q11EdgeS003G036082P03LogH1) = N3.frac (65955514229238194272137082923010303260134027929704190300672343487812880816016025649619820439770279458582341209390281) (9270949215229675817902498109911926436043525645221984922127547548143192374977031774980450024740977224783503422536181755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9270949215229675817902498109911926436043525645221984922127547548143192374977031774980450024740977224783503422536181755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9270949215229675817902498109911926436043525645221984922127547548143192374977031774980450024740977224783503422536181755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9270949215229675817902498109911926436043525645221984922127547548143192374977031774980450024740977224783503422536181755 + (65955514229238194272137082923010303260134027929704190300672343487812880816016025649619820439770279458582341209390281 : Int) * 1) * (9270949215229675817902498109911926436043525645221984922127547548143192374977031774980450024740977224783503422536181755 : Int) = (9336904729458914012174635192834936739303659673151689112428219891631005255793047800630069845180747504242085763745572036 : Int) * 1 * 9270949215229675817902498109911926436043525645221984922127547548143192374977031774980450024740977224783503422536181755 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G036082P03LogY ^ 2) * q11EdgeS003G036082P03LogH1)) = N3.frac (9336904729458914012174635192834936739303659673151689112428219891631005255793047800630069845180747504242085763745572036) (9270949215229675817902498109911926436043525645221984922127547548143192374977031774980450024740977224783503422536181755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9270949215229675817902498109911926436043525645221984922127547548143192374977031774980450024740977224783503422536181755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9270949215229675817902498109911926436043525645221984922127547548143192374977031774980450024740977224783503422536181755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9336904729458914012174635192834936739303659673151689112428219891631005255793047800630069845180747504242085763745572036 : Int) * 9270949215229675817902498109911926436043525645221984922127547548143192374977031774980450024740977224783503422536181755 = (9336904729458914012174635192834936739303659673151689112428219891631005255793047800630069845180747504242085763745572036 : Int) * 9270949215229675817902498109911926436043525645221984922127547548143192374977031774980450024740977224783503422536181755 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G036082P03LogY ^ 2) * q11EdgeS003G036082P03LogH1)) = q11EdgeS003G036082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082P03LogY ^ 2) 0 5 q11EdgeS003G036082P03LogH1 q11EdgeS003G036082P03LogH0 q11EdgeS003G036082P03LogH1_exact hBridge32
theorem q11EdgeS003G036082P03LogP0_exact : (q11EdgeS003G036082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G036082P03LogP0 := by
  have hBridge1 : q11EdgeS003G036082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G036082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G036082P03LogP1_exact : (q11EdgeS003G036082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G036082P03LogP1 := by
  have hBridge1 : q11EdgeS003G036082P03LogP1 = N3.frac (4856396703690714944281) (230465248118670589596441) := rfl
  have hBridge2 : q11EdgeS003G036082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G036082P03LogY = N3.frac (-69687851909) (480067961979) := rfl
  have hInt4 : (480067961979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (480067961979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (230465248118670589596441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-69687851909 : Int) * (-69687851909 : Int) * (230465248118670589596441 : Int) = (4856396703690714944281 : Int) * 480067961979 * 480067961979 := rfl
  have hBridge8 : (q11EdgeS003G036082P03LogY * q11EdgeS003G036082P03LogY) = N3.frac (4856396703690714944281) (230465248118670589596441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P03LogY ^ 2) = (q11EdgeS003G036082P03LogY * q11EdgeS003G036082P03LogY) := pow_two q11EdgeS003G036082P03LogY
  have hBridge10 : (q11EdgeS003G036082P03LogY ^ 2) = N3.frac (4856396703690714944281) (230465248118670589596441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (230465248118670589596441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (230465248118670589596441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4856396703690714944281 : Int) * (230465248118670589596441 : Int) = (4856396703690714944281 : Int) * 1 * 230465248118670589596441 := rfl
  have hBridge15 : (q11EdgeS003G036082P03LogP0 * (q11EdgeS003G036082P03LogY ^ 2)) = N3.frac (4856396703690714944281) (230465248118670589596441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (230465248118670589596441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (230465248118670589596441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4856396703690714944281 : Int) * 230465248118670589596441 = (4856396703690714944281 : Int) * 230465248118670589596441 := rfl
  have hBridge19 : (q11EdgeS003G036082P03LogP0 * (q11EdgeS003G036082P03LogY ^ 2)) = q11EdgeS003G036082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P03LogY ^ 2) 0 q11EdgeS003G036082P03LogP0 q11EdgeS003G036082P03LogP1 q11EdgeS003G036082P03LogP0_exact hBridge19
theorem q11EdgeS003G036082P03LogP2_exact : (q11EdgeS003G036082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G036082P03LogP2 := by
  have hBridge1 : q11EdgeS003G036082P03LogP2 = N3.frac (23584588943618041765715241345339104934606961) (53114230590400397737382698799902930903239866481) := rfl
  have hBridge2 : q11EdgeS003G036082P03LogP1 = N3.frac (4856396703690714944281) (230465248118670589596441) := rfl
  have hBridge3 : q11EdgeS003G036082P03LogY = N3.frac (-69687851909) (480067961979) := rfl
  have hInt4 : (480067961979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (480067961979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (230465248118670589596441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-69687851909 : Int) * (-69687851909 : Int) * (230465248118670589596441 : Int) = (4856396703690714944281 : Int) * 480067961979 * 480067961979 := rfl
  have hBridge8 : (q11EdgeS003G036082P03LogY * q11EdgeS003G036082P03LogY) = N3.frac (4856396703690714944281) (230465248118670589596441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P03LogY ^ 2) = (q11EdgeS003G036082P03LogY * q11EdgeS003G036082P03LogY) := pow_two q11EdgeS003G036082P03LogY
  have hBridge10 : (q11EdgeS003G036082P03LogY ^ 2) = N3.frac (4856396703690714944281) (230465248118670589596441) := hBridge9.trans hBridge8
  have hInt11 : (230465248118670589596441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (230465248118670589596441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (53114230590400397737382698799902930903239866481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4856396703690714944281 : Int) * (4856396703690714944281 : Int) * (53114230590400397737382698799902930903239866481 : Int) = (23584588943618041765715241345339104934606961 : Int) * 230465248118670589596441 * 230465248118670589596441 := rfl
  have hBridge15 : (q11EdgeS003G036082P03LogP1 * (q11EdgeS003G036082P03LogY ^ 2)) = N3.frac (23584588943618041765715241345339104934606961) (53114230590400397737382698799902930903239866481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (53114230590400397737382698799902930903239866481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (53114230590400397737382698799902930903239866481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23584588943618041765715241345339104934606961 : Int) * 53114230590400397737382698799902930903239866481 = (23584588943618041765715241345339104934606961 : Int) * 53114230590400397737382698799902930903239866481 := rfl
  have hBridge19 : (q11EdgeS003G036082P03LogP1 * (q11EdgeS003G036082P03LogY ^ 2)) = q11EdgeS003G036082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P03LogY ^ 2) 1 q11EdgeS003G036082P03LogP1 q11EdgeS003G036082P03LogP2 q11EdgeS003G036082P03LogP1_exact hBridge19
theorem q11EdgeS003G036082P03LogP3_exact : (q11EdgeS003G036082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G036082P03LogP3 := by
  have hBridge1 : q11EdgeS003G036082P03LogP3 = N3.frac (114536120003687138960417220875106447403354643345207042215749740041) (12240984331648911143968680302727407158418388040057233262440916512794121) := rfl
  have hBridge2 : q11EdgeS003G036082P03LogP2 = N3.frac (23584588943618041765715241345339104934606961) (53114230590400397737382698799902930903239866481) := rfl
  have hBridge3 : q11EdgeS003G036082P03LogY = N3.frac (-69687851909) (480067961979) := rfl
  have hInt4 : (480067961979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (480067961979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (230465248118670589596441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-69687851909 : Int) * (-69687851909 : Int) * (230465248118670589596441 : Int) = (4856396703690714944281 : Int) * 480067961979 * 480067961979 := rfl
  have hBridge8 : (q11EdgeS003G036082P03LogY * q11EdgeS003G036082P03LogY) = N3.frac (4856396703690714944281) (230465248118670589596441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P03LogY ^ 2) = (q11EdgeS003G036082P03LogY * q11EdgeS003G036082P03LogY) := pow_two q11EdgeS003G036082P03LogY
  have hBridge10 : (q11EdgeS003G036082P03LogY ^ 2) = N3.frac (4856396703690714944281) (230465248118670589596441) := hBridge9.trans hBridge8
  have hInt11 : (53114230590400397737382698799902930903239866481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (230465248118670589596441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12240984331648911143968680302727407158418388040057233262440916512794121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23584588943618041765715241345339104934606961 : Int) * (4856396703690714944281 : Int) * (12240984331648911143968680302727407158418388040057233262440916512794121 : Int) = (114536120003687138960417220875106447403354643345207042215749740041 : Int) * 53114230590400397737382698799902930903239866481 * 230465248118670589596441 := rfl
  have hBridge15 : (q11EdgeS003G036082P03LogP2 * (q11EdgeS003G036082P03LogY ^ 2)) = N3.frac (114536120003687138960417220875106447403354643345207042215749740041) (12240984331648911143968680302727407158418388040057233262440916512794121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12240984331648911143968680302727407158418388040057233262440916512794121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12240984331648911143968680302727407158418388040057233262440916512794121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (114536120003687138960417220875106447403354643345207042215749740041 : Int) * 12240984331648911143968680302727407158418388040057233262440916512794121 = (114536120003687138960417220875106447403354643345207042215749740041 : Int) * 12240984331648911143968680302727407158418388040057233262440916512794121 := rfl
  have hBridge19 : (q11EdgeS003G036082P03LogP2 * (q11EdgeS003G036082P03LogY ^ 2)) = q11EdgeS003G036082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P03LogY ^ 2) 2 q11EdgeS003G036082P03LogP2 q11EdgeS003G036082P03LogP3 q11EdgeS003G036082P03LogP2_exact hBridge19
theorem q11EdgeS003G036082P03LogP4_exact : (q11EdgeS003G036082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G036082P03LogP4 := by
  have hBridge1 : q11EdgeS003G036082P03LogP4 = N3.frac (556232835639430379237381730663890610924956420959556330279616161820679881296059549655521) (2821121491210225383602278172617222267859052449783388068140664155432423673763635060614707323361) := rfl
  have hBridge2 : q11EdgeS003G036082P03LogP3 = N3.frac (114536120003687138960417220875106447403354643345207042215749740041) (12240984331648911143968680302727407158418388040057233262440916512794121) := rfl
  have hBridge3 : q11EdgeS003G036082P03LogY = N3.frac (-69687851909) (480067961979) := rfl
  have hInt4 : (480067961979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (480067961979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (230465248118670589596441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-69687851909 : Int) * (-69687851909 : Int) * (230465248118670589596441 : Int) = (4856396703690714944281 : Int) * 480067961979 * 480067961979 := rfl
  have hBridge8 : (q11EdgeS003G036082P03LogY * q11EdgeS003G036082P03LogY) = N3.frac (4856396703690714944281) (230465248118670589596441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P03LogY ^ 2) = (q11EdgeS003G036082P03LogY * q11EdgeS003G036082P03LogY) := pow_two q11EdgeS003G036082P03LogY
  have hBridge10 : (q11EdgeS003G036082P03LogY ^ 2) = N3.frac (4856396703690714944281) (230465248118670589596441) := hBridge9.trans hBridge8
  have hInt11 : (12240984331648911143968680302727407158418388040057233262440916512794121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (230465248118670589596441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2821121491210225383602278172617222267859052449783388068140664155432423673763635060614707323361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (114536120003687138960417220875106447403354643345207042215749740041 : Int) * (4856396703690714944281 : Int) * (2821121491210225383602278172617222267859052449783388068140664155432423673763635060614707323361 : Int) = (556232835639430379237381730663890610924956420959556330279616161820679881296059549655521 : Int) * 12240984331648911143968680302727407158418388040057233262440916512794121 * 230465248118670589596441 := rfl
  have hBridge15 : (q11EdgeS003G036082P03LogP3 * (q11EdgeS003G036082P03LogY ^ 2)) = N3.frac (556232835639430379237381730663890610924956420959556330279616161820679881296059549655521) (2821121491210225383602278172617222267859052449783388068140664155432423673763635060614707323361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2821121491210225383602278172617222267859052449783388068140664155432423673763635060614707323361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2821121491210225383602278172617222267859052449783388068140664155432423673763635060614707323361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (556232835639430379237381730663890610924956420959556330279616161820679881296059549655521 : Int) * 2821121491210225383602278172617222267859052449783388068140664155432423673763635060614707323361 = (556232835639430379237381730663890610924956420959556330279616161820679881296059549655521 : Int) * 2821121491210225383602278172617222267859052449783388068140664155432423673763635060614707323361 := rfl
  have hBridge19 : (q11EdgeS003G036082P03LogP3 * (q11EdgeS003G036082P03LogY ^ 2)) = q11EdgeS003G036082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P03LogY ^ 2) 3 q11EdgeS003G036082P03LogP3 q11EdgeS003G036082P03LogP4 q11EdgeS003G036082P03LogP3_exact hBridge19
theorem q11EdgeS003G036082P03LogP5_exact : (q11EdgeS003G036082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G036082P03LogP5 := by
  have hBridge1 : q11EdgeS003G036082P03LogP5 = N3.frac (2701287309483868922602412076550079185416450695630379782888140127595030163106652947561682436052434140259025401) (650170464444678563852902464850966269540714785509074267266087750129522582141246384219408183553263337841959980281758201) := rfl
  have hBridge2 : q11EdgeS003G036082P03LogP4 = N3.frac (556232835639430379237381730663890610924956420959556330279616161820679881296059549655521) (2821121491210225383602278172617222267859052449783388068140664155432423673763635060614707323361) := rfl
  have hBridge3 : q11EdgeS003G036082P03LogY = N3.frac (-69687851909) (480067961979) := rfl
  have hInt4 : (480067961979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (480067961979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (230465248118670589596441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-69687851909 : Int) * (-69687851909 : Int) * (230465248118670589596441 : Int) = (4856396703690714944281 : Int) * 480067961979 * 480067961979 := rfl
  have hBridge8 : (q11EdgeS003G036082P03LogY * q11EdgeS003G036082P03LogY) = N3.frac (4856396703690714944281) (230465248118670589596441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P03LogY ^ 2) = (q11EdgeS003G036082P03LogY * q11EdgeS003G036082P03LogY) := pow_two q11EdgeS003G036082P03LogY
  have hBridge10 : (q11EdgeS003G036082P03LogY ^ 2) = N3.frac (4856396703690714944281) (230465248118670589596441) := hBridge9.trans hBridge8
  have hInt11 : (2821121491210225383602278172617222267859052449783388068140664155432423673763635060614707323361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (230465248118670589596441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (650170464444678563852902464850966269540714785509074267266087750129522582141246384219408183553263337841959980281758201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (556232835639430379237381730663890610924956420959556330279616161820679881296059549655521 : Int) * (4856396703690714944281 : Int) * (650170464444678563852902464850966269540714785509074267266087750129522582141246384219408183553263337841959980281758201 : Int) = (2701287309483868922602412076550079185416450695630379782888140127595030163106652947561682436052434140259025401 : Int) * 2821121491210225383602278172617222267859052449783388068140664155432423673763635060614707323361 * 230465248118670589596441 := rfl
  have hBridge15 : (q11EdgeS003G036082P03LogP4 * (q11EdgeS003G036082P03LogY ^ 2)) = N3.frac (2701287309483868922602412076550079185416450695630379782888140127595030163106652947561682436052434140259025401) (650170464444678563852902464850966269540714785509074267266087750129522582141246384219408183553263337841959980281758201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (650170464444678563852902464850966269540714785509074267266087750129522582141246384219408183553263337841959980281758201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (650170464444678563852902464850966269540714785509074267266087750129522582141246384219408183553263337841959980281758201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2701287309483868922602412076550079185416450695630379782888140127595030163106652947561682436052434140259025401 : Int) * 650170464444678563852902464850966269540714785509074267266087750129522582141246384219408183553263337841959980281758201 = (2701287309483868922602412076550079185416450695630379782888140127595030163106652947561682436052434140259025401 : Int) * 650170464444678563852902464850966269540714785509074267266087750129522582141246384219408183553263337841959980281758201 := rfl
  have hBridge19 : (q11EdgeS003G036082P03LogP4 * (q11EdgeS003G036082P03LogY ^ 2)) = q11EdgeS003G036082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P03LogY ^ 2) 4 q11EdgeS003G036082P03LogP4 q11EdgeS003G036082P03LogP5 q11EdgeS003G036082P03LogP4_exact hBridge19
theorem q11EdgeS003G036082P03LogP6_exact : (q11EdgeS003G036082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G036082P03LogP6 := by
  have hBridge1 : q11EdgeS003G036082P03LogP6 = N3.frac (13118522785499021180867639114148820729415866291482494494268940995362954388784223101546512604113521392507143916193087771759078681681) (149841697407674139852484887153635796515740642603320163104401170848390272090790633854734361460176965388949001242213831929759932267482532162641) := rfl
  have hBridge2 : q11EdgeS003G036082P03LogP5 = N3.frac (2701287309483868922602412076550079185416450695630379782888140127595030163106652947561682436052434140259025401) (650170464444678563852902464850966269540714785509074267266087750129522582141246384219408183553263337841959980281758201) := rfl
  have hBridge3 : q11EdgeS003G036082P03LogY = N3.frac (-69687851909) (480067961979) := rfl
  have hInt4 : (480067961979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (480067961979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (230465248118670589596441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-69687851909 : Int) * (-69687851909 : Int) * (230465248118670589596441 : Int) = (4856396703690714944281 : Int) * 480067961979 * 480067961979 := rfl
  have hBridge8 : (q11EdgeS003G036082P03LogY * q11EdgeS003G036082P03LogY) = N3.frac (4856396703690714944281) (230465248118670589596441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P03LogY ^ 2) = (q11EdgeS003G036082P03LogY * q11EdgeS003G036082P03LogY) := pow_two q11EdgeS003G036082P03LogY
  have hBridge10 : (q11EdgeS003G036082P03LogY ^ 2) = N3.frac (4856396703690714944281) (230465248118670589596441) := hBridge9.trans hBridge8
  have hInt11 : (650170464444678563852902464850966269540714785509074267266087750129522582141246384219408183553263337841959980281758201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (230465248118670589596441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (149841697407674139852484887153635796515740642603320163104401170848390272090790633854734361460176965388949001242213831929759932267482532162641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2701287309483868922602412076550079185416450695630379782888140127595030163106652947561682436052434140259025401 : Int) * (4856396703690714944281 : Int) * (149841697407674139852484887153635796515740642603320163104401170848390272090790633854734361460176965388949001242213831929759932267482532162641 : Int) = (13118522785499021180867639114148820729415866291482494494268940995362954388784223101546512604113521392507143916193087771759078681681 : Int) * 650170464444678563852902464850966269540714785509074267266087750129522582141246384219408183553263337841959980281758201 * 230465248118670589596441 := rfl
  have hBridge15 : (q11EdgeS003G036082P03LogP5 * (q11EdgeS003G036082P03LogY ^ 2)) = N3.frac (13118522785499021180867639114148820729415866291482494494268940995362954388784223101546512604113521392507143916193087771759078681681) (149841697407674139852484887153635796515740642603320163104401170848390272090790633854734361460176965388949001242213831929759932267482532162641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (149841697407674139852484887153635796515740642603320163104401170848390272090790633854734361460176965388949001242213831929759932267482532162641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (149841697407674139852484887153635796515740642603320163104401170848390272090790633854734361460176965388949001242213831929759932267482532162641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13118522785499021180867639114148820729415866291482494494268940995362954388784223101546512604113521392507143916193087771759078681681 : Int) * 149841697407674139852484887153635796515740642603320163104401170848390272090790633854734361460176965388949001242213831929759932267482532162641 = (13118522785499021180867639114148820729415866291482494494268940995362954388784223101546512604113521392507143916193087771759078681681 : Int) * 149841697407674139852484887153635796515740642603320163104401170848390272090790633854734361460176965388949001242213831929759932267482532162641 := rfl
  have hBridge19 : (q11EdgeS003G036082P03LogP5 * (q11EdgeS003G036082P03LogY ^ 2)) = q11EdgeS003G036082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P03LogY ^ 2) 5 q11EdgeS003G036082P03LogP5 q11EdgeS003G036082P03LogP6 q11EdgeS003G036082P03LogP5_exact hBridge19
def q11EdgeS003G036082P03LogPositive : QI := ⟨((1202760150237 : Rat) / 1099511627776), ((1202760150297 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G036082P03LogPositive_exact : logPos q11EdgeS003G036082P03LogArgument q11EdgeS003G036082P03LogK = q11EdgeS003G036082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G036082P03LogArgument q11EdgeS003G036082P03LogK q11EdgeS003G036082P03LogDown q11EdgeS003G036082P03LogUp q11EdgeS003G036082P03LogY q11EdgeS003G036082P03LogH0 q11EdgeS003G036082P03LogP6 q11EdgeS003G036082P03LogPositive
    q11EdgeS003G036082P03LogDown_exact q11EdgeS003G036082P03LogUp_exact q11EdgeS003G036082P03LogY_exact q11EdgeS003G036082P03LogH0_exact q11EdgeS003G036082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082P03LogDown = N3.frac (205190055035) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G036082P03LogUp = N3.frac (820760220141) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G036082P03LogY = N3.frac (-69687851909) (480067961979) := rfl
  have hBridge7 : q11EdgeS003G036082P03LogH0 = N3.frac (9336904729458914012174635192834936739303659673151689112428219891631005255793047800630069845180747504242085763745572036) (9270949215229675817902498109911926436043525645221984922127547548143192374977031774980450024740977224783503422536181755) := rfl
  have hBridge8 : q11EdgeS003G036082P03LogP6 = N3.frac (13118522785499021180867639114148820729415866291482494494268940995362954388784223101546512604113521392507143916193087771759078681681) (149841697407674139852484887153635796515740642603320163104401170848390272090790633854734361460176965388949001242213831929759932267482532162641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (205190055035 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205190055034 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G036082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (480067961979 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 480067961978 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-69687851909 : Int) * 1 < (0 : Int) * 480067961979 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69687851908 rfl
  have hBridge16 : q11EdgeS003G036082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G036082P03LogY) = N3.frac (69687851909) (480067961979) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-69687851909) (480067961979))
  have hInt18 : (480067961979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9270949215229675817902498109911926436043525645221984922127547548143192374977031774980450024740977224783503422536181755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4450685695366119898301312190158318063337188244639539300610838772130520749118156401149589565945661063670671857556516074511173493145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-69687851909 : Int) * (9336904729458914012174635192834936739303659673151689112428219891631005255793047800630069845180747504242085763745572036 : Int) * (4450685695366119898301312190158318063337188244639539300610838772130520749118156401149589565945661063670671857556516074511173493145 : Int) = (-650668834074974509380391000364380729369976775084330254160105439200469522738506579482066464263282489413543821989178585199259616724 : Int) * 480067961979 * 9270949215229675817902498109911926436043525645221984922127547548143192374977031774980450024740977224783503422536181755 := rfl
  have hBridge22 : (q11EdgeS003G036082P03LogY * q11EdgeS003G036082P03LogH0) = N3.frac (-650668834074974509380391000364380729369976775084330254160105439200469522738506579482066464263282489413543821989178585199259616724) (4450685695366119898301312190158318063337188244639539300610838772130520749118156401149589565945661063670671857556516074511173493145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4450685695366119898301312190158318063337188244639539300610838772130520749118156401149589565945661063670671857556516074511173493145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4450685695366119898301312190158318063337188244639539300610838772130520749118156401149589565945661063670671857556516074511173493145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-650668834074974509380391000364380729369976775084330254160105439200469522738506579482066464263282489413543821989178585199259616724 : Int) * (4450685695366119898301312190158318063337188244639539300610838772130520749118156401149589565945661063670671857556516074511173493145 : Int) = (-1301337668149949018760782000728761458739953550168660508320210878400939045477013158964132928526564978827087643978357170398519233448 : Int) * 1 * 4450685695366119898301312190158318063337188244639539300610838772130520749118156401149589565945661063670671857556516074511173493145 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G036082P03LogY * q11EdgeS003G036082P03LogH0)) = N3.frac (-1301337668149949018760782000728761458739953550168660508320210878400939045477013158964132928526564978827087643978357170398519233448) (4450685695366119898301312190158318063337188244639539300610838772130520749118156401149589565945661063670671857556516074511173493145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (480067961979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (149841697407674139852484887153635796515740642603320163104401170848390272090790633854734361460176965388949001242213831929759932267482532162641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (71934198293976131833524243474743735093331959488315731640367739894408104315435142849423925646609078342953568075117133636643887362383419508301384232226539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (69687851909 : Int) * (13118522785499021180867639114148820729415866291482494494268940995362954388784223101546512604113521392507143916193087771759078681681 : Int) * (71934198293976131833524243474743735093331959488315731640367739894408104315435142849423925646609078342953568075117133636643887362383419508301384232226539 : Int) = (914201673140697960716758338717258965578522250195777104382521809303112621150316550056190039230865023025541307456214207687785467595264479179029 : Int) * 480067961979 * 149841697407674139852484887153635796515740642603320163104401170848390272090790633854734361460176965388949001242213831929759932267482532162641 := rfl
  have hBridge32 : ((-q11EdgeS003G036082P03LogY) * q11EdgeS003G036082P03LogP6) = N3.frac (914201673140697960716758338717258965578522250195777104382521809303112621150316550056190039230865023025541307456214207687785467595264479179029) (71934198293976131833524243474743735093331959488315731640367739894408104315435142849423925646609078342953568075117133636643887362383419508301384232226539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (480067961979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (480067961979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (230465248118670589596441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-69687851909 : Int) * (-69687851909 : Int) * (230465248118670589596441 : Int) = (4856396703690714944281 : Int) * 480067961979 * 480067961979 := rfl
  have hBridge37 : (q11EdgeS003G036082P03LogY * q11EdgeS003G036082P03LogY) = N3.frac (4856396703690714944281) (230465248118670589596441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G036082P03LogY ^ 2) = (q11EdgeS003G036082P03LogY * q11EdgeS003G036082P03LogY) := pow_two q11EdgeS003G036082P03LogY
  have hBridge39 : (q11EdgeS003G036082P03LogY ^ 2) = N3.frac (4856396703690714944281) (230465248118670589596441) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (230465248118670589596441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (230465248118670589596441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 230465248118670589596441 - (4856396703690714944281 : Int) * 1) * (230465248118670589596441 : Int) = (225608851414979874652160 : Int) * 1 * 230465248118670589596441 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G036082P03LogY ^ 2)) = N3.frac (225608851414979874652160) (230465248118670589596441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (71934198293976131833524243474743735093331959488315731640367739894408104315435142849423925646609078342953568075117133636643887362383419508301384232226539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (230465248118670589596441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (70418390568823495629106823971392200364959641871514173658455028481764638937479097592360464356162548015368749104014581846103859246628638721539712892272640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (225608851414979874652160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (914201673140697960716758338717258965578522250195777104382521809303112621150316550056190039230865023025541307456214207687785467595264479179029 : Int) * 230465248118670589596441 * (70418390568823495629106823971392200364959641871514173658455028481764638937479097592360464356162548015368749104014581846103859246628638721539712892272640 : Int) = (914201673140697960716758338717258965578522250195777104382521809303112621150316550056190039230865023025541307456214207687785467595264479179029 : Int) * 71934198293976131833524243474743735093331959488315731640367739894408104315435142849423925646609078342953568075117133636643887362383419508301384232226539 * (225608851414979874652160 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G036082P03LogY) * q11EdgeS003G036082P03LogP6) / ((1 : Rat) - (q11EdgeS003G036082P03LogY ^ 2))) = N3.frac (914201673140697960716758338717258965578522250195777104382521809303112621150316550056190039230865023025541307456214207687785467595264479179029) (70418390568823495629106823971392200364959641871514173658455028481764638937479097592360464356162548015368749104014581846103859246628638721539712892272640) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (70418390568823495629106823971392200364959641871514173658455028481764638937479097592360464356162548015368749104014581846103859246628638721539712892272640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (35209195284411747814553411985696100182479820935757086829227514240882319468739548796180232178081274007684374552007290923051929623314319360769856446136320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (914201673140697960716758338717258965578522250195777104382521809303112621150316550056190039230865023025541307456214207687785467595264479179029 : Int) * (35209195284411747814553411985696100182479820935757086829227514240882319468739548796180232178081274007684374552007290923051929623314319360769856446136320 : Int) = (914201673140697960716758338717258965578522250195777104382521809303112621150316550056190039230865023025541307456214207687785467595264479179029 : Int) * 1 * 70418390568823495629106823971392200364959641871514173658455028481764638937479097592360464356162548015368749104014581846103859246628638721539712892272640 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G036082P03LogY) * q11EdgeS003G036082P03LogP6) / ((1 : Rat) - (q11EdgeS003G036082P03LogY ^ 2)))) = N3.frac (914201673140697960716758338717258965578522250195777104382521809303112621150316550056190039230865023025541307456214207687785467595264479179029) (35209195284411747814553411985696100182479820935757086829227514240882319468739548796180232178081274007684374552007290923051929623314319360769856446136320) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G036082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G036082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G036082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G036082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((820760220141 : Int) * 274877906944 - (205190055035 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS003G036082P03LogUp - q11EdgeS003G036082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (820760220140 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (205190055035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (820760220140 : Int) = (1 : Int) * 1099511627776 * (205190055035 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G036082P03LogUp - q11EdgeS003G036082P03LogDown) / q11EdgeS003G036082P03LogDown) = N3.frac (1) (820760220140) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (4450685695366119898301312190158318063337188244639539300610838772130520749118156401149589565945661063670671857556516074511173493145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (35209195284411747814553411985696100182479820935757086829227514240882319468739548796180232178081274007684374552007290923051929623314319360769856446136320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (387301148128529225960087531842657102007278030293327955121502656649705514156135036757982553958894014084528120072080200153571225856457512968468420907499520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1301337668149949018760782000728761458739953550168660508320210878400939045477013158964132928526564978827087643978357170398519233448 : Int) * 35209195284411747814553411985696100182479820935757086829227514240882319468739548796180232178081274007684374552007290923051929623314319360769856446136320 - (914201673140697960716758338717258965578522250195777104382521809303112621150316550056190039230865023025541307456214207687785467595264479179029 : Int) * 4450685695366119898301312190158318063337188244639539300610838772130520749118156401149589565945661063670671857556516074511173493145) * (387301148128529225960087531842657102007278030293327955121502656649705514156135036757982553958894014084528120072080200153571225856457512968468420907499520 : Int) = (-113243128704165823811480999620672912189244068856880113821054069338595402904270900345676073841734882939830314414032973151605978455974133686462196108270567 : Int) * 4450685695366119898301312190158318063337188244639539300610838772130520749118156401149589565945661063670671857556516074511173493145 * 35209195284411747814553411985696100182479820935757086829227514240882319468739548796180232178081274007684374552007290923051929623314319360769856446136320 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G036082P03LogY * q11EdgeS003G036082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G036082P03LogY) * q11EdgeS003G036082P03LogP6) / ((1 : Rat) - (q11EdgeS003G036082P03LogY ^ 2))))) = N3.frac (-113243128704165823811480999620672912189244068856880113821054069338595402904270900345676073841734882939830314414032973151605978455974133686462196108270567) (387301148128529225960087531842657102007278030293327955121502656649705514156135036757982553958894014084528120072080200153571225856457512968468420907499520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G036082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (387301148128529225960087531842657102007278030293327955121502656649705514156135036757982553958894014084528120072080200153571225856457512968468420907499520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (36935915768483088108071091827645979119041255025227351677084222474070121207822326350973372836961175354435741431434650435788271508832694336745111552000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-113243128704165823811480999620672912189244068856880113821054069338595402904270900345676073841734882939830314414032973151605978455974133686462196108270567 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 387301148128529225960087531842657102007278030293327955121502656649705514156135036757982553958894014084528120072080200153571225856457512968468420907499520) * (36935915768483088108071091827645979119041255025227351677084222474070121207822326350973372836961175354435741431434650435788271508832694336745111552000000000000000000000 : Int) = (40404345417182323425763247176153228717562779023787043849115926790450977024716662780998615198368261343547172139609824195991277488973669822772657345503690671729433185993 : Int) * 387301148128529225960087531842657102007278030293327955121502656649705514156135036757982553958894014084528120072080200153571225856457512968468420907499520 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G036082P03LogY * q11EdgeS003G036082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G036082P03LogY) * q11EdgeS003G036082P03LogP6) / ((1 : Rat) - (q11EdgeS003G036082P03LogY ^ 2))))) + ((q11EdgeS003G036082P03LogK : Rat) * L2.lo)) = N3.frac (40404345417182323425763247176153228717562779023787043849115926790450977024716662780998615198368261343547172139609824195991277488973669822772657345503690671729433185993) (36935915768483088108071091827645979119041255025227351677084222474070121207822326350973372836961175354435741431434650435788271508832694336745111552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (4450685695366119898301312190158318063337188244639539300610838772130520749118156401149589565945661063670671857556516074511173493145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (35209195284411747814553411985696100182479820935757086829227514240882319468739548796180232178081274007684374552007290923051929623314319360769856446136320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (387301148128529225960087531842657102007278030293327955121502656649705514156135036757982553958894014084528120072080200153571225856457512968468420907499520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1301337668149949018760782000728761458739953550168660508320210878400939045477013158964132928526564978827087643978357170398519233448 : Int) * 35209195284411747814553411985696100182479820935757086829227514240882319468739548796180232178081274007684374552007290923051929623314319360769856446136320 + (914201673140697960716758338717258965578522250195777104382521809303112621150316550056190039230865023025541307456214207687785467595264479179029 : Int) * 4450685695366119898301312190158318063337188244639539300610838772130520749118156401149589565945661063670671857556516074511173493145) * (387301148128529225960087531842657102007278030293327955121502656649705514156135036757982553958894014084528120072080200153571225856457512968468420907499520 : Int) = (-113243128684053387002385644484904228737464371614152624316746973042179923099602422680369109740498702076751283907471064387569265886842853399366377566331929 : Int) * 4450685695366119898301312190158318063337188244639539300610838772130520749118156401149589565945661063670671857556516074511173493145 * 35209195284411747814553411985696100182479820935757086829227514240882319468739548796180232178081274007684374552007290923051929623314319360769856446136320 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G036082P03LogY * q11EdgeS003G036082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G036082P03LogY) * q11EdgeS003G036082P03LogP6) / ((1 : Rat) - (q11EdgeS003G036082P03LogY ^ 2))))) = N3.frac (-113243128684053387002385644484904228737464371614152624316746973042179923099602422680369109740498702076751283907471064387569265886842853399366377566331929) (387301148128529225960087531842657102007278030293327955121502656649705514156135036757982553958894014084528120072080200153571225856457512968468420907499520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (387301148128529225960087531842657102007278030293327955121502656649705514156135036757982553958894014084528120072080200153571225856457512968468420907499520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (820760220140 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (387301148128529225960087531842657102007278030293327955121502656649705514156135036757982553958894014084528120072080200153571225856457512968468420907499520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-113243128684053387002385644484904228737464371614152624316746973042179923099602422680369109740498702076751283907471064387569265886842853399366377566331929 : Int) * 820760220140 + (1 : Int) * 387301148128529225960087531842657102007278030293327955121502656649705514156135036757982553958894014084528120072080200153571225856457512968468420907499520) * (387301148128529225960087531842657102007278030293327955121502656649705514156135036757982553958894014084528120072080200153571225856457512968468420907499520 : Int) = (-113243128683581506008856906107615348729339448234130882087219469817197050263547937343459741631027374362266159209228975288370248022324871856810696569742361 : Int) * 387301148128529225960087531842657102007278030293327955121502656649705514156135036757982553958894014084528120072080200153571225856457512968468420907499520 * 820760220140 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G036082P03LogY * q11EdgeS003G036082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G036082P03LogY) * q11EdgeS003G036082P03LogP6) / ((1 : Rat) - (q11EdgeS003G036082P03LogY ^ 2))))) + ((q11EdgeS003G036082P03LogUp - q11EdgeS003G036082P03LogDown) / q11EdgeS003G036082P03LogDown)) = N3.frac (-113243128683581506008856906107615348729339448234130882087219469817197050263547937343459741631027374362266159209228975288370248022324871856810696569742361) (387301148128529225960087531842657102007278030293327955121502656649705514156135036757982553958894014084528120072080200153571225856457512968468420907499520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G036082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (387301148128529225960087531842657102007278030293327955121502656649705514156135036757982553958894014084528120072080200153571225856457512968468420907499520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (36935915768483088108071091827645979119041255025227351677084222474070121207822326350973372836961175354435741431434650435788271508832694336745111552000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-113243128683581506008856906107615348729339448234130882087219469817197050263547937343459741631027374362266159209228975288370248022324871856810696569742361 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 387301148128529225960087531842657102007278030293327955121502656649705514156135036757982553958894014084528120072080200153571225856457512968468420907499520) * (36935915768483088108071091827645979119041255025227351677084222474070121207822326350973372836961175354435741431434650435788271508832694336745111552000000000000000000000 : Int) = (40404345419145396946747772457040319582871997972764947781482217415258812465444465850639322523256469604186374287353219609523991061837574988441015384428968479531341377847 : Int) * 387301148128529225960087531842657102007278030293327955121502656649705514156135036757982553958894014084528120072080200153571225856457512968468420907499520 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G036082P03LogY * q11EdgeS003G036082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G036082P03LogY) * q11EdgeS003G036082P03LogP6) / ((1 : Rat) - (q11EdgeS003G036082P03LogY ^ 2))))) + ((q11EdgeS003G036082P03LogUp - q11EdgeS003G036082P03LogDown) / q11EdgeS003G036082P03LogDown)) + ((q11EdgeS003G036082P03LogK : Rat) * L2.hi)) = N3.frac (40404345419145396946747772457040319582871997972764947781482217415258812465444465850639322523256469604186374287353219609523991061837574988441015384428968479531341377847) (36935915768483088108071091827645979119041255025227351677084222474070121207822326350973372836961175354435741431434650435788271508832694336745111552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (36935915768483088108071091827645979119041255025227351677084222474070121207822326350973372836961175354435741431434650435788271508832694336745111552000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1202760150237 : Int) * 36935915768483088108071091827645979119041255025227351677084222474070121207822326350973372836961175354435741431434650435788271508832694336745111552000000000000000000000 ≤ (40404345417182323425763247176153228717562779023787043849115926790450977024716662780998615198368261343547172139609824195991277488973669822772657345503690671729433185993 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28005866777350098951571161978455322370800078309087870880690180782614138026684494989701993101293904629248934659281004312987485480084471681001927264815947380997192941568 rfl
  have hInt115 : (40404345417182323425763247176153228717562779023787043849115926790450977024716662780998615198368261343547172139609824195991277488973669822772657345503690671729433185993 : Int) * 1099511627776 < ((1202760150237 : Int)+1) * 36935915768483088108071091827645979119041255025227351677084222474070121207822326350973372836961175354435741431434650435788271508832694336745111552000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8930048991132989156499929849190656748241176716139480796394041691455983181137831361271379735667270725186806772153646122800786028748222655743184287184052619002807058431 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G036082P03LogY * q11EdgeS003G036082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G036082P03LogY) * q11EdgeS003G036082P03LogP6) / ((1 : Rat) - (q11EdgeS003G036082P03LogY ^ 2))))) + ((q11EdgeS003G036082P03LogK : Rat) * L2.lo))) = N3.frac (1202760150237) 1099511627776 := root129_rdn_cert (1202760150237 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (36935915768483088108071091827645979119041255025227351677084222474070121207822326350973372836961175354435741431434650435788271508832694336745111552000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1202760150297 : Int)-1) * 36935915768483088108071091827645979119041255025227351677084222474070121207822326350973372836961175354435741431434650435788271508832694336745111552000000000000000000000 < (40404345419145396946747772457040319582871997972764947781482217415258812465444465850639322523256469604186374287353219609523991061837574988441015384428968479531341377847 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7208998938506986270165642728702250517245075953285738286272287446246106006190838542113337604083382420796126491203187727440617279066804168947717786100895965297636278271 rfl
  have hInt119 : (40404345419145396946747772457040319582871997972764947781482217415258812465444465850639322523256469604186374287353219609523991061837574988441015384428968479531341377847 : Int) * 1099511627776 ≤ (1202760150297 : Int) * 36935915768483088108071091827645979119041255025227351677084222474070121207822326350973372836961175354435741431434650435788271508832694336745111552000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29726916829976101837905449098943728601796179071941613390811935027824015201631487808860035232877792933639614940231462708347654229765890167797393765899104034702363721728 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G036082P03LogY * q11EdgeS003G036082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G036082P03LogY) * q11EdgeS003G036082P03LogP6) / ((1 : Rat) - (q11EdgeS003G036082P03LogY ^ 2))))) + ((q11EdgeS003G036082P03LogUp - q11EdgeS003G036082P03LogDown) / q11EdgeS003G036082P03LogDown)) + ((q11EdgeS003G036082P03LogK : Rat) * L2.hi))) = N3.frac (1202760150297) 1099511627776 := root129_rup_cert (1202760150297 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G036082P03LogPositive.lo = N3.frac (1202760150237) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G036082P03LogPositive.hi = N3.frac (1202760150297) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1202760150237 : Int) * 1099511627776 = (1202760150237 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G036082P03LogY * q11EdgeS003G036082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G036082P03LogY) * q11EdgeS003G036082P03LogP6) / ((1 : Rat) - (q11EdgeS003G036082P03LogY ^ 2))))) + ((q11EdgeS003G036082P03LogK : Rat) * L2.lo))) = q11EdgeS003G036082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1202760150297 : Int) * 1099511627776 = (1202760150297 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G036082P03LogY * q11EdgeS003G036082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G036082P03LogY) * q11EdgeS003G036082P03LogP6) / ((1 : Rat) - (q11EdgeS003G036082P03LogY ^ 2))))) + ((q11EdgeS003G036082P03LogUp - q11EdgeS003G036082P03LogDown) / q11EdgeS003G036082P03LogDown)) + ((q11EdgeS003G036082P03LogK : Rat) * L2.hi))) = q11EdgeS003G036082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G036082P03LogValue : QI := ⟨((1202760150237 : Rat) / 1099511627776), ((1202760150297 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G036082P03LogValue_exact : logI q11EdgeS003G036082P03LogArgument = q11EdgeS003G036082P03LogValue := by
  refine q11LogI082_exact q11EdgeS003G036082P03LogArgument q11EdgeS003G036082P03LogK q11EdgeS003G036082P03LogPositive q11EdgeS003G036082P03LogValue q11EdgeS003G036082P03LogK_exact q11EdgeS003G036082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082P03LogArgument = N3.frac (1260297056842519925662656768551121422161) (422081636770153690859708063955001562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (422081636770153690859708063955001562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 422081636770153690859708063955001562499 rfl
  have hInt7 : (0 : Int) * 422081636770153690859708063955001562500 < (1260297056842519925662656768551121422161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1260297056842519925662656768551121422160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G036082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G036082P03LogPositive.lo = N3.frac (1202760150237) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G036082P03LogPositive.hi = N3.frac (1202760150297) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G036082P03LogValue.lo = N3.frac (1202760150237) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G036082P03LogValue.hi = N3.frac (1202760150297) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1202760150237 : Int) * 1099511627776 = (1202760150237 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G036082P03LogPositive.lo = q11EdgeS003G036082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1202760150297 : Int) * 1099511627776 = (1202760150297 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G036082P03LogPositive.hi = q11EdgeS003G036082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G036082P03AtanMagnitude : Rat := ((34007400065514752631 : Rat) / 10187924107812500000)
def q11EdgeS003G036082P03AtanReduced : Rat := ((10187924107812500000 : Rat) / 34007400065514752631)
def q11EdgeS003G036082P03AtanRatio : Rat := ((6744296365735247369 : Rat) / 146217524369871510524)
def q11EdgeS003G036082P03AtanDown : Rat := ((25357535997 : Rat) / 549755813888)
def q11EdgeS003G036082P03AtanUp : Rat := ((50715071995 : Rat) / 1099511627776)
def q11EdgeS003G036082P03AtanIndex : Nat := 1
theorem q11EdgeS003G036082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G036082P03AtanArgument = q11EdgeS003G036082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G036082P03AtanArgument = N3.frac (34007400065514752631) (10187924107812500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10187924107812500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10187924107812499999 rfl
  have hInt5 : (0 : Int) * 10187924107812500000 ≤ (34007400065514752631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34007400065514752631 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G036082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G036082P03AtanMagnitude = N3.frac (34007400065514752631) (10187924107812500000) := rfl
  have hInt8 : (10187924107812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10187924107812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34007400065514752631 : Int) * 10187924107812500000 = (34007400065514752631 : Int) * 10187924107812500000 := rfl
  have hBridge11 : q11EdgeS003G036082P03AtanArgument = q11EdgeS003G036082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G036082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G036082P03AtanMagnitude = q11EdgeS003G036082P03AtanReduced := by
  have hBridge1 : q11EdgeS003G036082P03AtanMagnitude = N3.frac (34007400065514752631) (10187924107812500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10187924107812500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10187924107812499999 rfl
  have hInt5 : (1 : Int) * 10187924107812500000 < (34007400065514752631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23819475957702252630 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G036082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (10187924107812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34007400065514752631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34007400065514752631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 10187924107812500000 * (34007400065514752631 : Int) = (10187924107812500000 : Int) * 1 * (34007400065514752631 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G036082P03AtanMagnitude) = N3.frac (10187924107812500000) (34007400065514752631) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G036082P03AtanReduced = N3.frac (10187924107812500000) (34007400065514752631) := rfl
  have hInt14 : (34007400065514752631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34007400065514752631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (10187924107812500000 : Int) * 34007400065514752631 = (10187924107812500000 : Int) * 34007400065514752631 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G036082P03AtanMagnitude) = q11EdgeS003G036082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G036082P03AtanIndex_exact : atIdx q11EdgeS003G036082P03AtanReduced = q11EdgeS003G036082P03AtanIndex := by
  have hBridge1 : q11EdgeS003G036082P03AtanReduced = N3.frac (10187924107812500000) (34007400065514752631) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (34007400065514752631 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34007400065514752630 rfl
  have hInt12 : (1 : Int) * 34007400065514752631 ≤ (10187924107812500000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47495992796985247369 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G036082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (34007400065514752631 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34007400065514752630 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (10187924107812500000 : Int) * 8 < (3 : Int) * 34007400065514752631 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20518807334044257892 rfl
  have hBridge25 : q11EdgeS003G036082P03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G036082P03AtanIndex]
theorem q11EdgeS003G036082P03AtanRatio_exact : (q11EdgeS003G036082P03AtanReduced - (q11EdgeS003G036082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G036082P03AtanReduced * ((q11EdgeS003G036082P03AtanIndex : Rat) / 4)) = q11EdgeS003G036082P03AtanRatio := by
  have hBridge1 : q11EdgeS003G036082P03AtanReduced = N3.frac (10187924107812500000) (34007400065514752631) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G036082P03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G036082P03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G036082P03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G036082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34007400065514752631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (136029600262059010524 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((10187924107812500000 : Int) * 4 - (1 : Int) * 34007400065514752631) * (136029600262059010524 : Int) = (6744296365735247369 : Int) * 34007400065514752631 * 4 := rfl
  have hBridge16 : (q11EdgeS003G036082P03AtanReduced - ((q11EdgeS003G036082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (6744296365735247369) (136029600262059010524) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34007400065514752631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34007400065514752631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10187924107812500000 : Int) * (1 : Int) * (34007400065514752631 : Int) = (2546981026953125000 : Int) * 34007400065514752631 * 4 := rfl
  have hBridge22 : (q11EdgeS003G036082P03AtanReduced * ((q11EdgeS003G036082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (2546981026953125000) (34007400065514752631) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (34007400065514752631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34007400065514752631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 34007400065514752631 + (2546981026953125000 : Int) * 1) * (34007400065514752631 : Int) = (36554381092467877631 : Int) * 1 * 34007400065514752631 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G036082P03AtanReduced * ((q11EdgeS003G036082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (36554381092467877631) (34007400065514752631) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (136029600262059010524 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (34007400065514752631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (146217524369871510524 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (36554381092467877631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (6744296365735247369 : Int) * 34007400065514752631 * (146217524369871510524 : Int) = (6744296365735247369 : Int) * 136029600262059010524 * (36554381092467877631 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G036082P03AtanReduced - ((q11EdgeS003G036082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G036082P03AtanReduced * ((q11EdgeS003G036082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (6744296365735247369) (146217524369871510524) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G036082P03AtanRatio = N3.frac (6744296365735247369) (146217524369871510524) := rfl
  have hInt35 : (146217524369871510524 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (146217524369871510524 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (6744296365735247369 : Int) * 146217524369871510524 = (6744296365735247369 : Int) * 146217524369871510524 := rfl
  have hBridge38 : ((q11EdgeS003G036082P03AtanReduced - ((q11EdgeS003G036082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G036082P03AtanReduced * ((q11EdgeS003G036082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G036082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G036082P03AtanDown_exact : rdn q11EdgeS003G036082P03AtanRatio = q11EdgeS003G036082P03AtanDown := by
  have hBridge1 : q11EdgeS003G036082P03AtanRatio = N3.frac (6744296365735247369) (146217524369871510524) := rfl
  have hInt2 : 0 < (146217524369871510524 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (50715071994 : Int) * 146217524369871510524 ≤ (6744296365735247369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90839724993022656488 rfl
  have hInt4 : (6744296365735247369 : Int) * 1099511627776 < ((50715071994 : Int)+1) * 146217524369871510524 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55377799376848854035 rfl
  have hBridge5 : (rdn q11EdgeS003G036082P03AtanRatio) = N3.frac (50715071994) 1099511627776 := root129_rdn_cert (50715071994 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G036082P03AtanDown = N3.frac (25357535997) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (50715071994 : Int) * 549755813888 = (25357535997 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G036082P03AtanRatio) = q11EdgeS003G036082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G036082P03AtanUp_exact : rup q11EdgeS003G036082P03AtanRatio = q11EdgeS003G036082P03AtanUp := by
  have hBridge1 : q11EdgeS003G036082P03AtanRatio = N3.frac (6744296365735247369) (146217524369871510524) := rfl
  have hInt2 : 0 < (146217524369871510524 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((50715071995 : Int)-1) * 146217524369871510524 < (6744296365735247369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90839724993022656487 rfl
  have hInt4 : (6744296365735247369 : Int) * 1099511627776 ≤ (50715071995 : Int) * 146217524369871510524 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55377799376848854036 rfl
  have hBridge5 : (rup q11EdgeS003G036082P03AtanRatio) = N3.frac (50715071995) 1099511627776 := root129_rup_cert (50715071995 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G036082P03AtanUp = N3.frac (50715071995) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (50715071995 : Int) * 1099511627776 = (50715071995 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G036082P03AtanRatio) = q11EdgeS003G036082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G036082P03AtanH0 : Rat := ((970177797118001672650269902082899021265957312243332059616766281480618126931424943407127906136731489546271721222664869093 : Rat) / (385 * 2 ^ 390))
def q11EdgeS003G036082P03AtanH1 : Rat := ((3208229896531953263492182255743750275529048181454743357389163838672836613296048463855470628535049 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS003G036082P03AtanH2 : Rat := ((2122512812371222376672888345599122970258124348691124177966869780490014293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS003G036082P03AtanH3 : Rat := ((1003122615476906016511547760922579446528452625975 : Rat) / (77 * 2 ^ 156))
def q11EdgeS003G036082P03AtanH4 : Rat := ((3318758962253677873385903 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G036082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G036082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G036082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G036082P03AtanP1 : Rat := ((643004631839150784009 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G036082P03AtanP2 : Rat := ((413454956566601842154309529660919370112081 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G036082P03AtanP3 : Rat := ((265853452129179895393623022848135522072691601404398213352512729 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G036082P03AtanP4 : Rat := ((170945001109490615755895631125329317690348861829015836961162206429047907830502150561 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G036082P03AtanP5 : Rat := ((109918427503151235685530881428442479697762502039805593834907719166892363264629897953569297918423709179049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G036082P03AtanP6 : Rat := ((70678058009002146255474604195610787290843093819879412125335038674465880908755025834831491147924446250482662458971778107027441 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G036082P03AtanH6_exact : hsum (-q11EdgeS003G036082P03AtanDown ^ 2) 6 0 = q11EdgeS003G036082P03AtanH6 := by
  have hBridge1 : q11EdgeS003G036082P03AtanDown = N3.frac (25357535997) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25357535997 : Int) * (25357535997 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (643004631839150784009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G036082P03AtanDown * q11EdgeS003G036082P03AtanDown) = N3.frac (643004631839150784009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P03AtanDown ^ 2) = (q11EdgeS003G036082P03AtanDown * q11EdgeS003G036082P03AtanDown) := pow_two q11EdgeS003G036082P03AtanDown
  have hBridge8 : (q11EdgeS003G036082P03AtanDown ^ 2) = N3.frac (643004631839150784009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P03AtanDown ^ 2)) = N3.frac (-643004631839150784009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (643004631839150784009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G036082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G036082P03AtanH5_exact : hsum (-q11EdgeS003G036082P03AtanDown ^ 2) 5 1 = q11EdgeS003G036082P03AtanH5 := by
  have hBridge1 : q11EdgeS003G036082P03AtanDown = N3.frac (25357535997) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25357535997 : Int) * (25357535997 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (643004631839150784009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G036082P03AtanDown * q11EdgeS003G036082P03AtanDown) = N3.frac (643004631839150784009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P03AtanDown ^ 2) = (q11EdgeS003G036082P03AtanDown * q11EdgeS003G036082P03AtanDown) := pow_two q11EdgeS003G036082P03AtanDown
  have hBridge8 : (q11EdgeS003G036082P03AtanDown ^ 2) = N3.frac (643004631839150784009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P03AtanDown ^ 2)) = N3.frac (-643004631839150784009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (643004631839150784009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-643004631839150784009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G036082P03AtanDown ^ 2)) * q11EdgeS003G036082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G036082P03AtanDown ^ 2)) * q11EdgeS003G036082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G036082P03AtanDown ^ 2)) * q11EdgeS003G036082P03AtanH6)) = q11EdgeS003G036082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082P03AtanDown ^ 2) 5 0 q11EdgeS003G036082P03AtanH6 q11EdgeS003G036082P03AtanH5 q11EdgeS003G036082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4cff7c5693db3c7e : q11EdgeS003G036082P03AtanH4 = N3.frac (3318758962253677873385903) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G036082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P03AtanH4_exact : hsum (-q11EdgeS003G036082P03AtanDown ^ 2) 4 2 = q11EdgeS003G036082P03AtanH4 := by
  have hBridge1 : q11EdgeS003G036082P03AtanDown = N3.frac (25357535997) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25357535997 : Int) * (25357535997 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (643004631839150784009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G036082P03AtanDown * q11EdgeS003G036082P03AtanDown) = N3.frac (643004631839150784009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P03AtanDown ^ 2) = (q11EdgeS003G036082P03AtanDown * q11EdgeS003G036082P03AtanDown) := pow_two q11EdgeS003G036082P03AtanDown
  have hBridge8 : (q11EdgeS003G036082P03AtanDown ^ 2) = N3.frac (643004631839150784009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P03AtanDown ^ 2)) = N3.frac (-643004631839150784009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (643004631839150784009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P03AtanH4 = N3.frac (3318758962253677873385903) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4cff7c5693db3c7e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-643004631839150784009 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-643004631839150784009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G036082P03AtanDown ^ 2)) * q11EdgeS003G036082P03AtanH5) = N3.frac (-643004631839150784009) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-643004631839150784009 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3318758962253677873385903 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G036082P03AtanDown ^ 2)) * q11EdgeS003G036082P03AtanH5)) = N3.frac (3318758962253677873385903) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3318758962253677873385903 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3318758962253677873385903 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G036082P03AtanDown ^ 2)) * q11EdgeS003G036082P03AtanH5)) = q11EdgeS003G036082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082P03AtanDown ^ 2) 4 1 q11EdgeS003G036082P03AtanH5 q11EdgeS003G036082P03AtanH4 q11EdgeS003G036082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f4ff160e20666c45 : q11EdgeS003G036082P03AtanH3 = N3.frac (1003122615476906016511547760922579446528452625975) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G036082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P03AtanH3_exact : hsum (-q11EdgeS003G036082P03AtanDown ^ 2) 3 3 = q11EdgeS003G036082P03AtanH3 := by
  have hBridge1 : q11EdgeS003G036082P03AtanDown = N3.frac (25357535997) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25357535997 : Int) * (25357535997 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (643004631839150784009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G036082P03AtanDown * q11EdgeS003G036082P03AtanDown) = N3.frac (643004631839150784009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P03AtanDown ^ 2) = (q11EdgeS003G036082P03AtanDown * q11EdgeS003G036082P03AtanDown) := pow_two q11EdgeS003G036082P03AtanDown
  have hBridge8 : (q11EdgeS003G036082P03AtanDown ^ 2) = N3.frac (643004631839150784009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P03AtanDown ^ 2)) = N3.frac (-643004631839150784009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (643004631839150784009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P03AtanH3 = N3.frac (1003122615476906016511547760922579446528452625975) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f4ff160e20666c45
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082P03AtanH4 = N3.frac (3318758962253677873385903) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4cff7c5693db3c7e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-643004631839150784009 : Int) * (3318758962253677873385903 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-237108598298534250497937367123589926428713903 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082P03AtanDown ^ 2)) * q11EdgeS003G036082P03AtanH4) = N3.frac (-237108598298534250497937367123589926428713903) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-237108598298534250497937367123589926428713903 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1003122615476906016511547760922579446528452625975 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G036082P03AtanDown ^ 2)) * q11EdgeS003G036082P03AtanH4)) = N3.frac (1003122615476906016511547760922579446528452625975) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1003122615476906016511547760922579446528452625975 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1003122615476906016511547760922579446528452625975 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G036082P03AtanDown ^ 2)) * q11EdgeS003G036082P03AtanH4)) = q11EdgeS003G036082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082P03AtanDown ^ 2) 3 2 q11EdgeS003G036082P03AtanH4 q11EdgeS003G036082P03AtanH3 q11EdgeS003G036082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c2b81ce6ce648bc5 : q11EdgeS003G036082P03AtanH2 = N3.frac (2122512812371222376672888345599122970258124348691124177966869780490014293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G036082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P03AtanH2_exact : hsum (-q11EdgeS003G036082P03AtanDown ^ 2) 2 4 = q11EdgeS003G036082P03AtanH2 := by
  have hBridge1 : q11EdgeS003G036082P03AtanDown = N3.frac (25357535997) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25357535997 : Int) * (25357535997 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (643004631839150784009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G036082P03AtanDown * q11EdgeS003G036082P03AtanDown) = N3.frac (643004631839150784009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P03AtanDown ^ 2) = (q11EdgeS003G036082P03AtanDown * q11EdgeS003G036082P03AtanDown) := pow_two q11EdgeS003G036082P03AtanDown
  have hBridge8 : (q11EdgeS003G036082P03AtanDown ^ 2) = N3.frac (643004631839150784009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P03AtanDown ^ 2)) = N3.frac (-643004631839150784009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (643004631839150784009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P03AtanH2 = N3.frac (2122512812371222376672888345599122970258124348691124177966869780490014293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c2b81ce6ce648bc5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082P03AtanH3 = N3.frac (1003122615476906016511547760922579446528452625975) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f4ff160e20666c45
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-643004631839150784009 : Int) * (1003122615476906016511547760922579446528452625975 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-645012488054253971403291996440173819363442947470976204637536088033775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082P03AtanDown ^ 2)) * q11EdgeS003G036082P03AtanH3) = N3.frac (-645012488054253971403291996440173819363442947470976204637536088033775) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-645012488054253971403291996440173819363442947470976204637536088033775 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2122512812371222376672888345599122970258124348691124177966869780490014293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G036082P03AtanDown ^ 2)) * q11EdgeS003G036082P03AtanH3)) = N3.frac (2122512812371222376672888345599122970258124348691124177966869780490014293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2122512812371222376672888345599122970258124348691124177966869780490014293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2122512812371222376672888345599122970258124348691124177966869780490014293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G036082P03AtanDown ^ 2)) * q11EdgeS003G036082P03AtanH3)) = q11EdgeS003G036082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082P03AtanDown ^ 2) 2 3 q11EdgeS003G036082P03AtanH3 q11EdgeS003G036082P03AtanH2 q11EdgeS003G036082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a597248cd3503b27 : q11EdgeS003G036082P03AtanH1 = N3.frac (3208229896531953263492182255743750275529048181454743357389163838672836613296048463855470628535049) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G036082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P03AtanH1_exact : hsum (-q11EdgeS003G036082P03AtanDown ^ 2) 1 5 = q11EdgeS003G036082P03AtanH1 := by
  have hBridge1 : q11EdgeS003G036082P03AtanDown = N3.frac (25357535997) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25357535997 : Int) * (25357535997 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (643004631839150784009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G036082P03AtanDown * q11EdgeS003G036082P03AtanDown) = N3.frac (643004631839150784009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P03AtanDown ^ 2) = (q11EdgeS003G036082P03AtanDown * q11EdgeS003G036082P03AtanDown) := pow_two q11EdgeS003G036082P03AtanDown
  have hBridge8 : (q11EdgeS003G036082P03AtanDown ^ 2) = N3.frac (643004631839150784009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P03AtanDown ^ 2)) = N3.frac (-643004631839150784009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (643004631839150784009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P03AtanH1 = N3.frac (3208229896531953263492182255743750275529048181454743357389163838672836613296048463855470628535049) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a597248cd3503b27
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082P03AtanH2 = N3.frac (2122512812371222376672888345599122970258124348691124177966869780490014293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c2b81ce6ce648bc5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-643004631839150784009 : Int) * (2122512812371222376672888345599122970258124348691124177966869780490014293 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-1364785569492638369901952350100903107558472206897157471334734780349507059580996109166565840637 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082P03AtanDown ^ 2)) * q11EdgeS003G036082P03AtanH2) = N3.frac (-1364785569492638369901952350100903107558472206897157471334734780349507059580996109166565840637) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-1364785569492638369901952350100903107558472206897157471334734780349507059580996109166565840637 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3208229896531953263492182255743750275529048181454743357389163838672836613296048463855470628535049 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G036082P03AtanDown ^ 2)) * q11EdgeS003G036082P03AtanH2)) = N3.frac (3208229896531953263492182255743750275529048181454743357389163838672836613296048463855470628535049) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3208229896531953263492182255743750275529048181454743357389163838672836613296048463855470628535049 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3208229896531953263492182255743750275529048181454743357389163838672836613296048463855470628535049 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G036082P03AtanDown ^ 2)) * q11EdgeS003G036082P03AtanH2)) = q11EdgeS003G036082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082P03AtanDown ^ 2) 1 4 q11EdgeS003G036082P03AtanH2 q11EdgeS003G036082P03AtanH1 q11EdgeS003G036082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_86086e7bd722f1f0 : q11EdgeS003G036082P03AtanH0 = N3.frac (970177797118001672650269902082899021265957312243332059616766281480618126931424943407127906136731489546271721222664869093) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G036082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P03AtanH0_exact : hsum (-q11EdgeS003G036082P03AtanDown ^ 2) 0 6 = q11EdgeS003G036082P03AtanH0 := by
  have hBridge1 : q11EdgeS003G036082P03AtanDown = N3.frac (25357535997) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25357535997 : Int) * (25357535997 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (643004631839150784009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G036082P03AtanDown * q11EdgeS003G036082P03AtanDown) = N3.frac (643004631839150784009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P03AtanDown ^ 2) = (q11EdgeS003G036082P03AtanDown * q11EdgeS003G036082P03AtanDown) := pow_two q11EdgeS003G036082P03AtanDown
  have hBridge8 : (q11EdgeS003G036082P03AtanDown ^ 2) = N3.frac (643004631839150784009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P03AtanDown ^ 2)) = N3.frac (-643004631839150784009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (643004631839150784009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P03AtanH0 = N3.frac (970177797118001672650269902082899021265957312243332059616766281480618126931424943407127906136731489546271721222664869093) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_86086e7bd722f1f0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082P03AtanH1 = N3.frac (3208229896531953263492182255743750275529048181454743357389163838672836613296048463855470628535049) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a597248cd3503b27
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-643004631839150784009 : Int) * (3208229896531953263492182255743750275529048181454743357389163838672836613296048463855470628535049 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-687635561158295140285645984639622891207463380936546281479667999996457518266326058119614383632831843203592458495077147 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082P03AtanDown ^ 2)) * q11EdgeS003G036082P03AtanH1) = N3.frac (-687635561158295140285645984639622891207463380936546281479667999996457518266326058119614383632831843203592458495077147) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-687635561158295140285645984639622891207463380936546281479667999996457518266326058119614383632831843203592458495077147 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970177797118001672650269902082899021265957312243332059616766281480618126931424943407127906136731489546271721222664869093 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G036082P03AtanDown ^ 2)) * q11EdgeS003G036082P03AtanH1)) = N3.frac (970177797118001672650269902082899021265957312243332059616766281480618126931424943407127906136731489546271721222664869093) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970177797118001672650269902082899021265957312243332059616766281480618126931424943407127906136731489546271721222664869093 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970177797118001672650269902082899021265957312243332059616766281480618126931424943407127906136731489546271721222664869093 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G036082P03AtanDown ^ 2)) * q11EdgeS003G036082P03AtanH1)) = q11EdgeS003G036082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082P03AtanDown ^ 2) 0 5 q11EdgeS003G036082P03AtanH1 q11EdgeS003G036082P03AtanH0 q11EdgeS003G036082P03AtanH1_exact hBridge33
theorem q11EdgeS003G036082P03AtanP0_exact : (q11EdgeS003G036082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G036082P03AtanP0 := by
  have hBridge1 : q11EdgeS003G036082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G036082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_252a87bf54140926 : q11EdgeS003G036082P03AtanP1 = N3.frac (643004631839150784009) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G036082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P03AtanP1_exact : (q11EdgeS003G036082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G036082P03AtanP1 := by
  have hBridge1 : q11EdgeS003G036082P03AtanP1 = N3.frac (643004631839150784009) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_252a87bf54140926
  have hBridge2 : q11EdgeS003G036082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G036082P03AtanDown = N3.frac (25357535997) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25357535997 : Int) * (25357535997 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (643004631839150784009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G036082P03AtanDown * q11EdgeS003G036082P03AtanDown) = N3.frac (643004631839150784009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P03AtanDown ^ 2) = (q11EdgeS003G036082P03AtanDown * q11EdgeS003G036082P03AtanDown) := pow_two q11EdgeS003G036082P03AtanDown
  have hBridge10 : (q11EdgeS003G036082P03AtanDown ^ 2) = N3.frac (643004631839150784009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (643004631839150784009 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (643004631839150784009 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P03AtanP0 * (q11EdgeS003G036082P03AtanDown ^ 2)) = N3.frac (643004631839150784009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (643004631839150784009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (643004631839150784009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082P03AtanP0 * (q11EdgeS003G036082P03AtanDown ^ 2)) = q11EdgeS003G036082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P03AtanDown ^ 2) 0 q11EdgeS003G036082P03AtanP0 q11EdgeS003G036082P03AtanP1 q11EdgeS003G036082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_648584769a568a64 : q11EdgeS003G036082P03AtanP2 = N3.frac (413454956566601842154309529660919370112081) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G036082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P03AtanP2_exact : (q11EdgeS003G036082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G036082P03AtanP2 := by
  have hBridge1 : q11EdgeS003G036082P03AtanP2 = N3.frac (413454956566601842154309529660919370112081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_648584769a568a64
  have hBridge2 : q11EdgeS003G036082P03AtanP1 = N3.frac (643004631839150784009) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_252a87bf54140926
  have hBridge3 : q11EdgeS003G036082P03AtanDown = N3.frac (25357535997) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25357535997 : Int) * (25357535997 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (643004631839150784009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G036082P03AtanDown * q11EdgeS003G036082P03AtanDown) = N3.frac (643004631839150784009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P03AtanDown ^ 2) = (q11EdgeS003G036082P03AtanDown * q11EdgeS003G036082P03AtanDown) := pow_two q11EdgeS003G036082P03AtanDown
  have hBridge10 : (q11EdgeS003G036082P03AtanDown ^ 2) = N3.frac (643004631839150784009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (643004631839150784009 : Int) * (643004631839150784009 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (413454956566601842154309529660919370112081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P03AtanP1 * (q11EdgeS003G036082P03AtanDown ^ 2)) = N3.frac (413454956566601842154309529660919370112081) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (413454956566601842154309529660919370112081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (413454956566601842154309529660919370112081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082P03AtanP1 * (q11EdgeS003G036082P03AtanDown ^ 2)) = q11EdgeS003G036082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P03AtanDown ^ 2) 1 q11EdgeS003G036082P03AtanP1 q11EdgeS003G036082P03AtanP2 q11EdgeS003G036082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2e5f7ada30c98187 : q11EdgeS003G036082P03AtanP3 = N3.frac (265853452129179895393623022848135522072691601404398213352512729) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G036082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P03AtanP3_exact : (q11EdgeS003G036082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G036082P03AtanP3 := by
  have hBridge1 : q11EdgeS003G036082P03AtanP3 = N3.frac (265853452129179895393623022848135522072691601404398213352512729) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2e5f7ada30c98187
  have hBridge2 : q11EdgeS003G036082P03AtanP2 = N3.frac (413454956566601842154309529660919370112081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_648584769a568a64
  have hBridge3 : q11EdgeS003G036082P03AtanDown = N3.frac (25357535997) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25357535997 : Int) * (25357535997 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (643004631839150784009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G036082P03AtanDown * q11EdgeS003G036082P03AtanDown) = N3.frac (643004631839150784009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P03AtanDown ^ 2) = (q11EdgeS003G036082P03AtanDown * q11EdgeS003G036082P03AtanDown) := pow_two q11EdgeS003G036082P03AtanDown
  have hBridge10 : (q11EdgeS003G036082P03AtanDown ^ 2) = N3.frac (643004631839150784009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (413454956566601842154309529660919370112081 : Int) * (643004631839150784009 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (265853452129179895393623022848135522072691601404398213352512729 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P03AtanP2 * (q11EdgeS003G036082P03AtanDown ^ 2)) = N3.frac (265853452129179895393623022848135522072691601404398213352512729) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (265853452129179895393623022848135522072691601404398213352512729 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (265853452129179895393623022848135522072691601404398213352512729 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082P03AtanP2 * (q11EdgeS003G036082P03AtanDown ^ 2)) = q11EdgeS003G036082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P03AtanDown ^ 2) 2 q11EdgeS003G036082P03AtanP2 q11EdgeS003G036082P03AtanP3 q11EdgeS003G036082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4f653d1ed0c189d3 : q11EdgeS003G036082P03AtanP4 = N3.frac (170945001109490615755895631125329317690348861829015836961162206429047907830502150561) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G036082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P03AtanP4_exact : (q11EdgeS003G036082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G036082P03AtanP4 := by
  have hBridge1 : q11EdgeS003G036082P03AtanP4 = N3.frac (170945001109490615755895631125329317690348861829015836961162206429047907830502150561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4f653d1ed0c189d3
  have hBridge2 : q11EdgeS003G036082P03AtanP3 = N3.frac (265853452129179895393623022848135522072691601404398213352512729) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2e5f7ada30c98187
  have hBridge3 : q11EdgeS003G036082P03AtanDown = N3.frac (25357535997) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25357535997 : Int) * (25357535997 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (643004631839150784009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G036082P03AtanDown * q11EdgeS003G036082P03AtanDown) = N3.frac (643004631839150784009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P03AtanDown ^ 2) = (q11EdgeS003G036082P03AtanDown * q11EdgeS003G036082P03AtanDown) := pow_two q11EdgeS003G036082P03AtanDown
  have hBridge10 : (q11EdgeS003G036082P03AtanDown ^ 2) = N3.frac (643004631839150784009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (265853452129179895393623022848135522072691601404398213352512729 : Int) * (643004631839150784009 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (170945001109490615755895631125329317690348861829015836961162206429047907830502150561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P03AtanP3 * (q11EdgeS003G036082P03AtanDown ^ 2)) = N3.frac (170945001109490615755895631125329317690348861829015836961162206429047907830502150561) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (170945001109490615755895631125329317690348861829015836961162206429047907830502150561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (170945001109490615755895631125329317690348861829015836961162206429047907830502150561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082P03AtanP3 * (q11EdgeS003G036082P03AtanDown ^ 2)) = q11EdgeS003G036082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P03AtanDown ^ 2) 3 q11EdgeS003G036082P03AtanP3 q11EdgeS003G036082P03AtanP4 q11EdgeS003G036082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ffb8fd0498bb9b3d : q11EdgeS003G036082P03AtanP5 = N3.frac (109918427503151235685530881428442479697762502039805593834907719166892363264629897953569297918423709179049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G036082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P03AtanP5_exact : (q11EdgeS003G036082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G036082P03AtanP5 := by
  have hBridge1 : q11EdgeS003G036082P03AtanP5 = N3.frac (109918427503151235685530881428442479697762502039805593834907719166892363264629897953569297918423709179049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ffb8fd0498bb9b3d
  have hBridge2 : q11EdgeS003G036082P03AtanP4 = N3.frac (170945001109490615755895631125329317690348861829015836961162206429047907830502150561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4f653d1ed0c189d3
  have hBridge3 : q11EdgeS003G036082P03AtanDown = N3.frac (25357535997) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25357535997 : Int) * (25357535997 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (643004631839150784009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G036082P03AtanDown * q11EdgeS003G036082P03AtanDown) = N3.frac (643004631839150784009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P03AtanDown ^ 2) = (q11EdgeS003G036082P03AtanDown * q11EdgeS003G036082P03AtanDown) := pow_two q11EdgeS003G036082P03AtanDown
  have hBridge10 : (q11EdgeS003G036082P03AtanDown ^ 2) = N3.frac (643004631839150784009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (170945001109490615755895631125329317690348861829015836961162206429047907830502150561 : Int) * (643004631839150784009 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (109918427503151235685530881428442479697762502039805593834907719166892363264629897953569297918423709179049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P03AtanP4 * (q11EdgeS003G036082P03AtanDown ^ 2)) = N3.frac (109918427503151235685530881428442479697762502039805593834907719166892363264629897953569297918423709179049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (109918427503151235685530881428442479697762502039805593834907719166892363264629897953569297918423709179049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (109918427503151235685530881428442479697762502039805593834907719166892363264629897953569297918423709179049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082P03AtanP4 * (q11EdgeS003G036082P03AtanDown ^ 2)) = q11EdgeS003G036082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P03AtanDown ^ 2) 4 q11EdgeS003G036082P03AtanP4 q11EdgeS003G036082P03AtanP5 q11EdgeS003G036082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a3fd0dc0ccbd9295 : q11EdgeS003G036082P03AtanP6 = N3.frac (70678058009002146255474604195610787290843093819879412125335038674465880908755025834831491147924446250482662458971778107027441) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G036082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P03AtanP6_exact : (q11EdgeS003G036082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G036082P03AtanP6 := by
  have hBridge1 : q11EdgeS003G036082P03AtanP6 = N3.frac (70678058009002146255474604195610787290843093819879412125335038674465880908755025834831491147924446250482662458971778107027441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a3fd0dc0ccbd9295
  have hBridge2 : q11EdgeS003G036082P03AtanP5 = N3.frac (109918427503151235685530881428442479697762502039805593834907719166892363264629897953569297918423709179049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ffb8fd0498bb9b3d
  have hBridge3 : q11EdgeS003G036082P03AtanDown = N3.frac (25357535997) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25357535997 : Int) * (25357535997 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (643004631839150784009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G036082P03AtanDown * q11EdgeS003G036082P03AtanDown) = N3.frac (643004631839150784009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P03AtanDown ^ 2) = (q11EdgeS003G036082P03AtanDown * q11EdgeS003G036082P03AtanDown) := pow_two q11EdgeS003G036082P03AtanDown
  have hBridge10 : (q11EdgeS003G036082P03AtanDown ^ 2) = N3.frac (643004631839150784009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (109918427503151235685530881428442479697762502039805593834907719166892363264629897953569297918423709179049 : Int) * (643004631839150784009 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (70678058009002146255474604195610787290843093819879412125335038674465880908755025834831491147924446250482662458971778107027441 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P03AtanP5 * (q11EdgeS003G036082P03AtanDown ^ 2)) = N3.frac (70678058009002146255474604195610787290843093819879412125335038674465880908755025834831491147924446250482662458971778107027441) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (70678058009002146255474604195610787290843093819879412125335038674465880908755025834831491147924446250482662458971778107027441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (70678058009002146255474604195610787290843093819879412125335038674465880908755025834831491147924446250482662458971778107027441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082P03AtanP5 * (q11EdgeS003G036082P03AtanDown ^ 2)) = q11EdgeS003G036082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P03AtanDown ^ 2) 5 q11EdgeS003G036082P03AtanP5 q11EdgeS003G036082P03AtanP6 q11EdgeS003G036082P03AtanP5_exact hBridge19
def q11EdgeS003G036082P03AtanSeries : QI := ⟨((96658799338193569454596866641961657318006535146385759738085968061864298487934593840770904167663061580037512483955984350386406981361341876077575260974461267 : Rat) / (5005 * 2 ^ 507)), ((96658799340100840304130237969071515107420562024864686815633863493523681384226198523588241722533788905570059107385261437668036705641506103271521625109057197 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS003G036082P03AtanShifted : QI := ⟨((58211800527061272656322693794595879577902339418933802321699263755547345236396873684406744628929127812089002548128917025718517761631381085064338160493285741544555952493283 : Rat) / (477313995361328125 * 2 ^ 507)), ((58211800527243164179085707753068610829106308093901586566169863364198834584785617680734292833878326414690376499785698371634876500999736301565253330266550432555161647820061 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS003G036082P03AtanPositive : QI := ⟨((255934425851615572392813280797623100012492986799923372172542462030123772215679628258510036968908774164284732359777196246559421668755744593170854688106590628418754906706659 : Rat) / (477313995361328125 * 2 ^ 507)), ((255934425851797463916576253251733049895253108699538503448070452595833705123111577412144784249236720090323042762367275340677696170700908779117639753449444942978671471209757 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS003G036082P03AtanValue : QI := ⟨((1407072785519 : Rat) / 1099511627776), ((1407072785521 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c599825325a38c2e : q11EdgeS003G036082P03AtanSeries.lo = N3.frac (96658799338193569454596866641961657318006535146385759738085968061864298487934593840770904167663061580037512483955984350386406981361341876077575260974461267) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G036082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cf8660b17db1fbf5 : q11EdgeS003G036082P03AtanSeries.hi = N3.frac (96658799340100840304130237969071515107420562024864686815633863493523681384226198523588241722533788905570059107385261437668036705641506103271521625109057197) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G036082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P03AtanSeries_exact : atser q11EdgeS003G036082P03AtanRatio = q11EdgeS003G036082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G036082P03AtanRatio q11EdgeS003G036082P03AtanDown q11EdgeS003G036082P03AtanUp q11EdgeS003G036082P03AtanH0 q11EdgeS003G036082P03AtanP6 q11EdgeS003G036082P03AtanSeries
    q11EdgeS003G036082P03AtanDown_exact q11EdgeS003G036082P03AtanUp_exact q11EdgeS003G036082P03AtanH0_exact q11EdgeS003G036082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082P03AtanDown = N3.frac (25357535997) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G036082P03AtanUp = N3.frac (50715071995) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G036082P03AtanH0 = N3.frac (970177797118001672650269902082899021265957312243332059616766281480618126931424943407127906136731489546271721222664869093) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_86086e7bd722f1f0
  have hBridge7 : q11EdgeS003G036082P03AtanP6 = N3.frac (70678058009002146255474604195610787290843093819879412125335038674465880908755025834831491147924446250482662458971778107027441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a3fd0dc0ccbd9295
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (25357535997 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25357535997 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G036082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (25357535997 : Int) * (970177797118001672650269902082899021265957312243332059616766281480618126931424943407127906136731489546271721222664869093 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (24601318413909890270935429433832777209867581055875661524956301007380608611474323152949933706245405950093014368046873270293040240721 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G036082P03AtanDown * q11EdgeS003G036082P03AtanH0) = N3.frac (24601318413909890270935429433832777209867581055875661524956301007380608611474323152949933706245405950093014368046873270293040240721) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (25357535997 : Int) * (70678058009002146255474604195610787290843093819879412125335038674465880908755025834831491147924446250482662458971778107027441 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1792221400161326073723456034209527768129063860016440427167381518873155739892070640061404513212680997632905791927777398956044853824293677 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G036082P03AtanDown * q11EdgeS003G036082P03AtanP6) = N3.frac (1792221400161326073723456034209527768129063860016440427167381518873155739892070640061404513212680997632905791927777398956044853824293677) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1792221400161326073723456034209527768129063860016440427167381518873155739892070640061404513212680997632905791927777398956044853824293677 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1792221400161326073723456034209527768129063860016440427167381518873155739892070640061404513212680997632905791927777398956044853824293677 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G036082P03AtanDown * q11EdgeS003G036082P03AtanP6) / (13 : Rat)) = N3.frac (1792221400161326073723456034209527768129063860016440427167381518873155739892070640061404513212680997632905791927777398956044853824293677) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((24601318413909890270935429433832777209867581055875661524956301007380608611474323152949933706245405950093014368046873270293040240721 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1792221400161326073723456034209527768129063860016440427167381518873155739892070640061404513212680997632905791927777398956044853824293677 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (96658799338193569454596866641961657318006535146385759738085968061864298487934593840770904167663061580037512483955984350386406981361341876077575260974461267 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G036082P03AtanDown * q11EdgeS003G036082P03AtanH0) - ((q11EdgeS003G036082P03AtanDown * q11EdgeS003G036082P03AtanP6) / (13 : Rat))) = N3.frac (96658799338193569454596866641961657318006535146385759738085968061864298487934593840770904167663061580037512483955984350386406981361341876077575260974461267) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((24601318413909890270935429433832777209867581055875661524956301007380608611474323152949933706245405950093014368046873270293040240721 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1792221400161326073723456034209527768129063860016440427167381518873155739892070640061404513212680997632905791927777398956044853824293677 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (96658799338193570834607344766182734085067681487722141197465140274523427406818363373100823884557454427318987657720352527723866765749939072232112705680592557 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G036082P03AtanDown * q11EdgeS003G036082P03AtanH0) + ((q11EdgeS003G036082P03AtanDown * q11EdgeS003G036082P03AtanP6) / (13 : Rat))) = N3.frac (96658799338193570834607344766182734085067681487722141197465140274523427406818363373100823884557454427318987657720352527723866765749939072232112705680592557) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((50715071995 : Int) * 549755813888 - (25357535997 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G036082P03AtanUp - q11EdgeS003G036082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((96658799338193570834607344766182734085067681487722141197465140274523427406818363373100823884557454427318987657720352527723866765749939072232112705680592557 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (96658799340100840304130237969071515107420562024864686815633863493523681384226198523588241722533788905570059107385261437668036705641506103271521625109057197 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G036082P03AtanDown * q11EdgeS003G036082P03AtanH0) + ((q11EdgeS003G036082P03AtanDown * q11EdgeS003G036082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G036082P03AtanUp - q11EdgeS003G036082P03AtanDown)) = N3.frac (96658799340100840304130237969071515107420562024864686815633863493523681384226198523588241722533788905570059107385261437668036705641506103271521625109057197) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G036082P03AtanSeries.lo = N3.frac (96658799338193569454596866641961657318006535146385759738085968061864298487934593840770904167663061580037512483955984350386406981361341876077575260974461267) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c599825325a38c2e
  have hBridge52 : q11EdgeS003G036082P03AtanSeries.hi = N3.frac (96658799340100840304130237969071515107420562024864686815633863493523681384226198523588241722533788905570059107385261437668036705641506103271521625109057197) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cf8660b17db1fbf5
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (96658799338193569454596866641961657318006535146385759738085968061864298487934593840770904167663061580037512483955984350386406981361341876077575260974461267 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (96658799338193569454596866641961657318006535146385759738085968061864298487934593840770904167663061580037512483955984350386406981361341876077575260974461267 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G036082P03AtanDown * q11EdgeS003G036082P03AtanH0) - ((q11EdgeS003G036082P03AtanDown * q11EdgeS003G036082P03AtanP6) / (13 : Rat))) = q11EdgeS003G036082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (96658799340100840304130237969071515107420562024864686815633863493523681384226198523588241722533788905570059107385261437668036705641506103271521625109057197 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (96658799340100840304130237969071515107420562024864686815633863493523681384226198523588241722533788905570059107385261437668036705641506103271521625109057197 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G036082P03AtanDown * q11EdgeS003G036082P03AtanH0) + ((q11EdgeS003G036082P03AtanDown * q11EdgeS003G036082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G036082P03AtanUp - q11EdgeS003G036082P03AtanDown)) = q11EdgeS003G036082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9f76f535f673e859 : q11EdgeS003G036082P03AtanShifted.lo = N3.frac (58211800527061272656322693794595879577902339418933802321699263755547345236396873684406744628929127812089002548128917025718517761631381085064338160493285741544555952493283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G036082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3e4a6cf8b9658655 : q11EdgeS003G036082P03AtanShifted.hi = N3.frac (58211800527243164179085707753068610829106308093901586566169863364198834584785617680734292833878326414690376499785698371634876500999736301565253330266550432555161647820061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G036082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P03AtanShifted_exact : atanS q11EdgeS003G036082P03AtanReduced = q11EdgeS003G036082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G036082P03AtanReduced q11EdgeS003G036082P03AtanRatio q11EdgeS003G036082P03AtanIndex q11EdgeS003G036082P03AtanSeries q11EdgeS003G036082P03AtanShifted
    q11EdgeS003G036082P03AtanIndex_exact q11EdgeS003G036082P03AtanRatio_exact q11EdgeS003G036082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G036082P03AtanSeries.lo = N3.frac (96658799338193569454596866641961657318006535146385759738085968061864298487934593840770904167663061580037512483955984350386406981361341876077575260974461267) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c599825325a38c2e
  have hBridge9 : q11EdgeS003G036082P03AtanSeries.hi = N3.frac (96658799340100840304130237969071515107420562024864686815633863493523681384226198523588241722533788905570059107385261437668036705641506103271521625109057197) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cf8660b17db1fbf5
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (96658799338193569454596866641961657318006535146385759738085968061864298487934593840770904167663061580037512483955984350386406981361341876077575260974461267 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (58211800527061272656322693794595879577902339418933802321699263755547345236396873684406744628929127812089002548128917025718517761631381085064338160493285741544555952493283 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G036082P03AtanSeries.lo) = N3.frac (58211800527061272656322693794595879577902339418933802321699263755547345236396873684406744628929127812089002548128917025718517761631381085064338160493285741544555952493283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (96658799340100840304130237969071515107420562024864686815633863493523681384226198523588241722533788905570059107385261437668036705641506103271521625109057197 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (58211800527243164179085707753068610829106308093901586566169863364198834584785617680734292833878326414690376499785698371634876500999736301565253330266550432555161647820061 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G036082P03AtanSeries.hi) = N3.frac (58211800527243164179085707753068610829106308093901586566169863364198834584785617680734292833878326414690376499785698371634876500999736301565253330266550432555161647820061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G036082P03AtanShifted.lo = N3.frac (58211800527061272656322693794595879577902339418933802321699263755547345236396873684406744628929127812089002548128917025718517761631381085064338160493285741544555952493283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9f76f535f673e859
  have hBridge21 : q11EdgeS003G036082P03AtanShifted.hi = N3.frac (58211800527243164179085707753068610829106308093901586566169863364198834584785617680734292833878326414690376499785698371634876500999736301565253330266550432555161647820061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3e4a6cf8b9658655
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (58211800527061272656322693794595879577902339418933802321699263755547345236396873684406744628929127812089002548128917025718517761631381085064338160493285741544555952493283 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (58211800527061272656322693794595879577902339418933802321699263755547345236396873684406744628929127812089002548128917025718517761631381085064338160493285741544555952493283 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G036082P03AtanSeries.lo) = q11EdgeS003G036082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (58211800527243164179085707753068610829106308093901586566169863364198834584785617680734292833878326414690376499785698371634876500999736301565253330266550432555161647820061 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (58211800527243164179085707753068610829106308093901586566169863364198834584785617680734292833878326414690376499785698371634876500999736301565253330266550432555161647820061 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G036082P03AtanSeries.hi) = q11EdgeS003G036082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G036082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_7c5fa66e8fbf95e4 : q11EdgeS003G036082P03AtanPositive.lo = N3.frac (255934425851615572392813280797623100012492986799923372172542462030123772215679628258510036968908774164284732359777196246559421668755744593170854688106590628418754906706659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G036082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_55dfe2350cddd6a5 : q11EdgeS003G036082P03AtanPositive.hi = N3.frac (255934425851797463916576253251733049895253108699538503448070452595833705123111577412144784249236720090323042762367275340677696170700908779117639753449444942978671471209757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G036082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P03AtanPositive_exact : atanP q11EdgeS003G036082P03AtanMagnitude = q11EdgeS003G036082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G036082P03AtanMagnitude q11EdgeS003G036082P03AtanReduced q11EdgeS003G036082P03AtanShifted q11EdgeS003G036082P03AtanPositive
    q11EdgeS003G036082P03AtanReduced_exact q11EdgeS003G036082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082P03AtanMagnitude = N3.frac (34007400065514752631) (10187924107812500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10187924107812500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10187924107812499999 rfl
  have hInt7 : (1 : Int) * 10187924107812500000 < (34007400065514752631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23819475957702252630 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G036082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G036082P03AtanShifted.lo = N3.frac (58211800527061272656322693794595879577902339418933802321699263755547345236396873684406744628929127812089002548128917025718517761631381085064338160493285741544555952493283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9f76f535f673e859
  have hBridge24 : q11EdgeS003G036082P03AtanShifted.hi = N3.frac (58211800527243164179085707753068610829106308093901586566169863364198834584785617680734292833878326414690376499785698371634876500999736301565253330266550432555161647820061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3e4a6cf8b9658655
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (58211800527243164179085707753068610829106308093901586566169863364198834584785617680734292833878326414690376499785698371634876500999736301565253330266550432555161647820061 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (255934425851615572392813280797623100012492986799923372172542462030123772215679628258510036968908774164284732359777196246559421668755744593170854688106590628418754906706659 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G036082P03AtanShifted.hi) = N3.frac (255934425851615572392813280797623100012492986799923372172542462030123772215679628258510036968908774164284732359777196246559421668755744593170854688106590628418754906706659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (58211800527061272656322693794595879577902339418933802321699263755547345236396873684406744628929127812089002548128917025718517761631381085064338160493285741544555952493283 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (255934425851797463916576253251733049895253108699538503448070452595833705123111577412144784249236720090323042762367275340677696170700908779117639753449444942978671471209757 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G036082P03AtanShifted.lo) = N3.frac (255934425851797463916576253251733049895253108699538503448070452595833705123111577412144784249236720090323042762367275340677696170700908779117639753449444942978671471209757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G036082P03AtanPositive.lo = N3.frac (255934425851615572392813280797623100012492986799923372172542462030123772215679628258510036968908774164284732359777196246559421668755744593170854688106590628418754906706659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7c5fa66e8fbf95e4
  have hBridge46 : q11EdgeS003G036082P03AtanPositive.hi = N3.frac (255934425851797463916576253251733049895253108699538503448070452595833705123111577412144784249236720090323042762367275340677696170700908779117639753449444942978671471209757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_55dfe2350cddd6a5
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (255934425851615572392813280797623100012492986799923372172542462030123772215679628258510036968908774164284732359777196246559421668755744593170854688106590628418754906706659 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (255934425851615572392813280797623100012492986799923372172542462030123772215679628258510036968908774164284732359777196246559421668755744593170854688106590628418754906706659 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G036082P03AtanShifted.hi) = q11EdgeS003G036082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (255934425851797463916576253251733049895253108699538503448070452595833705123111577412144784249236720090323042762367275340677696170700908779117639753449444942978671471209757 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (255934425851797463916576253251733049895253108699538503448070452595833705123111577412144784249236720090323042762367275340677696170700908779117639753449444942978671471209757 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G036082P03AtanShifted.lo) = q11EdgeS003G036082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G036082P03AtanValue_exact : atanI q11EdgeS003G036082P03AtanArgument = q11EdgeS003G036082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G036082P03AtanArgument q11EdgeS003G036082P03AtanMagnitude q11EdgeS003G036082P03AtanPositive q11EdgeS003G036082P03AtanValue
    q11EdgeS003G036082P03AtanMagnitude_exact q11EdgeS003G036082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082P03AtanArgument = N3.frac (34007400065514752631) (10187924107812500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10187924107812500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10187924107812499999 rfl
  have hInt7 : (0 : Int) * 10187924107812500000 ≤ (34007400065514752631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34007400065514752631 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G036082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G036082P03AtanPositive.lo = N3.frac (255934425851615572392813280797623100012492986799923372172542462030123772215679628258510036968908774164284732359777196246559421668755744593170854688106590628418754906706659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7c5fa66e8fbf95e4
  have hBridge10 : q11EdgeS003G036082P03AtanPositive.hi = N3.frac (255934425851797463916576253251733049895253108699538503448070452595833705123111577412144784249236720090323042762367275340677696170700908779117639753449444942978671471209757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_55dfe2350cddd6a5
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1407072785519 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (255934425851615572392813280797623100012492986799923372172542462030123772215679628258510036968908774164284732359777196246559421668755744593170854688106590628418754906706659 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 95807282347723360042187637799870272002729549185859326814626298608300952381777922818597417605502979414395948031163988689173275138708502443722338504355972440225656428560384 rfl
  have hInt13 : (255934425851615572392813280797623100012492986799923372172542462030123772215679628258510036968908774164284732359777196246559421668755744593170854688106590628418754906706659 : Int) * 1099511627776 < ((1407072785519 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 104184416779720366269043007129599134208748642225829384994014732853138862693971541868789872581156570225987204484197805200000703975209422266139835330908027559774343571439615 rfl
  have hBridge14 : (rdn q11EdgeS003G036082P03AtanPositive.lo) = N3.frac (1407072785519) 1099511627776 := root129_rdn_cert (1407072785519 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1407072785521 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (255934425851797463916576253251733049895253108699538503448070452595833705123111577412144784249236720090323042762367275340677696170700908779117639753449444942978671471209757 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 95807428591562461545637449741762855377269614449878675760084687249111879167434947278978935659733803462584546758373699902122448406718168642988435600890571359772639003410431 rfl
  have hInt17 : (255934425851797463916576253251733049895253108699538503448070452595833705123111577412144784249236720090323042762367275340677696170700908779117639753449444942978671471209757 : Int) * 1099511627776 ≤ (1407072785521 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 104184270535881264765593195187706550834208576961810036048556344212327935908314517408408354526925746177798605756988093987051530707199756066873738234373428640227360996589568 rfl
  have hBridge18 : (rup q11EdgeS003G036082P03AtanPositive.hi) = N3.frac (1407072785521) 1099511627776 := root129_rup_cert (1407072785521 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G036082P03AtanValue.lo = N3.frac (1407072785519) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G036082P03AtanValue.hi = N3.frac (1407072785521) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1407072785519 : Int) * 1099511627776 = (1407072785519 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G036082P03AtanPositive.lo) = q11EdgeS003G036082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1407072785521 : Int) * 1099511627776 = (1407072785521 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G036082P03AtanPositive.hi) = q11EdgeS003G036082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G036082P03 : EV := ⟨⟨((-126797553159 : Rat) / 1099511627776), ((-126797553107 : Rat) / 1099511627776)⟩, ⟨((1202760150237 : Rat) / 2199023255552), ((1202760150297 : Rat) / 2199023255552)⟩, ⟨((1407072785519 : Rat) / 1099511627776), ((1407072785521 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G036082P03AtU_exact : edge q11EdgeS003G036082P03U q11EdgeS003G036082Y = q11EdgeS003G036082P03 := by
  refine q11Edge082_exact q11EdgeS003G036082P03U q11EdgeS003G036082Y q11EdgeS003G036082P03LogArgument q11EdgeS003G036082P03AtanArgument q11EdgeS003G036082P03LogValue q11EdgeS003G036082P03AtanValue q11EdgeS003G036082P03
    q11EdgeS003G036082P03LogArgument_exact q11EdgeS003G036082P03AtanArgument_exact q11EdgeS003G036082P03LogValue_exact q11EdgeS003G036082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082P03U = N3.frac (34007400065514752631) (20544625495982001250) := rfl
  have hBridge5 : q11EdgeS003G036082Y = N3.frac (8150339286250000) (16435700396785601) := rfl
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
  have hInt17 : 0 < (20544625495982001250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20544625495982001249 rfl
  have hInt18 : (0 : Int) * 20544625495982001250 ≤ (34007400065514752631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34007400065514752631 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G036082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (16435700396785601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16435700396785600 rfl
  have hInt22 : (0 : Int) * 16435700396785601 ≤ (8150339286250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8150339286250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G036082P03LogValue.lo = N3.frac (1202760150237) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G036082P03LogValue.hi = N3.frac (1202760150297) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1202760150237 : Int) * (2199023255552 : Int) = (1202760150237 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P03LogValue.lo) = N3.frac (1202760150237) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1202760150297 : Int) * (2199023255552 : Int) = (1202760150297 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P03LogValue.hi) = N3.frac (1202760150297) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G036082P03AtanValue.lo = N3.frac (1407072785519) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G036082P03AtanValue.hi = N3.frac (1407072785521) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1202760150237 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-996263105315 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P03LogValue.lo) - (1 : Rat)) = N3.frac (-996263105315) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (20544625495982001250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (9035621848454192616794226688000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34007400065514752631 : Int) * (-996263105315 : Int) * (9035621848454192616794226688000 : Int) = (-6776063598591852380020825266753 : Int) * 20544625495982001250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G036082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P03LogValue.lo) - (1 : Rat))) = N3.frac (-6776063598591852380020825266753) (9035621848454192616794226688000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1129452731056774077099278336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (8150339286250000 : Int) * (1407072785519 : Int) * (1129452731056774077099278336 : Int) = (716757537651795362238359375 : Int) * 16435700396785601 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G036082Y * q11EdgeS003G036082P03AtanValue.lo) = N3.frac (716757537651795362238359375) (1129452731056774077099278336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (9035621848454192616794226688000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1129452731056774077099278336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (9035621848454192616794226688000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-6776063598591852380020825266753 : Int) * 1129452731056774077099278336 + (716757537651795362238359375 : Int) * 9035621848454192616794226688000) * (9035621848454192616794226688000 : Int) = (-1042003297377489482113950266753 : Int) * 9035621848454192616794226688000 * 1129452731056774077099278336 := rfl
  have hBridge57 : ((q11EdgeS003G036082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082P03AtanValue.lo)) = N3.frac (-1042003297377489482113950266753) (9035621848454192616794226688000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1202760150297 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-996263105255 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P03LogValue.hi) - (1 : Rat)) = N3.frac (-996263105255) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (20544625495982001250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (9035621848454192616794226688000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34007400065514752631 : Int) * (-996263105255 : Int) * (9035621848454192616794226688000 : Int) = (-6776063598183763579234648235181 : Int) * 20544625495982001250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G036082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P03LogValue.hi) - (1 : Rat))) = N3.frac (-6776063598183763579234648235181) (9035621848454192616794226688000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1129452731056774077099278336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (8150339286250000 : Int) * (1407072785521 : Int) * (1129452731056774077099278336 : Int) = (716757537652814154649140625 : Int) * 16435700396785601 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G036082Y * q11EdgeS003G036082P03AtanValue.hi) = N3.frac (716757537652814154649140625) (1129452731056774077099278336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (9035621848454192616794226688000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1129452731056774077099278336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (9035621848454192616794226688000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-6776063598183763579234648235181 : Int) * 1129452731056774077099278336 + (716757537652814154649140625 : Int) * 9035621848454192616794226688000) * (9035621848454192616794226688000 : Int) = (-1042003296961250342041523235181 : Int) * 9035621848454192616794226688000 * 1129452731056774077099278336 := rfl
  have hBridge77 : ((q11EdgeS003G036082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082P03AtanValue.hi)) = N3.frac (-1042003296961250342041523235181) (9035621848454192616794226688000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (9035621848454192616794226688000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-126797553159 : Int) * 9035621848454192616794226688000 ≤ (-1042003297377489482113950266753 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6509477884962579320876063260672 rfl
  have hInt80 : (-1042003297377489482113950266753 : Int) * 1099511627776 < ((-126797553159 : Int)+1) * 9035621848454192616794226688000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2526143963491613295918163427327 rfl
  have hBridge81 : (rdn ((q11EdgeS003G036082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082P03AtanValue.lo))) = N3.frac (-126797553159) 1099511627776 := root129_rdn_cert (-126797553159 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (9035621848454192616794226688000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-126797553107 : Int)-1) * 9035621848454192616794226688000 < (-1042003296961250342041523235181 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3352538058915471883083966316543 rfl
  have hInt84 : (-1042003296961250342041523235181 : Int) * 1099511627776 ≤ (-126797553107 : Int) * 9035621848454192616794226688000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5683083789538720733710260371456 rfl
  have hBridge85 : (rup ((q11EdgeS003G036082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082P03AtanValue.hi))) = N3.frac (-126797553107) 1099511627776 := root129_rup_cert (-126797553107 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G036082P03.g.lo = N3.frac (-126797553159) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-126797553159 : Int) * 1099511627776 = (-126797553159 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G036082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082P03AtanValue.lo))) = q11EdgeS003G036082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G036082P03.g.hi = N3.frac (-126797553107) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-126797553107 : Int) * 1099511627776 = (-126797553107 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G036082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082P03AtanValue.hi))) = q11EdgeS003G036082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G036082P03.l.lo = N3.frac (1202760150237) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1202760150237 : Int) * 2199023255552 = (1202760150237 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P03LogValue.lo) = q11EdgeS003G036082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G036082P03.l.hi = N3.frac (1202760150297) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1202760150297 : Int) * 2199023255552 = (1202760150297 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P03LogValue.hi) = q11EdgeS003G036082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G036082P03.a.lo = N3.frac (1407072785519) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1407072785519 : Int) * 1099511627776 = (1407072785519 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G036082P03AtanValue.lo = q11EdgeS003G036082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G036082P03.a.hi = N3.frac (1407072785521) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1407072785521 : Int) * 1099511627776 = (1407072785521 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G036082P03AtanValue.hi = q11EdgeS003G036082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G036082P03_exact : edge (q11EdgeS003G036082X - pinnedEdge 3) q11EdgeS003G036082Y = q11EdgeS003G036082P03 := by
  rw [q11EdgeS003G036082P03U_exact]
  exact q11EdgeS003G036082P03AtU_exact

end Li2Lean.P0.Q11Data
end
