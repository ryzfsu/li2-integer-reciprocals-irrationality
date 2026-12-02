/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G013.Coordinates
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
def q11EdgeS001G013082P03U : Rat := ((34767446503117610871 : Rat) / 19564173435090801250)
def q11EdgeS001G013082P03LogArgument : Rat := ((1212147480604169809338876456792977378641 : Rat) / 382756882198312602031237832367001562500)
def q11EdgeS001G013082P03AtanArgument : Rat := ((34767446503117610871 : Rat) / 1836339907812500000)
theorem q11EdgeS001G013082P03U_exact : q11EdgeS001G013082X - pinnedEdge 3 = q11EdgeS001G013082P03U := by
  have hBridge1 : q11EdgeS001G013082X = N3.frac (187980219600197446609) (78256693740363205000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19564173435090801250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187980219600197446609 : Int) * 32 - (20 : Int) * 78256693740363205000) * (19564173435090801250 : Int) = (34767446503117610871 : Int) * 78256693740363205000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G013082X - pinnedEdge 3) = N3.frac (34767446503117610871) (19564173435090801250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G013082P03U = N3.frac (34767446503117610871) (19564173435090801250) := rfl
  have hInt9 : (19564173435090801250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19564173435090801250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34767446503117610871 : Int) * 19564173435090801250 = (34767446503117610871 : Int) * 19564173435090801250 := rfl
  have hBridge12 : (q11EdgeS001G013082X - pinnedEdge 3) = q11EdgeS001G013082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G013082P03LogArgument_exact : q11EdgeS001G013082P03U ^ 2 + q11EdgeS001G013082Y ^ 2 = q11EdgeS001G013082P03LogArgument := by
  have hBridge1 : q11EdgeS001G013082P03U = N3.frac (34767446503117610871) (19564173435090801250) := rfl
  have hInt2 : (19564173435090801250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19564173435090801250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (382756882198312602031237832367001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34767446503117610871 : Int) * (34767446503117610871 : Int) * (382756882198312602031237832367001562500 : Int) = (1208775336347144988340341300542977378641 : Int) * 19564173435090801250 * 19564173435090801250 := rfl
  have hBridge6 : (q11EdgeS001G013082P03U * q11EdgeS001G013082P03U) = N3.frac (1208775336347144988340341300542977378641) (382756882198312602031237832367001562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P03U ^ 2) = (q11EdgeS001G013082P03U * q11EdgeS001G013082P03U) := pow_two q11EdgeS001G013082P03U
  have hBridge8 : (q11EdgeS001G013082P03U ^ 2) = N3.frac (1208775336347144988340341300542977378641) (382756882198312602031237832367001562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082Y = N3.frac (1469071926250000) (15651338748072641) := rfl
  have hInt10 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (244964404606920065299992212714881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1469071926250000 : Int) * (1469071926250000 : Int) * (244964404606920065299992212714881 : Int) = (2158172324495885439062500000000 : Int) * 15651338748072641 * 15651338748072641 := rfl
  have hBridge14 : (q11EdgeS001G013082Y * q11EdgeS001G013082Y) = N3.frac (2158172324495885439062500000000) (244964404606920065299992212714881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G013082Y ^ 2) = (q11EdgeS001G013082Y * q11EdgeS001G013082Y) := pow_two q11EdgeS001G013082Y
  have hBridge16 : (q11EdgeS001G013082Y ^ 2) = N3.frac (2158172324495885439062500000000) (244964404606920065299992212714881) := hBridge15.trans hBridge14
  have hInt17 : (382756882198312602031237832367001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (244964404606920065299992212714881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (382756882198312602031237832367001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1208775336347144988340341300542977378641 : Int) * 244964404606920065299992212714881 + (2158172324495885439062500000000 : Int) * 382756882198312602031237832367001562500) * (382756882198312602031237832367001562500 : Int) = (1212147480604169809338876456792977378641 : Int) * 382756882198312602031237832367001562500 * 244964404606920065299992212714881 := rfl
  have hBridge21 : ((q11EdgeS001G013082P03U ^ 2) + (q11EdgeS001G013082Y ^ 2)) = N3.frac (1212147480604169809338876456792977378641) (382756882198312602031237832367001562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G013082P03LogArgument = N3.frac (1212147480604169809338876456792977378641) (382756882198312602031237832367001562500) := rfl
  have hInt23 : (382756882198312602031237832367001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (382756882198312602031237832367001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1212147480604169809338876456792977378641 : Int) * 382756882198312602031237832367001562500 = (1212147480604169809338876456792977378641 : Int) * 382756882198312602031237832367001562500 := rfl
  have hBridge26 : ((q11EdgeS001G013082P03U ^ 2) + (q11EdgeS001G013082Y ^ 2)) = q11EdgeS001G013082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G013082P03AtanArgument_exact : q11EdgeS001G013082P03U / q11EdgeS001G013082Y = q11EdgeS001G013082P03AtanArgument := by
  have hBridge1 : q11EdgeS001G013082P03U = N3.frac (34767446503117610871) (19564173435090801250) := rfl
  have hBridge2 : q11EdgeS001G013082Y = N3.frac (1469071926250000) (15651338748072641) := rfl
  have hInt3 : (19564173435090801250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1836339907812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1469071926250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34767446503117610871 : Int) * 15651338748072641 * (1836339907812500000 : Int) = (34767446503117610871 : Int) * 19564173435090801250 * (1469071926250000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G013082P03U / q11EdgeS001G013082Y) = N3.frac (34767446503117610871) (1836339907812500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G013082P03AtanArgument = N3.frac (34767446503117610871) (1836339907812500000) := rfl
  have hInt10 : (1836339907812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1836339907812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34767446503117610871 : Int) * 1836339907812500000 = (34767446503117610871 : Int) * 1836339907812500000 := rfl
  have hBridge13 : (q11EdgeS001G013082P03U / q11EdgeS001G013082Y) = q11EdgeS001G013082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G013082P03LogK : Int := 2
def q11EdgeS001G013082P03LogDown : Rat := ((435253522369 : Rat) / 549755813888)
def q11EdgeS001G013082P03LogUp : Rat := ((870507044739 : Rat) / 1099511627776)
def q11EdgeS001G013082P03LogY : Rat := ((-114502291519 : Rat) / 985009336257)
theorem q11EdgeS001G013082P03LogK_exact : logRed q11EdgeS001G013082P03LogArgument = q11EdgeS001G013082P03LogK := by
  have hBridge1 : q11EdgeS001G013082P03LogArgument = N3.frac (1212147480604169809338876456792977378641) (382756882198312602031237832367001562500) := rfl
  have hInt2 : (382756882198312602031237832367001562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (135170783047137385729100249425543899461 : Int) * 1212147480604169809338876456792977378641 + (-428070484796635577813851618832091178261 : Int) * 382756882198312602031237832367001562500 = 1 := rfl
  have hBridge4 : q11EdgeS001G013082P03LogArgument.num = (1212147480604169809338876456792977378641 : Int) ∧ q11EdgeS001G013082P03LogArgument.den = (382756882198312602031237832367001562500 : Nat) := N3.canonical hInt2 (135170783047137385729100249425543899461) (-428070484796635577813851618832091178261) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 1212147480604169809338876456792977378641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1212147480604169809338876456792977378641 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1212147480604169809338876456792977378641 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 382756882198312602031237832367001562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (382756882198312602031237832367001562500 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 382756882198312602031237832367001562500 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (382756882198312602031237832367001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (765513764396625204062475664734003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1212147480604169809338876456792977378641 : Int) * 1 * (765513764396625204062475664734003125000 : Int) = (1212147480604169809338876456792977378641 : Int) * 382756882198312602031237832367001562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G013082P03LogArgument / pow2z (1 : Int)) = N3.frac (1212147480604169809338876456792977378641) (765513764396625204062475664734003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (765513764396625204062475664734003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 765513764396625204062475664734003124999 rfl
  have hInt41 : (4 : Int) * 765513764396625204062475664734003125000 < (1212147480604169809338876456792977378641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 574387384226008611766726711442919635922 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G013082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (129 : Int) - 128 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G013082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G013082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1212147480604169809338876456792977378641 : Int) - (Nat.log2 382756882198312602031237832367001562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G013082P03LogArgument (1) he hBridge42
theorem q11EdgeS001G013082P03LogDown_exact : rdn (q11EdgeS001G013082P03LogArgument / pow2z q11EdgeS001G013082P03LogK) = q11EdgeS001G013082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G013082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G013082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G013082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P03LogArgument = N3.frac (1212147480604169809338876456792977378641) (382756882198312602031237832367001562500) := rfl
  have hInt10 : (382756882198312602031237832367001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1531027528793250408124951329468006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1212147480604169809338876456792977378641 : Int) * 1 * (1531027528793250408124951329468006250000 : Int) = (1212147480604169809338876456792977378641 : Int) * 382756882198312602031237832367001562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P03LogArgument / pow2z q11EdgeS001G013082P03LogK) = N3.frac (1212147480604169809338876456792977378641) (1531027528793250408124951329468006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1531027528793250408124951329468006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (870507044738 : Int) * 1531027528793250408124951329468006250000 ≤ (1212147480604169809338876456792977378641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1332518821239853752131595826697792232416 rfl
  have hInt18 : (1212147480604169809338876456792977378641 : Int) * 1099511627776 < ((870507044738 : Int)+1) * 1531027528793250408124951329468006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198508707553396655993355502770214017583 rfl
  have hBridge19 : (rdn (q11EdgeS001G013082P03LogArgument / pow2z q11EdgeS001G013082P03LogK)) = N3.frac (870507044738) 1099511627776 := root129_rdn_cert (870507044738 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G013082P03LogDown = N3.frac (435253522369) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (870507044738 : Int) * 549755813888 = (435253522369 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G013082P03LogArgument / pow2z q11EdgeS001G013082P03LogK)) = q11EdgeS001G013082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G013082P03LogUp_exact : rup (q11EdgeS001G013082P03LogArgument / pow2z q11EdgeS001G013082P03LogK) = q11EdgeS001G013082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G013082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G013082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G013082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P03LogArgument = N3.frac (1212147480604169809338876456792977378641) (382756882198312602031237832367001562500) := rfl
  have hInt10 : (382756882198312602031237832367001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1531027528793250408124951329468006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1212147480604169809338876456792977378641 : Int) * 1 * (1531027528793250408124951329468006250000 : Int) = (1212147480604169809338876456792977378641 : Int) * 382756882198312602031237832367001562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P03LogArgument / pow2z q11EdgeS001G013082P03LogK) = N3.frac (1212147480604169809338876456792977378641) (1531027528793250408124951329468006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1531027528793250408124951329468006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((870507044739 : Int)-1) * 1531027528793250408124951329468006250000 < (1212147480604169809338876456792977378641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1332518821239853752131595826697792232415 rfl
  have hInt18 : (1212147480604169809338876456792977378641 : Int) * 1099511627776 ≤ (870507044739 : Int) * 1531027528793250408124951329468006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 198508707553396655993355502770214017584 rfl
  have hBridge19 : (rup (q11EdgeS001G013082P03LogArgument / pow2z q11EdgeS001G013082P03LogK)) = N3.frac (870507044739) 1099511627776 := root129_rup_cert (870507044739 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G013082P03LogUp = N3.frac (870507044739) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (870507044739 : Int) * 1099511627776 = (870507044739 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G013082P03LogArgument / pow2z q11EdgeS001G013082P03LogK)) = q11EdgeS001G013082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G013082P03LogY_exact : logCoordinate q11EdgeS001G013082P03LogDown = q11EdgeS001G013082P03LogY := by
  have hBridge1 : q11EdgeS001G013082P03LogDown = N3.frac (435253522369) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((435253522369 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-114502291519 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G013082P03LogDown - (1 : Rat)) = N3.frac (-114502291519) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((435253522369 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (985009336257 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G013082P03LogDown + (1 : Rat)) = N3.frac (985009336257) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (985009336257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (985009336257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-114502291519 : Int) * 549755813888 * (985009336257 : Int) = (-114502291519 : Int) * 549755813888 * (985009336257 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G013082P03LogDown - (1 : Rat)) / (q11EdgeS001G013082P03LogDown + (1 : Rat))) = N3.frac (-114502291519) (985009336257) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G013082P03LogDown = ((q11EdgeS001G013082P03LogDown - (1 : Rat)) / (q11EdgeS001G013082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G013082P03LogDown = N3.frac (-114502291519) (985009336257) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G013082P03LogY = N3.frac (-114502291519) (985009336257) := rfl
  have hInt23 : (985009336257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (985009336257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-114502291519 : Int) * 985009336257 = (-114502291519 : Int) * 985009336257 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G013082P03LogDown = q11EdgeS001G013082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G013082P03LogH0 : Rat := ((1439527473025965992284714549566927648581351568262085882685817177691227864093048873647365941151851626947808431172102436628 : Rat) / 1433019891188744853533937157786621637231373091671980596939746145297616397947289371495386985955106551539264127750393875415)
def q11EdgeS001G013082P03LogH1 : Rat := ((496353720875105634204826508084619548311864923350982074142916258793002306556682147986806864550333 : Rat) / 1476969492651166086509730018426104755287046155806610845844334323921849319287496498296688981141335)
def q11EdgeS001G013082P03LogH2 : Rat := ((307423224857279674050367066307200513198769709620689313625743403667791008 : Rat) / 1522266994083840593100269809395585910715811610524362348482235409547379415)
def q11EdgeS001G013082P03LogH3 : Rat := ((317125153306534003996803108974474239234862073175 : Rat) / 2196535228337379192980394426056489356025637412269)
def q11EdgeS001G013082P03LogH4 : Rat := ((36332236668403808674804 : Rat) / 323414464171151898256683)
def q11EdgeS001G013082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G013082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G013082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G013082P03LogP1 : Rat := ((13110774763102059327361 : Rat) / 970243392513455694770049)
def q11EdgeS001G013082P03LogP2 : Rat := ((171892414888793859875997124487187379763224321 : Rat) / 941372240716019654134454754024209724010987462401)
def q11EdgeS001G013082P03LogP3 : Rat := ((2253642735092667213813589652142716768846110869316013660645815946881 : Rat) / 913360196450304355860161885637351546429486966314617409089341245728427649)
def q11EdgeS001G013082P03LogP4 : Rat := ((29547002296301241034880298123595912814783050661931952369201633326261762656600682165911041 : Rat) / 886181695590699651905838011055662853172227693483966507506600594353109591572497898978013388684801)
def q11EdgeS001G013082P03LogP5 : Rat := ((387384092031664906385583042443006963307651263243053444273147193539886671999916895662757549294484912448223292801 : Rat) / 859811934713246912120362294671972982338823855003188358163847687178569838768373622897232191573063930923558476650236325249)
def q11EdgeS001G013082P03LogP6 : Rat := ((5078905577435957811375963140161195199386762391785512727867953081625314513263794892021066187297101498989850421715539026165802613628161 : Rat) / 834226848459738565658956429821557298690379805014698312131248893154579682021800152359593338533183349713806313342848175332990173638772849827667201)
theorem q11EdgeS001G013082P03LogH6_exact : hsum (q11EdgeS001G013082P03LogY ^ 2) 6 0 = q11EdgeS001G013082P03LogH6 := by
  have hBridge1 : q11EdgeS001G013082P03LogY = N3.frac (-114502291519) (985009336257) := rfl
  have hInt2 : (985009336257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985009336257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970243392513455694770049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114502291519 : Int) * (-114502291519 : Int) * (970243392513455694770049 : Int) = (13110774763102059327361 : Int) * 985009336257 * 985009336257 := rfl
  have hBridge6 : (q11EdgeS001G013082P03LogY * q11EdgeS001G013082P03LogY) = N3.frac (13110774763102059327361) (970243392513455694770049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P03LogY ^ 2) = (q11EdgeS001G013082P03LogY * q11EdgeS001G013082P03LogY) := pow_two q11EdgeS001G013082P03LogY
  have hBridge8 : (q11EdgeS001G013082P03LogY ^ 2) = N3.frac (13110774763102059327361) (970243392513455694770049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G013082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G013082P03LogH5_exact : hsum (q11EdgeS001G013082P03LogY ^ 2) 5 1 = q11EdgeS001G013082P03LogH5 := by
  have hBridge1 : q11EdgeS001G013082P03LogY = N3.frac (-114502291519) (985009336257) := rfl
  have hInt2 : (985009336257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985009336257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970243392513455694770049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114502291519 : Int) * (-114502291519 : Int) * (970243392513455694770049 : Int) = (13110774763102059327361 : Int) * 985009336257 * 985009336257 := rfl
  have hBridge6 : (q11EdgeS001G013082P03LogY * q11EdgeS001G013082P03LogY) = N3.frac (13110774763102059327361) (970243392513455694770049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P03LogY ^ 2) = (q11EdgeS001G013082P03LogY * q11EdgeS001G013082P03LogY) := pow_two q11EdgeS001G013082P03LogY
  have hBridge8 : (q11EdgeS001G013082P03LogY ^ 2) = N3.frac (13110774763102059327361) (970243392513455694770049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (970243392513455694770049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13110774763102059327361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 970243392513455694770049 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G013082P03LogY ^ 2) * q11EdgeS001G013082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G013082P03LogY ^ 2) * q11EdgeS001G013082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G013082P03LogY ^ 2) * q11EdgeS001G013082P03LogH6)) = q11EdgeS001G013082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082P03LogY ^ 2) 5 0 q11EdgeS001G013082P03LogH6 q11EdgeS001G013082P03LogH5 q11EdgeS001G013082P03LogH6_exact hBridge32
theorem q11EdgeS001G013082P03LogH4_exact : hsum (q11EdgeS001G013082P03LogY ^ 2) 4 2 = q11EdgeS001G013082P03LogH4 := by
  have hBridge1 : q11EdgeS001G013082P03LogY = N3.frac (-114502291519) (985009336257) := rfl
  have hInt2 : (985009336257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985009336257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970243392513455694770049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114502291519 : Int) * (-114502291519 : Int) * (970243392513455694770049 : Int) = (13110774763102059327361 : Int) * 985009336257 * 985009336257 := rfl
  have hBridge6 : (q11EdgeS001G013082P03LogY * q11EdgeS001G013082P03LogY) = N3.frac (13110774763102059327361) (970243392513455694770049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P03LogY ^ 2) = (q11EdgeS001G013082P03LogY * q11EdgeS001G013082P03LogY) := pow_two q11EdgeS001G013082P03LogY
  have hBridge8 : (q11EdgeS001G013082P03LogY ^ 2) = N3.frac (13110774763102059327361) (970243392513455694770049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P03LogH4 = N3.frac (36332236668403808674804) (323414464171151898256683) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (970243392513455694770049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (970243392513455694770049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13110774763102059327361 : Int) * (1 : Int) * (970243392513455694770049 : Int) = (1191888614827459938851 : Int) * 970243392513455694770049 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G013082P03LogY ^ 2) * q11EdgeS001G013082P03LogH5) = N3.frac (1191888614827459938851) (970243392513455694770049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (970243392513455694770049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (323414464171151898256683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 970243392513455694770049 + (1191888614827459938851 : Int) * 9) * (323414464171151898256683 : Int) = (36332236668403808674804 : Int) * 9 * 970243392513455694770049 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G013082P03LogY ^ 2) * q11EdgeS001G013082P03LogH5)) = N3.frac (36332236668403808674804) (323414464171151898256683) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (323414464171151898256683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (323414464171151898256683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (36332236668403808674804 : Int) * 323414464171151898256683 = (36332236668403808674804 : Int) * 323414464171151898256683 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G013082P03LogY ^ 2) * q11EdgeS001G013082P03LogH5)) = q11EdgeS001G013082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082P03LogY ^ 2) 4 1 q11EdgeS001G013082P03LogH5 q11EdgeS001G013082P03LogH4 q11EdgeS001G013082P03LogH5_exact hBridge32
theorem q11EdgeS001G013082P03LogH3_exact : hsum (q11EdgeS001G013082P03LogY ^ 2) 3 3 = q11EdgeS001G013082P03LogH3 := by
  have hBridge1 : q11EdgeS001G013082P03LogY = N3.frac (-114502291519) (985009336257) := rfl
  have hInt2 : (985009336257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985009336257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970243392513455694770049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114502291519 : Int) * (-114502291519 : Int) * (970243392513455694770049 : Int) = (13110774763102059327361 : Int) * 985009336257 * 985009336257 := rfl
  have hBridge6 : (q11EdgeS001G013082P03LogY * q11EdgeS001G013082P03LogY) = N3.frac (13110774763102059327361) (970243392513455694770049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P03LogY ^ 2) = (q11EdgeS001G013082P03LogY * q11EdgeS001G013082P03LogY) := pow_two q11EdgeS001G013082P03LogY
  have hBridge8 : (q11EdgeS001G013082P03LogY ^ 2) = N3.frac (13110774763102059327361) (970243392513455694770049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P03LogH3 = N3.frac (317125153306534003996803108974474239234862073175) (2196535228337379192980394426056489356025637412269) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082P03LogH4 = N3.frac (36332236668403808674804) (323414464171151898256683) := rfl
  have hInt19 : (970243392513455694770049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (323414464171151898256683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (313790746905339884711484918008069908003662487467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13110774763102059327361 : Int) * (36332236668403808674804 : Int) * (313790746905339884711484918008069908003662487467 : Int) = (476343771599159897902598709486333033028512244 : Int) * 970243392513455694770049 * 323414464171151898256683 := rfl
  have hBridge23 : ((q11EdgeS001G013082P03LogY ^ 2) * q11EdgeS001G013082P03LogH4) = N3.frac (476343771599159897902598709486333033028512244) (313790746905339884711484918008069908003662487467) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (313790746905339884711484918008069908003662487467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2196535228337379192980394426056489356025637412269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 313790746905339884711484918008069908003662487467 + (476343771599159897902598709486333033028512244 : Int) * 7) * (2196535228337379192980394426056489356025637412269 : Int) = (317125153306534003996803108974474239234862073175 : Int) * 7 * 313790746905339884711484918008069908003662487467 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G013082P03LogY ^ 2) * q11EdgeS001G013082P03LogH4)) = N3.frac (317125153306534003996803108974474239234862073175) (2196535228337379192980394426056489356025637412269) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2196535228337379192980394426056489356025637412269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2196535228337379192980394426056489356025637412269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (317125153306534003996803108974474239234862073175 : Int) * 2196535228337379192980394426056489356025637412269 = (317125153306534003996803108974474239234862073175 : Int) * 2196535228337379192980394426056489356025637412269 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G013082P03LogY ^ 2) * q11EdgeS001G013082P03LogH4)) = q11EdgeS001G013082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082P03LogY ^ 2) 3 2 q11EdgeS001G013082P03LogH4 q11EdgeS001G013082P03LogH3 q11EdgeS001G013082P03LogH4_exact hBridge32
theorem q11EdgeS001G013082P03LogH2_exact : hsum (q11EdgeS001G013082P03LogY ^ 2) 2 4 = q11EdgeS001G013082P03LogH2 := by
  have hBridge1 : q11EdgeS001G013082P03LogY = N3.frac (-114502291519) (985009336257) := rfl
  have hInt2 : (985009336257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985009336257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970243392513455694770049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114502291519 : Int) * (-114502291519 : Int) * (970243392513455694770049 : Int) = (13110774763102059327361 : Int) * 985009336257 * 985009336257 := rfl
  have hBridge6 : (q11EdgeS001G013082P03LogY * q11EdgeS001G013082P03LogY) = N3.frac (13110774763102059327361) (970243392513455694770049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P03LogY ^ 2) = (q11EdgeS001G013082P03LogY * q11EdgeS001G013082P03LogY) := pow_two q11EdgeS001G013082P03LogY
  have hBridge8 : (q11EdgeS001G013082P03LogY ^ 2) = N3.frac (13110774763102059327361) (970243392513455694770049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P03LogH2 = N3.frac (307423224857279674050367066307200513198769709620689313625743403667791008) (1522266994083840593100269809395585910715811610524362348482235409547379415) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082P03LogH3 = N3.frac (317125153306534003996803108974474239234862073175) (2196535228337379192980394426056489356025637412269) := rfl
  have hInt19 : (970243392513455694770049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2196535228337379192980394426056489356025637412269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (304453398816768118620053961879117182143162322104872469696447081909475883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13110774763102059327361 : Int) * (317125153306534003996803108974474239234862073175 : Int) * (304453398816768118620053961879117182143162322104872469696447081909475883 : Int) = (593965208102311086062620885616666211121477503163368785859264351663025 : Int) * 970243392513455694770049 * 2196535228337379192980394426056489356025637412269 := rfl
  have hBridge23 : ((q11EdgeS001G013082P03LogY ^ 2) * q11EdgeS001G013082P03LogH3) = N3.frac (593965208102311086062620885616666211121477503163368785859264351663025) (304453398816768118620053961879117182143162322104872469696447081909475883) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (304453398816768118620053961879117182143162322104872469696447081909475883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1522266994083840593100269809395585910715811610524362348482235409547379415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 304453398816768118620053961879117182143162322104872469696447081909475883 + (593965208102311086062620885616666211121477503163368785859264351663025 : Int) * 5) * (1522266994083840593100269809395585910715811610524362348482235409547379415 : Int) = (307423224857279674050367066307200513198769709620689313625743403667791008 : Int) * 5 * 304453398816768118620053961879117182143162322104872469696447081909475883 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G013082P03LogY ^ 2) * q11EdgeS001G013082P03LogH3)) = N3.frac (307423224857279674050367066307200513198769709620689313625743403667791008) (1522266994083840593100269809395585910715811610524362348482235409547379415) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1522266994083840593100269809395585910715811610524362348482235409547379415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1522266994083840593100269809395585910715811610524362348482235409547379415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (307423224857279674050367066307200513198769709620689313625743403667791008 : Int) * 1522266994083840593100269809395585910715811610524362348482235409547379415 = (307423224857279674050367066307200513198769709620689313625743403667791008 : Int) * 1522266994083840593100269809395585910715811610524362348482235409547379415 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G013082P03LogY ^ 2) * q11EdgeS001G013082P03LogH3)) = q11EdgeS001G013082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082P03LogY ^ 2) 2 3 q11EdgeS001G013082P03LogH3 q11EdgeS001G013082P03LogH2 q11EdgeS001G013082P03LogH3_exact hBridge32
theorem q11EdgeS001G013082P03LogH1_exact : hsum (q11EdgeS001G013082P03LogY ^ 2) 1 5 = q11EdgeS001G013082P03LogH1 := by
  have hBridge1 : q11EdgeS001G013082P03LogY = N3.frac (-114502291519) (985009336257) := rfl
  have hInt2 : (985009336257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985009336257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970243392513455694770049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114502291519 : Int) * (-114502291519 : Int) * (970243392513455694770049 : Int) = (13110774763102059327361 : Int) * 985009336257 * 985009336257 := rfl
  have hBridge6 : (q11EdgeS001G013082P03LogY * q11EdgeS001G013082P03LogY) = N3.frac (13110774763102059327361) (970243392513455694770049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P03LogY ^ 2) = (q11EdgeS001G013082P03LogY * q11EdgeS001G013082P03LogY) := pow_two q11EdgeS001G013082P03LogY
  have hBridge8 : (q11EdgeS001G013082P03LogY ^ 2) = N3.frac (13110774763102059327361) (970243392513455694770049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P03LogH1 = N3.frac (496353720875105634204826508084619548311864923350982074142916258793002306556682147986806864550333) (1476969492651166086509730018426104755287046155806610845844334323921849319287496498296688981141335) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082P03LogH2 = N3.frac (307423224857279674050367066307200513198769709620689313625743403667791008) (1522266994083840593100269809395585910715811610524362348482235409547379415) := rfl
  have hInt19 : (970243392513455694770049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1522266994083840593100269809395585910715811610524362348482235409547379415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1476969492651166086509730018426104755287046155806610845844334323921849319287496498296688981141335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13110774763102059327361 : Int) * (307423224857279674050367066307200513198769709620689313625743403667791008 : Int) * (1476969492651166086509730018426104755287046155806610845844334323921849319287496498296688981141335 : Int) = (4030556658050272034916501942584629882849538082111792194804817485719200127516648554577204169888 : Int) * 970243392513455694770049 * 1522266994083840593100269809395585910715811610524362348482235409547379415 := rfl
  have hBridge23 : ((q11EdgeS001G013082P03LogY ^ 2) * q11EdgeS001G013082P03LogH2) = N3.frac (4030556658050272034916501942584629882849538082111792194804817485719200127516648554577204169888) (1476969492651166086509730018426104755287046155806610845844334323921849319287496498296688981141335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1476969492651166086509730018426104755287046155806610845844334323921849319287496498296688981141335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1476969492651166086509730018426104755287046155806610845844334323921849319287496498296688981141335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1476969492651166086509730018426104755287046155806610845844334323921849319287496498296688981141335 + (4030556658050272034916501942584629882849538082111792194804817485719200127516648554577204169888 : Int) * 3) * (1476969492651166086509730018426104755287046155806610845844334323921849319287496498296688981141335 : Int) = (496353720875105634204826508084619548311864923350982074142916258793002306556682147986806864550333 : Int) * 3 * 1476969492651166086509730018426104755287046155806610845844334323921849319287496498296688981141335 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G013082P03LogY ^ 2) * q11EdgeS001G013082P03LogH2)) = N3.frac (496353720875105634204826508084619548311864923350982074142916258793002306556682147986806864550333) (1476969492651166086509730018426104755287046155806610845844334323921849319287496498296688981141335) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1476969492651166086509730018426104755287046155806610845844334323921849319287496498296688981141335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1476969492651166086509730018426104755287046155806610845844334323921849319287496498296688981141335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (496353720875105634204826508084619548311864923350982074142916258793002306556682147986806864550333 : Int) * 1476969492651166086509730018426104755287046155806610845844334323921849319287496498296688981141335 = (496353720875105634204826508084619548311864923350982074142916258793002306556682147986806864550333 : Int) * 1476969492651166086509730018426104755287046155806610845844334323921849319287496498296688981141335 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G013082P03LogY ^ 2) * q11EdgeS001G013082P03LogH2)) = q11EdgeS001G013082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082P03LogY ^ 2) 1 4 q11EdgeS001G013082P03LogH2 q11EdgeS001G013082P03LogH1 q11EdgeS001G013082P03LogH2_exact hBridge32
theorem q11EdgeS001G013082P03LogH0_exact : hsum (q11EdgeS001G013082P03LogY ^ 2) 0 6 = q11EdgeS001G013082P03LogH0 := by
  have hBridge1 : q11EdgeS001G013082P03LogY = N3.frac (-114502291519) (985009336257) := rfl
  have hInt2 : (985009336257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985009336257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970243392513455694770049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114502291519 : Int) * (-114502291519 : Int) * (970243392513455694770049 : Int) = (13110774763102059327361 : Int) * 985009336257 * 985009336257 := rfl
  have hBridge6 : (q11EdgeS001G013082P03LogY * q11EdgeS001G013082P03LogY) = N3.frac (13110774763102059327361) (970243392513455694770049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P03LogY ^ 2) = (q11EdgeS001G013082P03LogY * q11EdgeS001G013082P03LogY) := pow_two q11EdgeS001G013082P03LogY
  have hBridge8 : (q11EdgeS001G013082P03LogY ^ 2) = N3.frac (13110774763102059327361) (970243392513455694770049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082P03LogH0 = N3.frac (1439527473025965992284714549566927648581351568262085882685817177691227864093048873647365941151851626947808431172102436628) (1433019891188744853533937157786621637231373091671980596939746145297616397947289371495386985955106551539264127750393875415) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082P03LogH1 = N3.frac (496353720875105634204826508084619548311864923350982074142916258793002306556682147986806864550333) (1476969492651166086509730018426104755287046155806610845844334323921849319287496498296688981141335) := rfl
  have hInt19 : (970243392513455694770049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1476969492651166086509730018426104755287046155806610845844334323921849319287496498296688981141335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1433019891188744853533937157786621637231373091671980596939746145297616397947289371495386985955106551539264127750393875415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13110774763102059327361 : Int) * (496353720875105634204826508084619548311864923350982074142916258793002306556682147986806864550333 : Int) * (1433019891188744853533937157786621637231373091671980596939746145297616397947289371495386985955106551539264127750393875415 : Int) = (6507581837221138750777391780306011349978476590105285746071032393611466145759502151978955196745075408544303421708561213 : Int) * 970243392513455694770049 * 1476969492651166086509730018426104755287046155806610845844334323921849319287496498296688981141335 := rfl
  have hBridge23 : ((q11EdgeS001G013082P03LogY ^ 2) * q11EdgeS001G013082P03LogH1) = N3.frac (6507581837221138750777391780306011349978476590105285746071032393611466145759502151978955196745075408544303421708561213) (1433019891188744853533937157786621637231373091671980596939746145297616397947289371495386985955106551539264127750393875415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1433019891188744853533937157786621637231373091671980596939746145297616397947289371495386985955106551539264127750393875415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1433019891188744853533937157786621637231373091671980596939746145297616397947289371495386985955106551539264127750393875415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1433019891188744853533937157786621637231373091671980596939746145297616397947289371495386985955106551539264127750393875415 + (6507581837221138750777391780306011349978476590105285746071032393611466145759502151978955196745075408544303421708561213 : Int) * 1) * (1433019891188744853533937157786621637231373091671980596939746145297616397947289371495386985955106551539264127750393875415 : Int) = (1439527473025965992284714549566927648581351568262085882685817177691227864093048873647365941151851626947808431172102436628 : Int) * 1 * 1433019891188744853533937157786621637231373091671980596939746145297616397947289371495386985955106551539264127750393875415 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G013082P03LogY ^ 2) * q11EdgeS001G013082P03LogH1)) = N3.frac (1439527473025965992284714549566927648581351568262085882685817177691227864093048873647365941151851626947808431172102436628) (1433019891188744853533937157786621637231373091671980596939746145297616397947289371495386985955106551539264127750393875415) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1433019891188744853533937157786621637231373091671980596939746145297616397947289371495386985955106551539264127750393875415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1433019891188744853533937157786621637231373091671980596939746145297616397947289371495386985955106551539264127750393875415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1439527473025965992284714549566927648581351568262085882685817177691227864093048873647365941151851626947808431172102436628 : Int) * 1433019891188744853533937157786621637231373091671980596939746145297616397947289371495386985955106551539264127750393875415 = (1439527473025965992284714549566927648581351568262085882685817177691227864093048873647365941151851626947808431172102436628 : Int) * 1433019891188744853533937157786621637231373091671980596939746145297616397947289371495386985955106551539264127750393875415 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G013082P03LogY ^ 2) * q11EdgeS001G013082P03LogH1)) = q11EdgeS001G013082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082P03LogY ^ 2) 0 5 q11EdgeS001G013082P03LogH1 q11EdgeS001G013082P03LogH0 q11EdgeS001G013082P03LogH1_exact hBridge32
theorem q11EdgeS001G013082P03LogP0_exact : (q11EdgeS001G013082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G013082P03LogP0 := by
  have hBridge1 : q11EdgeS001G013082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G013082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G013082P03LogP1_exact : (q11EdgeS001G013082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G013082P03LogP1 := by
  have hBridge1 : q11EdgeS001G013082P03LogP1 = N3.frac (13110774763102059327361) (970243392513455694770049) := rfl
  have hBridge2 : q11EdgeS001G013082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G013082P03LogY = N3.frac (-114502291519) (985009336257) := rfl
  have hInt4 : (985009336257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985009336257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (970243392513455694770049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114502291519 : Int) * (-114502291519 : Int) * (970243392513455694770049 : Int) = (13110774763102059327361 : Int) * 985009336257 * 985009336257 := rfl
  have hBridge8 : (q11EdgeS001G013082P03LogY * q11EdgeS001G013082P03LogY) = N3.frac (13110774763102059327361) (970243392513455694770049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P03LogY ^ 2) = (q11EdgeS001G013082P03LogY * q11EdgeS001G013082P03LogY) := pow_two q11EdgeS001G013082P03LogY
  have hBridge10 : (q11EdgeS001G013082P03LogY ^ 2) = N3.frac (13110774763102059327361) (970243392513455694770049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (970243392513455694770049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (970243392513455694770049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (13110774763102059327361 : Int) * (970243392513455694770049 : Int) = (13110774763102059327361 : Int) * 1 * 970243392513455694770049 := rfl
  have hBridge15 : (q11EdgeS001G013082P03LogP0 * (q11EdgeS001G013082P03LogY ^ 2)) = N3.frac (13110774763102059327361) (970243392513455694770049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (970243392513455694770049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (970243392513455694770049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13110774763102059327361 : Int) * 970243392513455694770049 = (13110774763102059327361 : Int) * 970243392513455694770049 := rfl
  have hBridge19 : (q11EdgeS001G013082P03LogP0 * (q11EdgeS001G013082P03LogY ^ 2)) = q11EdgeS001G013082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P03LogY ^ 2) 0 q11EdgeS001G013082P03LogP0 q11EdgeS001G013082P03LogP1 q11EdgeS001G013082P03LogP0_exact hBridge19
theorem q11EdgeS001G013082P03LogP2_exact : (q11EdgeS001G013082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G013082P03LogP2 := by
  have hBridge1 : q11EdgeS001G013082P03LogP2 = N3.frac (171892414888793859875997124487187379763224321) (941372240716019654134454754024209724010987462401) := rfl
  have hBridge2 : q11EdgeS001G013082P03LogP1 = N3.frac (13110774763102059327361) (970243392513455694770049) := rfl
  have hBridge3 : q11EdgeS001G013082P03LogY = N3.frac (-114502291519) (985009336257) := rfl
  have hInt4 : (985009336257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985009336257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (970243392513455694770049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114502291519 : Int) * (-114502291519 : Int) * (970243392513455694770049 : Int) = (13110774763102059327361 : Int) * 985009336257 * 985009336257 := rfl
  have hBridge8 : (q11EdgeS001G013082P03LogY * q11EdgeS001G013082P03LogY) = N3.frac (13110774763102059327361) (970243392513455694770049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P03LogY ^ 2) = (q11EdgeS001G013082P03LogY * q11EdgeS001G013082P03LogY) := pow_two q11EdgeS001G013082P03LogY
  have hBridge10 : (q11EdgeS001G013082P03LogY ^ 2) = N3.frac (13110774763102059327361) (970243392513455694770049) := hBridge9.trans hBridge8
  have hInt11 : (970243392513455694770049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (970243392513455694770049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (941372240716019654134454754024209724010987462401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13110774763102059327361 : Int) * (13110774763102059327361 : Int) * (941372240716019654134454754024209724010987462401 : Int) = (171892414888793859875997124487187379763224321 : Int) * 970243392513455694770049 * 970243392513455694770049 := rfl
  have hBridge15 : (q11EdgeS001G013082P03LogP1 * (q11EdgeS001G013082P03LogY ^ 2)) = N3.frac (171892414888793859875997124487187379763224321) (941372240716019654134454754024209724010987462401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (941372240716019654134454754024209724010987462401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (941372240716019654134454754024209724010987462401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (171892414888793859875997124487187379763224321 : Int) * 941372240716019654134454754024209724010987462401 = (171892414888793859875997124487187379763224321 : Int) * 941372240716019654134454754024209724010987462401 := rfl
  have hBridge19 : (q11EdgeS001G013082P03LogP1 * (q11EdgeS001G013082P03LogY ^ 2)) = q11EdgeS001G013082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P03LogY ^ 2) 1 q11EdgeS001G013082P03LogP1 q11EdgeS001G013082P03LogP2 q11EdgeS001G013082P03LogP1_exact hBridge19
theorem q11EdgeS001G013082P03LogP3_exact : (q11EdgeS001G013082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G013082P03LogP3 := by
  have hBridge1 : q11EdgeS001G013082P03LogP3 = N3.frac (2253642735092667213813589652142716768846110869316013660645815946881) (913360196450304355860161885637351546429486966314617409089341245728427649) := rfl
  have hBridge2 : q11EdgeS001G013082P03LogP2 = N3.frac (171892414888793859875997124487187379763224321) (941372240716019654134454754024209724010987462401) := rfl
  have hBridge3 : q11EdgeS001G013082P03LogY = N3.frac (-114502291519) (985009336257) := rfl
  have hInt4 : (985009336257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985009336257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (970243392513455694770049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114502291519 : Int) * (-114502291519 : Int) * (970243392513455694770049 : Int) = (13110774763102059327361 : Int) * 985009336257 * 985009336257 := rfl
  have hBridge8 : (q11EdgeS001G013082P03LogY * q11EdgeS001G013082P03LogY) = N3.frac (13110774763102059327361) (970243392513455694770049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P03LogY ^ 2) = (q11EdgeS001G013082P03LogY * q11EdgeS001G013082P03LogY) := pow_two q11EdgeS001G013082P03LogY
  have hBridge10 : (q11EdgeS001G013082P03LogY ^ 2) = N3.frac (13110774763102059327361) (970243392513455694770049) := hBridge9.trans hBridge8
  have hInt11 : (941372240716019654134454754024209724010987462401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (970243392513455694770049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (913360196450304355860161885637351546429486966314617409089341245728427649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (171892414888793859875997124487187379763224321 : Int) * (13110774763102059327361 : Int) * (913360196450304355860161885637351546429486966314617409089341245728427649 : Int) = (2253642735092667213813589652142716768846110869316013660645815946881 : Int) * 941372240716019654134454754024209724010987462401 * 970243392513455694770049 := rfl
  have hBridge15 : (q11EdgeS001G013082P03LogP2 * (q11EdgeS001G013082P03LogY ^ 2)) = N3.frac (2253642735092667213813589652142716768846110869316013660645815946881) (913360196450304355860161885637351546429486966314617409089341245728427649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (913360196450304355860161885637351546429486966314617409089341245728427649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (913360196450304355860161885637351546429486966314617409089341245728427649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2253642735092667213813589652142716768846110869316013660645815946881 : Int) * 913360196450304355860161885637351546429486966314617409089341245728427649 = (2253642735092667213813589652142716768846110869316013660645815946881 : Int) * 913360196450304355860161885637351546429486966314617409089341245728427649 := rfl
  have hBridge19 : (q11EdgeS001G013082P03LogP2 * (q11EdgeS001G013082P03LogY ^ 2)) = q11EdgeS001G013082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P03LogY ^ 2) 2 q11EdgeS001G013082P03LogP2 q11EdgeS001G013082P03LogP3 q11EdgeS001G013082P03LogP2_exact hBridge19
theorem q11EdgeS001G013082P03LogP4_exact : (q11EdgeS001G013082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G013082P03LogP4 := by
  have hBridge1 : q11EdgeS001G013082P03LogP4 = N3.frac (29547002296301241034880298123595912814783050661931952369201633326261762656600682165911041) (886181695590699651905838011055662853172227693483966507506600594353109591572497898978013388684801) := rfl
  have hBridge2 : q11EdgeS001G013082P03LogP3 = N3.frac (2253642735092667213813589652142716768846110869316013660645815946881) (913360196450304355860161885637351546429486966314617409089341245728427649) := rfl
  have hBridge3 : q11EdgeS001G013082P03LogY = N3.frac (-114502291519) (985009336257) := rfl
  have hInt4 : (985009336257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985009336257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (970243392513455694770049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114502291519 : Int) * (-114502291519 : Int) * (970243392513455694770049 : Int) = (13110774763102059327361 : Int) * 985009336257 * 985009336257 := rfl
  have hBridge8 : (q11EdgeS001G013082P03LogY * q11EdgeS001G013082P03LogY) = N3.frac (13110774763102059327361) (970243392513455694770049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P03LogY ^ 2) = (q11EdgeS001G013082P03LogY * q11EdgeS001G013082P03LogY) := pow_two q11EdgeS001G013082P03LogY
  have hBridge10 : (q11EdgeS001G013082P03LogY ^ 2) = N3.frac (13110774763102059327361) (970243392513455694770049) := hBridge9.trans hBridge8
  have hInt11 : (913360196450304355860161885637351546429486966314617409089341245728427649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (970243392513455694770049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (886181695590699651905838011055662853172227693483966507506600594353109591572497898978013388684801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2253642735092667213813589652142716768846110869316013660645815946881 : Int) * (13110774763102059327361 : Int) * (886181695590699651905838011055662853172227693483966507506600594353109591572497898978013388684801 : Int) = (29547002296301241034880298123595912814783050661931952369201633326261762656600682165911041 : Int) * 913360196450304355860161885637351546429486966314617409089341245728427649 * 970243392513455694770049 := rfl
  have hBridge15 : (q11EdgeS001G013082P03LogP3 * (q11EdgeS001G013082P03LogY ^ 2)) = N3.frac (29547002296301241034880298123595912814783050661931952369201633326261762656600682165911041) (886181695590699651905838011055662853172227693483966507506600594353109591572497898978013388684801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (886181695590699651905838011055662853172227693483966507506600594353109591572497898978013388684801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (886181695590699651905838011055662853172227693483966507506600594353109591572497898978013388684801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29547002296301241034880298123595912814783050661931952369201633326261762656600682165911041 : Int) * 886181695590699651905838011055662853172227693483966507506600594353109591572497898978013388684801 = (29547002296301241034880298123595912814783050661931952369201633326261762656600682165911041 : Int) * 886181695590699651905838011055662853172227693483966507506600594353109591572497898978013388684801 := rfl
  have hBridge19 : (q11EdgeS001G013082P03LogP3 * (q11EdgeS001G013082P03LogY ^ 2)) = q11EdgeS001G013082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P03LogY ^ 2) 3 q11EdgeS001G013082P03LogP3 q11EdgeS001G013082P03LogP4 q11EdgeS001G013082P03LogP3_exact hBridge19
theorem q11EdgeS001G013082P03LogP5_exact : (q11EdgeS001G013082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G013082P03LogP5 := by
  have hBridge1 : q11EdgeS001G013082P03LogP5 = N3.frac (387384092031664906385583042443006963307651263243053444273147193539886671999916895662757549294484912448223292801) (859811934713246912120362294671972982338823855003188358163847687178569838768373622897232191573063930923558476650236325249) := rfl
  have hBridge2 : q11EdgeS001G013082P03LogP4 = N3.frac (29547002296301241034880298123595912814783050661931952369201633326261762656600682165911041) (886181695590699651905838011055662853172227693483966507506600594353109591572497898978013388684801) := rfl
  have hBridge3 : q11EdgeS001G013082P03LogY = N3.frac (-114502291519) (985009336257) := rfl
  have hInt4 : (985009336257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985009336257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (970243392513455694770049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114502291519 : Int) * (-114502291519 : Int) * (970243392513455694770049 : Int) = (13110774763102059327361 : Int) * 985009336257 * 985009336257 := rfl
  have hBridge8 : (q11EdgeS001G013082P03LogY * q11EdgeS001G013082P03LogY) = N3.frac (13110774763102059327361) (970243392513455694770049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P03LogY ^ 2) = (q11EdgeS001G013082P03LogY * q11EdgeS001G013082P03LogY) := pow_two q11EdgeS001G013082P03LogY
  have hBridge10 : (q11EdgeS001G013082P03LogY ^ 2) = N3.frac (13110774763102059327361) (970243392513455694770049) := hBridge9.trans hBridge8
  have hInt11 : (886181695590699651905838011055662853172227693483966507506600594353109591572497898978013388684801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (970243392513455694770049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (859811934713246912120362294671972982338823855003188358163847687178569838768373622897232191573063930923558476650236325249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29547002296301241034880298123595912814783050661931952369201633326261762656600682165911041 : Int) * (13110774763102059327361 : Int) * (859811934713246912120362294671972982338823855003188358163847687178569838768373622897232191573063930923558476650236325249 : Int) = (387384092031664906385583042443006963307651263243053444273147193539886671999916895662757549294484912448223292801 : Int) * 886181695590699651905838011055662853172227693483966507506600594353109591572497898978013388684801 * 970243392513455694770049 := rfl
  have hBridge15 : (q11EdgeS001G013082P03LogP4 * (q11EdgeS001G013082P03LogY ^ 2)) = N3.frac (387384092031664906385583042443006963307651263243053444273147193539886671999916895662757549294484912448223292801) (859811934713246912120362294671972982338823855003188358163847687178569838768373622897232191573063930923558476650236325249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (859811934713246912120362294671972982338823855003188358163847687178569838768373622897232191573063930923558476650236325249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (859811934713246912120362294671972982338823855003188358163847687178569838768373622897232191573063930923558476650236325249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (387384092031664906385583042443006963307651263243053444273147193539886671999916895662757549294484912448223292801 : Int) * 859811934713246912120362294671972982338823855003188358163847687178569838768373622897232191573063930923558476650236325249 = (387384092031664906385583042443006963307651263243053444273147193539886671999916895662757549294484912448223292801 : Int) * 859811934713246912120362294671972982338823855003188358163847687178569838768373622897232191573063930923558476650236325249 := rfl
  have hBridge19 : (q11EdgeS001G013082P03LogP4 * (q11EdgeS001G013082P03LogY ^ 2)) = q11EdgeS001G013082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P03LogY ^ 2) 4 q11EdgeS001G013082P03LogP4 q11EdgeS001G013082P03LogP5 q11EdgeS001G013082P03LogP4_exact hBridge19
theorem q11EdgeS001G013082P03LogP6_exact : (q11EdgeS001G013082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G013082P03LogP6 := by
  have hBridge1 : q11EdgeS001G013082P03LogP6 = N3.frac (5078905577435957811375963140161195199386762391785512727867953081625314513263794892021066187297101498989850421715539026165802613628161) (834226848459738565658956429821557298690379805014698312131248893154579682021800152359593338533183349713806313342848175332990173638772849827667201) := rfl
  have hBridge2 : q11EdgeS001G013082P03LogP5 = N3.frac (387384092031664906385583042443006963307651263243053444273147193539886671999916895662757549294484912448223292801) (859811934713246912120362294671972982338823855003188358163847687178569838768373622897232191573063930923558476650236325249) := rfl
  have hBridge3 : q11EdgeS001G013082P03LogY = N3.frac (-114502291519) (985009336257) := rfl
  have hInt4 : (985009336257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985009336257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (970243392513455694770049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114502291519 : Int) * (-114502291519 : Int) * (970243392513455694770049 : Int) = (13110774763102059327361 : Int) * 985009336257 * 985009336257 := rfl
  have hBridge8 : (q11EdgeS001G013082P03LogY * q11EdgeS001G013082P03LogY) = N3.frac (13110774763102059327361) (970243392513455694770049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P03LogY ^ 2) = (q11EdgeS001G013082P03LogY * q11EdgeS001G013082P03LogY) := pow_two q11EdgeS001G013082P03LogY
  have hBridge10 : (q11EdgeS001G013082P03LogY ^ 2) = N3.frac (13110774763102059327361) (970243392513455694770049) := hBridge9.trans hBridge8
  have hInt11 : (859811934713246912120362294671972982338823855003188358163847687178569838768373622897232191573063930923558476650236325249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (970243392513455694770049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (834226848459738565658956429821557298690379805014698312131248893154579682021800152359593338533183349713806313342848175332990173638772849827667201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (387384092031664906385583042443006963307651263243053444273147193539886671999916895662757549294484912448223292801 : Int) * (13110774763102059327361 : Int) * (834226848459738565658956429821557298690379805014698312131248893154579682021800152359593338533183349713806313342848175332990173638772849827667201 : Int) = (5078905577435957811375963140161195199386762391785512727867953081625314513263794892021066187297101498989850421715539026165802613628161 : Int) * 859811934713246912120362294671972982338823855003188358163847687178569838768373622897232191573063930923558476650236325249 * 970243392513455694770049 := rfl
  have hBridge15 : (q11EdgeS001G013082P03LogP5 * (q11EdgeS001G013082P03LogY ^ 2)) = N3.frac (5078905577435957811375963140161195199386762391785512727867953081625314513263794892021066187297101498989850421715539026165802613628161) (834226848459738565658956429821557298690379805014698312131248893154579682021800152359593338533183349713806313342848175332990173638772849827667201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (834226848459738565658956429821557298690379805014698312131248893154579682021800152359593338533183349713806313342848175332990173638772849827667201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (834226848459738565658956429821557298690379805014698312131248893154579682021800152359593338533183349713806313342848175332990173638772849827667201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5078905577435957811375963140161195199386762391785512727867953081625314513263794892021066187297101498989850421715539026165802613628161 : Int) * 834226848459738565658956429821557298690379805014698312131248893154579682021800152359593338533183349713806313342848175332990173638772849827667201 = (5078905577435957811375963140161195199386762391785512727867953081625314513263794892021066187297101498989850421715539026165802613628161 : Int) * 834226848459738565658956429821557298690379805014698312131248893154579682021800152359593338533183349713806313342848175332990173638772849827667201 := rfl
  have hBridge19 : (q11EdgeS001G013082P03LogP5 * (q11EdgeS001G013082P03LogY ^ 2)) = q11EdgeS001G013082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P03LogY ^ 2) 5 q11EdgeS001G013082P03LogP5 q11EdgeS001G013082P03LogP6 q11EdgeS001G013082P03LogP5_exact hBridge19
def q11EdgeS001G013082P03LogPositive : QI := ⟨((633730369921 : Rat) / 549755813888), ((1267460739847 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G013082P03LogPositive_exact : logPos q11EdgeS001G013082P03LogArgument q11EdgeS001G013082P03LogK = q11EdgeS001G013082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G013082P03LogArgument q11EdgeS001G013082P03LogK q11EdgeS001G013082P03LogDown q11EdgeS001G013082P03LogUp q11EdgeS001G013082P03LogY q11EdgeS001G013082P03LogH0 q11EdgeS001G013082P03LogP6 q11EdgeS001G013082P03LogPositive
    q11EdgeS001G013082P03LogDown_exact q11EdgeS001G013082P03LogUp_exact q11EdgeS001G013082P03LogY_exact q11EdgeS001G013082P03LogH0_exact q11EdgeS001G013082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P03LogDown = N3.frac (435253522369) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G013082P03LogUp = N3.frac (870507044739) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G013082P03LogY = N3.frac (-114502291519) (985009336257) := rfl
  have hBridge7 : q11EdgeS001G013082P03LogH0 = N3.frac (1439527473025965992284714549566927648581351568262085882685817177691227864093048873647365941151851626947808431172102436628) (1433019891188744853533937157786621637231373091671980596939746145297616397947289371495386985955106551539264127750393875415) := rfl
  have hBridge8 : q11EdgeS001G013082P03LogP6 = N3.frac (5078905577435957811375963140161195199386762391785512727867953081625314513263794892021066187297101498989850421715539026165802613628161) (834226848459738565658956429821557298690379805014698312131248893154579682021800152359593338533183349713806313342848175332990173638772849827667201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (435253522369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 435253522368 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G013082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (985009336257 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 985009336256 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-114502291519 : Int) * 1 < (0 : Int) * 985009336257 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114502291518 rfl
  have hBridge16 : q11EdgeS001G013082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G013082P03LogY) = N3.frac (114502291519) (985009336257) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-114502291519) (985009336257))
  have hInt18 : (985009336257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1433019891188744853533937157786621637231373091671980596939746145297616397947289371495386985955106551539264127750393875415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1411537971862903930888388120615349258123669448164547622156201996001679409866258681088981830572995285531402720149625525792847100421655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-114502291519 : Int) * (1439527473025965992284714549566927648581351568262085882685817177691227864093048873647365941151851626947808431172102436628 : Int) * (1411537971862903930888388120615349258123669448164547622156201996001679409866258681088981830572995285531402720149625525792847100421655 : Int) = (-164829194366028567105164490202213124819043104056173185934305873166738796263437994671885291800241113635412397184234120058909479357932 : Int) * 985009336257 * 1433019891188744853533937157786621637231373091671980596939746145297616397947289371495386985955106551539264127750393875415 := rfl
  have hBridge22 : (q11EdgeS001G013082P03LogY * q11EdgeS001G013082P03LogH0) = N3.frac (-164829194366028567105164490202213124819043104056173185934305873166738796263437994671885291800241113635412397184234120058909479357932) (1411537971862903930888388120615349258123669448164547622156201996001679409866258681088981830572995285531402720149625525792847100421655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1411537971862903930888388120615349258123669448164547622156201996001679409866258681088981830572995285531402720149625525792847100421655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1411537971862903930888388120615349258123669448164547622156201996001679409866258681088981830572995285531402720149625525792847100421655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-164829194366028567105164490202213124819043104056173185934305873166738796263437994671885291800241113635412397184234120058909479357932 : Int) * (1411537971862903930888388120615349258123669448164547622156201996001679409866258681088981830572995285531402720149625525792847100421655 : Int) = (-329658388732057134210328980404426249638086208112346371868611746333477592526875989343770583600482227270824794368468240117818958715864 : Int) * 1 * 1411537971862903930888388120615349258123669448164547622156201996001679409866258681088981830572995285531402720149625525792847100421655 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G013082P03LogY * q11EdgeS001G013082P03LogH0)) = N3.frac (-329658388732057134210328980404426249638086208112346371868611746333477592526875989343770583600482227270824794368468240117818958715864) (1411537971862903930888388120615349258123669448164547622156201996001679409866258681088981830572995285531402720149625525792847100421655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (985009336257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (834226848459738565658956429821557298690379805014698312131248893154579682021800152359593338533183349713806313342848175332990173638772849827667201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (821721234289096007347473886765814555733104907088765064561499683314658443488111483880024506775009633270880267614895044062672210891030823288742806491699006657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (114502291519 : Int) * (5078905577435957811375963140161195199386762391785512727867953081625314513263794892021066187297101498989850421715539026165802613628161 : Int) * (821721234289096007347473886765814555733104907088765064561499683314658443488111483880024506775009633270880267614895044062672210891030823288742806491699006657 : Int) = (581546327025047069871155745984135829371646397413810469287221279090076164727792634874419247667086570501067737009477737666258099694263813089866559 : Int) * 985009336257 * 834226848459738565658956429821557298690379805014698312131248893154579682021800152359593338533183349713806313342848175332990173638772849827667201 := rfl
  have hBridge32 : ((-q11EdgeS001G013082P03LogY) * q11EdgeS001G013082P03LogP6) = N3.frac (581546327025047069871155745984135829371646397413810469287221279090076164727792634874419247667086570501067737009477737666258099694263813089866559) (821721234289096007347473886765814555733104907088765064561499683314658443488111483880024506775009633270880267614895044062672210891030823288742806491699006657) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (985009336257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (985009336257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (970243392513455694770049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-114502291519 : Int) * (-114502291519 : Int) * (970243392513455694770049 : Int) = (13110774763102059327361 : Int) * 985009336257 * 985009336257 := rfl
  have hBridge37 : (q11EdgeS001G013082P03LogY * q11EdgeS001G013082P03LogY) = N3.frac (13110774763102059327361) (970243392513455694770049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G013082P03LogY ^ 2) = (q11EdgeS001G013082P03LogY * q11EdgeS001G013082P03LogY) := pow_two q11EdgeS001G013082P03LogY
  have hBridge39 : (q11EdgeS001G013082P03LogY ^ 2) = N3.frac (13110774763102059327361) (970243392513455694770049) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (970243392513455694770049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (970243392513455694770049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 970243392513455694770049 - (13110774763102059327361 : Int) * 1) * (970243392513455694770049 : Int) = (957132617750353635442688 : Int) * 1 * 970243392513455694770049 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G013082P03LogY ^ 2)) = N3.frac (957132617750353635442688) (970243392513455694770049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (821721234289096007347473886765814555733104907088765064561499683314658443488111483880024506775009633270880267614895044062672210891030823288742806491699006657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (970243392513455694770049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (810617420437899752006111198809330144049148456918777416738673699778974547926904891160075465497247511121592433100067271447956165791492174310350655494431965184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (957132617750353635442688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (581546327025047069871155745984135829371646397413810469287221279090076164727792634874419247667086570501067737009477737666258099694263813089866559 : Int) * 970243392513455694770049 * (810617420437899752006111198809330144049148456918777416738673699778974547926904891160075465497247511121592433100067271447956165791492174310350655494431965184 : Int) = (581546327025047069871155745984135829371646397413810469287221279090076164727792634874419247667086570501067737009477737666258099694263813089866559 : Int) * 821721234289096007347473886765814555733104907088765064561499683314658443488111483880024506775009633270880267614895044062672210891030823288742806491699006657 * (957132617750353635442688 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G013082P03LogY) * q11EdgeS001G013082P03LogP6) / ((1 : Rat) - (q11EdgeS001G013082P03LogY ^ 2))) = N3.frac (581546327025047069871155745984135829371646397413810469287221279090076164727792634874419247667086570501067737009477737666258099694263813089866559) (810617420437899752006111198809330144049148456918777416738673699778974547926904891160075465497247511121592433100067271447956165791492174310350655494431965184) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (810617420437899752006111198809330144049148456918777416738673699778974547926904891160075465497247511121592433100067271447956165791492174310350655494431965184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (405308710218949876003055599404665072024574228459388708369336849889487273963452445580037732748623755560796216550033635723978082895746087155175327747215982592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (581546327025047069871155745984135829371646397413810469287221279090076164727792634874419247667086570501067737009477737666258099694263813089866559 : Int) * (405308710218949876003055599404665072024574228459388708369336849889487273963452445580037732748623755560796216550033635723978082895746087155175327747215982592 : Int) = (581546327025047069871155745984135829371646397413810469287221279090076164727792634874419247667086570501067737009477737666258099694263813089866559 : Int) * 1 * 810617420437899752006111198809330144049148456918777416738673699778974547926904891160075465497247511121592433100067271447956165791492174310350655494431965184 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G013082P03LogY) * q11EdgeS001G013082P03LogP6) / ((1 : Rat) - (q11EdgeS001G013082P03LogY ^ 2)))) = N3.frac (581546327025047069871155745984135829371646397413810469287221279090076164727792634874419247667086570501067737009477737666258099694263813089866559) (405308710218949876003055599404665072024574228459388708369336849889487273963452445580037732748623755560796216550033635723978082895746087155175327747215982592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G013082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G013082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G013082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G013082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((870507044739 : Int) * 549755813888 - (435253522369 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G013082P03LogUp - q11EdgeS001G013082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (870507044738 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (435253522369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (870507044738 : Int) = (1 : Int) * 1099511627776 * (435253522369 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G013082P03LogUp - q11EdgeS001G013082P03LogDown) / q11EdgeS001G013082P03LogDown) = N3.frac (1) (870507044738) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1411537971862903930888388120615349258123669448164547622156201996001679409866258681088981830572995285531402720149625525792847100421655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (405308710218949876003055599404665072024574228459388708369336849889487273963452445580037732748623755560796216550033635723978082895746087155175327747215982592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2026543551094749380015277997023325360122871142296943541846684249447436369817262227900188663743118777803981082750168178619890414478730435775876638736079912960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-329658388732057134210328980404426249638086208112346371868611746333477592526875989343770583600482227270824794368468240117818958715864 : Int) * 405308710218949876003055599404665072024574228459388708369336849889487273963452445580037732748623755560796216550033635723978082895746087155175327747215982592 - (581546327025047069871155745984135829371646397413810469287221279090076164727792634874419247667086570501067737009477737666258099694263813089866559 : Int) * 1411537971862903930888388120615349258123669448164547622156201996001679409866258681088981830572995285531402720149625525792847100421655) * (2026543551094749380015277997023325360122871142296943541846684249447436369817262227900188663743118777803981082750168178619890414478730435775876638736079912960 : Int) = (-473290194858624022284420730227631271211726495284068403813034407445357886066805314352936983586378151184867896273808327295937901005996223441064104707921936443 : Int) * 1411537971862903930888388120615349258123669448164547622156201996001679409866258681088981830572995285531402720149625525792847100421655 * 405308710218949876003055599404665072024574228459388708369336849889487273963452445580037732748623755560796216550033635723978082895746087155175327747215982592 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G013082P03LogY * q11EdgeS001G013082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G013082P03LogY) * q11EdgeS001G013082P03LogP6) / ((1 : Rat) - (q11EdgeS001G013082P03LogY ^ 2))))) = N3.frac (-473290194858624022284420730227631271211726495284068403813034407445357886066805314352936983586378151184867896273808327295937901005996223441064104707921936443) (2026543551094749380015277997023325360122871142296943541846684249447436369817262227900188663743118777803981082750168178619890414478730435775876638736079912960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G013082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2026543551094749380015277997023325360122871142296943541846684249447436369817262227900188663743118777803981082750168178619890414478730435775876638736079912960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (193266253575777948380973624899227653515135874013609270271938729233497273427702162542361132025062444477460964465157335149754563758729022576892532228096000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-473290194858624022284420730227631271211726495284068403813034407445357886066805314352936983586378151184867896273808327295937901005996223441064104707921936443 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2026543551094749380015277997023325360122871142296943541846684249447436369817262227900188663743118777803981082750168178619890414478730435775876638736079912960) * (193266253575777948380973624899227653515135874013609270271938729233497273427702162542361132025062444477460964465157335149754563758729022576892532228096000000000000000000000 : Int) = (222787447222509954488163628790984055751092388512560839015122654679288794434969890744745395640892002326919278256750986679668804986585029980394943702638641098569039814763189 : Int) * 2026543551094749380015277997023325360122871142296943541846684249447436369817262227900188663743118777803981082750168178619890414478730435775876638736079912960 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G013082P03LogY * q11EdgeS001G013082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G013082P03LogY) * q11EdgeS001G013082P03LogP6) / ((1 : Rat) - (q11EdgeS001G013082P03LogY ^ 2))))) + ((q11EdgeS001G013082P03LogK : Rat) * L2.lo)) = N3.frac (222787447222509954488163628790984055751092388512560839015122654679288794434969890744745395640892002326919278256750986679668804986585029980394943702638641098569039814763189) (193266253575777948380973624899227653515135874013609270271938729233497273427702162542361132025062444477460964465157335149754563758729022576892532228096000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1411537971862903930888388120615349258123669448164547622156201996001679409866258681088981830572995285531402720149625525792847100421655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (405308710218949876003055599404665072024574228459388708369336849889487273963452445580037732748623755560796216550033635723978082895746087155175327747215982592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2026543551094749380015277997023325360122871142296943541846684249447436369817262227900188663743118777803981082750168178619890414478730435775876638736079912960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-329658388732057134210328980404426249638086208112346371868611746333477592526875989343770583600482227270824794368468240117818958715864 : Int) * 405308710218949876003055599404665072024574228459388708369336849889487273963452445580037732748623755560796216550033635723978082895746087155175327747215982592 + (581546327025047069871155745984135829371646397413810469287221279090076164727792634874419247667086570501067737009477737666258099694263813089866559 : Int) * 1411537971862903930888388120615349258123669448164547622156201996001679409866258681088981830572995285531402720149625525792847100421655) * (2026543551094749380015277997023325360122871142296943541846684249447436369817262227900188663743118777803981082750168178619890414478730435775876638736079912960 : Int) = (-473290194852808559014170259528919713751885136990351939838896302752485673275904552705659057237633958708197030568797649925843123629333642444121466577023270853 : Int) * 1411537971862903930888388120615349258123669448164547622156201996001679409866258681088981830572995285531402720149625525792847100421655 * 405308710218949876003055599404665072024574228459388708369336849889487273963452445580037732748623755560796216550033635723978082895746087155175327747215982592 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G013082P03LogY * q11EdgeS001G013082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G013082P03LogY) * q11EdgeS001G013082P03LogP6) / ((1 : Rat) - (q11EdgeS001G013082P03LogY ^ 2))))) = N3.frac (-473290194852808559014170259528919713751885136990351939838896302752485673275904552705659057237633958708197030568797649925843123629333642444121466577023270853) (2026543551094749380015277997023325360122871142296943541846684249447436369817262227900188663743118777803981082750168178619890414478730435775876638736079912960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2026543551094749380015277997023325360122871142296943541846684249447436369817262227900188663743118777803981082750168178619890414478730435775876638736079912960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (870507044738 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2026543551094749380015277997023325360122871142296943541846684249447436369817262227900188663743118777803981082750168178619890414478730435775876638736079912960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-473290194852808559014170259528919713751885136990351939838896302752485673275904552705659057237633958708197030568797649925843123629333642444121466577023270853 : Int) * 870507044738 + (1 : Int) * 2026543551094749380015277997023325360122871142296943541846684249447436369817262227900188663743118777803981082750168178619890414478730435775876638736079912960) * (2026543551094749380015277997023325360122871142296943541846684249447436369817262227900188663743118777803981082750168178619890414478730435775876638736079912960 : Int) = (-473290194850480555394504336746677612809473170861996475159197960635188219486568052548301427502279102786949327135023740166848660195121642661578323139508436933 : Int) * 2026543551094749380015277997023325360122871142296943541846684249447436369817262227900188663743118777803981082750168178619890414478730435775876638736079912960 * 870507044738 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G013082P03LogY * q11EdgeS001G013082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G013082P03LogY) * q11EdgeS001G013082P03LogP6) / ((1 : Rat) - (q11EdgeS001G013082P03LogY ^ 2))))) + ((q11EdgeS001G013082P03LogUp - q11EdgeS001G013082P03LogDown) / q11EdgeS001G013082P03LogDown)) = N3.frac (-473290194850480555394504336746677612809473170861996475159197960635188219486568052548301427502279102786949327135023740166848660195121642661578323139508436933) (2026543551094749380015277997023325360122871142296943541846684249447436369817262227900188663743118777803981082750168178619890414478730435775876638736079912960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G013082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2026543551094749380015277997023325360122871142296943541846684249447436369817262227900188663743118777803981082750168178619890414478730435775876638736079912960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (193266253575777948380973624899227653515135874013609270271938729233497273427702162542361132025062444477460964465157335149754563758729022576892532228096000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-473290194850480555394504336746677612809473170861996475159197960635188219486568052548301427502279102786949327135023740166848660195121642661578323139508436933 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2026543551094749380015277997023325360122871142296943541846684249447436369817262227900188663743118777803981082750168178619890414478730435775876638736079912960) * (193266253575777948380973624899227653515135874013609270271938729233497273427702162542361132025062444477460964465157335149754563758729022576892532228096000000000000000000000 : Int) = (222787447223286576010491956025551999053464737337645389812974425947634012489162493884959402906339005963634113086679463460054509310961605177302517631220924154976181812813131 : Int) * 2026543551094749380015277997023325360122871142296943541846684249447436369817262227900188663743118777803981082750168178619890414478730435775876638736079912960 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G013082P03LogY * q11EdgeS001G013082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G013082P03LogY) * q11EdgeS001G013082P03LogP6) / ((1 : Rat) - (q11EdgeS001G013082P03LogY ^ 2))))) + ((q11EdgeS001G013082P03LogUp - q11EdgeS001G013082P03LogDown) / q11EdgeS001G013082P03LogDown)) + ((q11EdgeS001G013082P03LogK : Rat) * L2.hi)) = N3.frac (222787447223286576010491956025551999053464737337645389812974425947634012489162493884959402906339005963634113086679463460054509310961605177302517631220924154976181812813131) (193266253575777948380973624899227653515135874013609270271938729233497273427702162542361132025062444477460964465157335149754563758729022576892532228096000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (193266253575777948380973624899227653515135874013609270271938729233497273427702162542361132025062444477460964465157335149754563758729022576892532228096000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1267460739842 : Int) * 193266253575777948380973624899227653515135874013609270271938729233497273427702162542361132025062444477460964465157335149754563758729022576892532228096000000000000000000000 ≤ (222787447222509954488163628790984055751092388512560839015122654679288794434969890744745395640892002326919278256750986679668804986585029980394943702638641098569039814763189 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34513661986751725950223593066179561165063852168600440737397855425244516339506817768014663439274224752173185415670009014164816272075686700707921603465831047627453354737664 rfl
  have hInt115 : (222787447222509954488163628790984055751092388512560839015122654679288794434969890744745395640892002326919278256750986679668804986585029980394943702638641098569039814763189 : Int) * 1099511627776 < ((1267460739842 : Int)+1) * 193266253575777948380973624899227653515135874013609270271938729233497273427702162542361132025062444477460964465157335149754563758729022576892532228096000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 158752591589026222430750031833048092350072021845008829534540873808252757088195344774346468585788219725287779049487326135589747486653335876184610624630168952372546645262335 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G013082P03LogY * q11EdgeS001G013082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G013082P03LogY) * q11EdgeS001G013082P03LogP6) / ((1 : Rat) - (q11EdgeS001G013082P03LogY ^ 2))))) + ((q11EdgeS001G013082P03LogK : Rat) * L2.lo))) = N3.frac (1267460739842) 1099511627776 := root129_rdn_cert (1267460739842 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (193266253575777948380973624899227653515135874013609270271938729233497273427702162542361132025062444477460964465157335149754563758729022576892532228096000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1267460739847 : Int)-1) * 193266253575777948380973624899227653515135874013609270271938729233497273427702162542361132025062444477460964465157335149754563758729022576892532228096000000000000000000000 < (222787447223286576010491956025551999053464737337645389812974425947634012489162493884959402906339005963634113086679463460054509310961605177302517631220924154976181812813131 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115353041864734139621321009929167166225715904689923910872721743162227882744170461026095624205144247823968954013146099230677072393073928031703007995682955515492199517126655 rfl
  have hInt119 : (222787447223286576010491956025551999053464737337645389812974425947634012489162493884959402906339005963634113086679463460054509310961605177302517631220924154976181812813131 : Int) * 1099511627776 ≤ (1267460739847 : Int) * 193266253575777948380973624899227653515135874013609270271938729233497273427702162542361132025062444477460964465157335149754563758729022576892532228096000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77913211711043808759652614970060487289419969323685359399216986071269390683531701516265507819918196653492010452011235919077491365655094545189524232413044484507800482873344 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G013082P03LogY * q11EdgeS001G013082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G013082P03LogY) * q11EdgeS001G013082P03LogP6) / ((1 : Rat) - (q11EdgeS001G013082P03LogY ^ 2))))) + ((q11EdgeS001G013082P03LogUp - q11EdgeS001G013082P03LogDown) / q11EdgeS001G013082P03LogDown)) + ((q11EdgeS001G013082P03LogK : Rat) * L2.hi))) = N3.frac (1267460739847) 1099511627776 := root129_rup_cert (1267460739847 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G013082P03LogPositive.lo = N3.frac (633730369921) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G013082P03LogPositive.hi = N3.frac (1267460739847) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1267460739842 : Int) * 549755813888 = (633730369921 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G013082P03LogY * q11EdgeS001G013082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G013082P03LogY) * q11EdgeS001G013082P03LogP6) / ((1 : Rat) - (q11EdgeS001G013082P03LogY ^ 2))))) + ((q11EdgeS001G013082P03LogK : Rat) * L2.lo))) = q11EdgeS001G013082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1267460739847 : Int) * 1099511627776 = (1267460739847 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G013082P03LogY * q11EdgeS001G013082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G013082P03LogY) * q11EdgeS001G013082P03LogP6) / ((1 : Rat) - (q11EdgeS001G013082P03LogY ^ 2))))) + ((q11EdgeS001G013082P03LogUp - q11EdgeS001G013082P03LogDown) / q11EdgeS001G013082P03LogDown)) + ((q11EdgeS001G013082P03LogK : Rat) * L2.hi))) = q11EdgeS001G013082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G013082P03LogValue : QI := ⟨((633730369921 : Rat) / 549755813888), ((1267460739847 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G013082P03LogValue_exact : logI q11EdgeS001G013082P03LogArgument = q11EdgeS001G013082P03LogValue := by
  refine q11LogI082_exact q11EdgeS001G013082P03LogArgument q11EdgeS001G013082P03LogK q11EdgeS001G013082P03LogPositive q11EdgeS001G013082P03LogValue q11EdgeS001G013082P03LogK_exact q11EdgeS001G013082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P03LogArgument = N3.frac (1212147480604169809338876456792977378641) (382756882198312602031237832367001562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (382756882198312602031237832367001562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 382756882198312602031237832367001562499 rfl
  have hInt7 : (0 : Int) * 382756882198312602031237832367001562500 < (1212147480604169809338876456792977378641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1212147480604169809338876456792977378640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G013082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G013082P03LogPositive.lo = N3.frac (633730369921) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G013082P03LogPositive.hi = N3.frac (1267460739847) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G013082P03LogValue.lo = N3.frac (633730369921) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G013082P03LogValue.hi = N3.frac (1267460739847) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (633730369921 : Int) * 549755813888 = (633730369921 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G013082P03LogPositive.lo = q11EdgeS001G013082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1267460739847 : Int) * 1099511627776 = (1267460739847 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G013082P03LogPositive.hi = q11EdgeS001G013082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G013082P03AtanMagnitude : Rat := ((34767446503117610871 : Rat) / 1836339907812500000)
def q11EdgeS001G013082P03AtanReduced : Rat := ((1836339907812500000 : Rat) / 34767446503117610871)
def q11EdgeS001G013082P03AtanRatio : Rat := ((1836339907812500000 : Rat) / 34767446503117610871)
def q11EdgeS001G013082P03AtanDown : Rat := ((29036890601 : Rat) / 549755813888)
def q11EdgeS001G013082P03AtanUp : Rat := ((58073781203 : Rat) / 1099511627776)
def q11EdgeS001G013082P03AtanIndex : Nat := 0
theorem q11EdgeS001G013082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G013082P03AtanArgument = q11EdgeS001G013082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G013082P03AtanArgument = N3.frac (34767446503117610871) (1836339907812500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1836339907812500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1836339907812499999 rfl
  have hInt5 : (0 : Int) * 1836339907812500000 ≤ (34767446503117610871 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34767446503117610871 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G013082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G013082P03AtanMagnitude = N3.frac (34767446503117610871) (1836339907812500000) := rfl
  have hInt8 : (1836339907812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1836339907812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34767446503117610871 : Int) * 1836339907812500000 = (34767446503117610871 : Int) * 1836339907812500000 := rfl
  have hBridge11 : q11EdgeS001G013082P03AtanArgument = q11EdgeS001G013082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G013082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G013082P03AtanMagnitude = q11EdgeS001G013082P03AtanReduced := by
  have hBridge1 : q11EdgeS001G013082P03AtanMagnitude = N3.frac (34767446503117610871) (1836339907812500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1836339907812500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1836339907812499999 rfl
  have hInt5 : (1 : Int) * 1836339907812500000 < (34767446503117610871 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32931106595305110870 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G013082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1836339907812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34767446503117610871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34767446503117610871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1836339907812500000 * (34767446503117610871 : Int) = (1836339907812500000 : Int) * 1 * (34767446503117610871 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G013082P03AtanMagnitude) = N3.frac (1836339907812500000) (34767446503117610871) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G013082P03AtanReduced = N3.frac (1836339907812500000) (34767446503117610871) := rfl
  have hInt14 : (34767446503117610871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34767446503117610871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1836339907812500000 : Int) * 34767446503117610871 = (1836339907812500000 : Int) * 34767446503117610871 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G013082P03AtanMagnitude) = q11EdgeS001G013082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G013082P03AtanIndex_exact : atIdx q11EdgeS001G013082P03AtanReduced = q11EdgeS001G013082P03AtanIndex := by
  have hBridge1 : q11EdgeS001G013082P03AtanReduced = N3.frac (1836339907812500000) (34767446503117610871) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34767446503117610871 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34767446503117610870 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1836339907812500000 : Int) * 8 < (1 : Int) * 34767446503117610871 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20076727240617610870 rfl
  have hBridge13 : q11EdgeS001G013082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G013082P03AtanIndex]
theorem q11EdgeS001G013082P03AtanRatio_exact : (q11EdgeS001G013082P03AtanReduced - (q11EdgeS001G013082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G013082P03AtanReduced * ((q11EdgeS001G013082P03AtanIndex : Rat) / 4)) = q11EdgeS001G013082P03AtanRatio := by
  have hBridge1 : q11EdgeS001G013082P03AtanReduced = N3.frac (1836339907812500000) (34767446503117610871) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G013082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G013082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G013082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G013082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34767446503117610871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34767446503117610871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1836339907812500000 : Int) * 1 - (0 : Int) * 34767446503117610871) * (34767446503117610871 : Int) = (1836339907812500000 : Int) * 34767446503117610871 * 1 := rfl
  have hBridge16 : (q11EdgeS001G013082P03AtanReduced - ((q11EdgeS001G013082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (1836339907812500000) (34767446503117610871) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34767446503117610871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1836339907812500000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34767446503117610871 * 1 := rfl
  have hBridge22 : (q11EdgeS001G013082P03AtanReduced * ((q11EdgeS001G013082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G013082P03AtanReduced * ((q11EdgeS001G013082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34767446503117610871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34767446503117610871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1836339907812500000 : Int) * 1 * (34767446503117610871 : Int) = (1836339907812500000 : Int) * 34767446503117610871 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G013082P03AtanReduced - ((q11EdgeS001G013082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G013082P03AtanReduced * ((q11EdgeS001G013082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1836339907812500000) (34767446503117610871) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G013082P03AtanRatio = N3.frac (1836339907812500000) (34767446503117610871) := rfl
  have hInt35 : (34767446503117610871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34767446503117610871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1836339907812500000 : Int) * 34767446503117610871 = (1836339907812500000 : Int) * 34767446503117610871 := rfl
  have hBridge38 : ((q11EdgeS001G013082P03AtanReduced - ((q11EdgeS001G013082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G013082P03AtanReduced * ((q11EdgeS001G013082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G013082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G013082P03AtanDown_exact : rdn q11EdgeS001G013082P03AtanRatio = q11EdgeS001G013082P03AtanDown := by
  have hBridge1 : q11EdgeS001G013082P03AtanRatio = N3.frac (1836339907812500000) (34767446503117610871) := rfl
  have hInt2 : 0 < (34767446503117610871 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (58073781202 : Int) * 34767446503117610871 ≤ (1836339907812500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14659509804569353058 rfl
  have hInt4 : (1836339907812500000 : Int) * 1099511627776 < ((58073781202 : Int)+1) * 34767446503117610871 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20107936698548257812 rfl
  have hBridge5 : (rdn q11EdgeS001G013082P03AtanRatio) = N3.frac (58073781202) 1099511627776 := root129_rdn_cert (58073781202 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G013082P03AtanDown = N3.frac (29036890601) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (58073781202 : Int) * 549755813888 = (29036890601 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G013082P03AtanRatio) = q11EdgeS001G013082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G013082P03AtanUp_exact : rup q11EdgeS001G013082P03AtanRatio = q11EdgeS001G013082P03AtanUp := by
  have hBridge1 : q11EdgeS001G013082P03AtanRatio = N3.frac (1836339907812500000) (34767446503117610871) := rfl
  have hInt2 : 0 < (34767446503117610871 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((58073781203 : Int)-1) * 34767446503117610871 < (1836339907812500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14659509804569353057 rfl
  have hInt4 : (1836339907812500000 : Int) * 1099511627776 ≤ (58073781203 : Int) * 34767446503117610871 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20107936698548257813 rfl
  have hBridge5 : (rup q11EdgeS001G013082P03AtanRatio) = N3.frac (58073781203) 1099511627776 := root129_rup_cert (58073781203 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G013082P03AtanUp = N3.frac (58073781203) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (58073781203 : Int) * 1099511627776 = (58073781203 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G013082P03AtanRatio) = q11EdgeS001G013082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G013082P03AtanH0 : Rat := ((8729677140498928347541880647948621497897973236728936851116993607866785359385325980560903262474212460352847402393616397397 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G013082P03AtanH1 : Rat := ((9620874161910569831481732153499320785666394245249656154207809975739582848269757368807229730503163 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G013082P03AtanH2 : Rat := ((19093600607173422095325401996955160144129049957607836197197028017500507317 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G013082P03AtanH3 : Rat := ((9023464739188370921653580882797496239276285041439 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G013082P03AtanH4 : Rat := ((3316957734798260251171175 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G013082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G013082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G013082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G013082P03AtanP1 : Rat := ((843141015774442141201 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G013082P03AtanP2 : Rat := ((710886772481158091581729548097989621722401 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G013082P03AtanP3 : Rat := ((599377795450378375943458602511571773238388426987187252066743601 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G013082P03AtanP4 : Rat := ((505360003288677829323945294343369202772129455740960414909110596374795241921905204801 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G013082P03AtanP5 : Rat := ((426089746504591246048416059139035088157301081736159221891680786697093154750220200571645078246432865106001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G013082P03AtanP6 : Rat := ((359253741678955620980183205211802033303709891949233295788346620899440962184141710750800987949400324619012420124003612274447201 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G013082P03AtanH6_exact : hsum (-q11EdgeS001G013082P03AtanDown ^ 2) 6 0 = q11EdgeS001G013082P03AtanH6 := by
  have hBridge1 : q11EdgeS001G013082P03AtanDown = N3.frac (29036890601) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29036890601 : Int) * (29036890601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (843141015774442141201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G013082P03AtanDown * q11EdgeS001G013082P03AtanDown) = N3.frac (843141015774442141201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P03AtanDown ^ 2) = (q11EdgeS001G013082P03AtanDown * q11EdgeS001G013082P03AtanDown) := pow_two q11EdgeS001G013082P03AtanDown
  have hBridge8 : (q11EdgeS001G013082P03AtanDown ^ 2) = N3.frac (843141015774442141201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P03AtanDown ^ 2)) = N3.frac (-843141015774442141201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (843141015774442141201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G013082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G013082P03AtanH5_exact : hsum (-q11EdgeS001G013082P03AtanDown ^ 2) 5 1 = q11EdgeS001G013082P03AtanH5 := by
  have hBridge1 : q11EdgeS001G013082P03AtanDown = N3.frac (29036890601) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29036890601 : Int) * (29036890601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (843141015774442141201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G013082P03AtanDown * q11EdgeS001G013082P03AtanDown) = N3.frac (843141015774442141201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P03AtanDown ^ 2) = (q11EdgeS001G013082P03AtanDown * q11EdgeS001G013082P03AtanDown) := pow_two q11EdgeS001G013082P03AtanDown
  have hBridge8 : (q11EdgeS001G013082P03AtanDown ^ 2) = N3.frac (843141015774442141201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P03AtanDown ^ 2)) = N3.frac (-843141015774442141201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (843141015774442141201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-843141015774442141201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G013082P03AtanDown ^ 2)) * q11EdgeS001G013082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G013082P03AtanDown ^ 2)) * q11EdgeS001G013082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G013082P03AtanDown ^ 2)) * q11EdgeS001G013082P03AtanH6)) = q11EdgeS001G013082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082P03AtanDown ^ 2) 5 0 q11EdgeS001G013082P03AtanH6 q11EdgeS001G013082P03AtanH5 q11EdgeS001G013082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fb4f3eb6f80e794f : q11EdgeS001G013082P03AtanH4 = N3.frac (3316957734798260251171175) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G013082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P03AtanH4_exact : hsum (-q11EdgeS001G013082P03AtanDown ^ 2) 4 2 = q11EdgeS001G013082P03AtanH4 := by
  have hBridge1 : q11EdgeS001G013082P03AtanDown = N3.frac (29036890601) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29036890601 : Int) * (29036890601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (843141015774442141201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G013082P03AtanDown * q11EdgeS001G013082P03AtanDown) = N3.frac (843141015774442141201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P03AtanDown ^ 2) = (q11EdgeS001G013082P03AtanDown * q11EdgeS001G013082P03AtanDown) := pow_two q11EdgeS001G013082P03AtanDown
  have hBridge8 : (q11EdgeS001G013082P03AtanDown ^ 2) = N3.frac (843141015774442141201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P03AtanDown ^ 2)) = N3.frac (-843141015774442141201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (843141015774442141201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P03AtanH4 = N3.frac (3316957734798260251171175) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fb4f3eb6f80e794f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-843141015774442141201 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-843141015774442141201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G013082P03AtanDown ^ 2)) * q11EdgeS001G013082P03AtanH5) = N3.frac (-843141015774442141201) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-843141015774442141201 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3316957734798260251171175 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G013082P03AtanDown ^ 2)) * q11EdgeS001G013082P03AtanH5)) = N3.frac (3316957734798260251171175) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3316957734798260251171175 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3316957734798260251171175 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G013082P03AtanDown ^ 2)) * q11EdgeS001G013082P03AtanH5)) = q11EdgeS001G013082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082P03AtanDown ^ 2) 4 1 q11EdgeS001G013082P03AtanH5 q11EdgeS001G013082P03AtanH4 q11EdgeS001G013082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3e7b05eb4e1ff9bb : q11EdgeS001G013082P03AtanH3 = N3.frac (9023464739188370921653580882797496239276285041439) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G013082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P03AtanH3_exact : hsum (-q11EdgeS001G013082P03AtanDown ^ 2) 3 3 = q11EdgeS001G013082P03AtanH3 := by
  have hBridge1 : q11EdgeS001G013082P03AtanDown = N3.frac (29036890601) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29036890601 : Int) * (29036890601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (843141015774442141201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G013082P03AtanDown * q11EdgeS001G013082P03AtanDown) = N3.frac (843141015774442141201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P03AtanDown ^ 2) = (q11EdgeS001G013082P03AtanDown * q11EdgeS001G013082P03AtanDown) := pow_two q11EdgeS001G013082P03AtanDown
  have hBridge8 : (q11EdgeS001G013082P03AtanDown ^ 2) = N3.frac (843141015774442141201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P03AtanDown ^ 2)) = N3.frac (-843141015774442141201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (843141015774442141201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P03AtanH3 = N3.frac (9023464739188370921653580882797496239276285041439) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3e7b05eb4e1ff9bb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082P03AtanH4 = N3.frac (3316957734798260251171175) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fb4f3eb6f80e794f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-843141015774442141201 : Int) * (3316957734798260251171175 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-2796663113798697818817002804929277834971081175 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082P03AtanDown ^ 2)) * q11EdgeS001G013082P03AtanH4) = N3.frac (-2796663113798697818817002804929277834971081175) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-2796663113798697818817002804929277834971081175 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9023464739188370921653580882797496239276285041439 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G013082P03AtanDown ^ 2)) * q11EdgeS001G013082P03AtanH4)) = N3.frac (9023464739188370921653580882797496239276285041439) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9023464739188370921653580882797496239276285041439 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9023464739188370921653580882797496239276285041439 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G013082P03AtanDown ^ 2)) * q11EdgeS001G013082P03AtanH4)) = q11EdgeS001G013082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082P03AtanDown ^ 2) 3 2 q11EdgeS001G013082P03AtanH4 q11EdgeS001G013082P03AtanH3 q11EdgeS001G013082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_84789f8ac775adb6 : q11EdgeS001G013082P03AtanH2 = N3.frac (19093600607173422095325401996955160144129049957607836197197028017500507317) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G013082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P03AtanH2_exact : hsum (-q11EdgeS001G013082P03AtanDown ^ 2) 2 4 = q11EdgeS001G013082P03AtanH2 := by
  have hBridge1 : q11EdgeS001G013082P03AtanDown = N3.frac (29036890601) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29036890601 : Int) * (29036890601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (843141015774442141201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G013082P03AtanDown * q11EdgeS001G013082P03AtanDown) = N3.frac (843141015774442141201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P03AtanDown ^ 2) = (q11EdgeS001G013082P03AtanDown * q11EdgeS001G013082P03AtanDown) := pow_two q11EdgeS001G013082P03AtanDown
  have hBridge8 : (q11EdgeS001G013082P03AtanDown ^ 2) = N3.frac (843141015774442141201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P03AtanDown ^ 2)) = N3.frac (-843141015774442141201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (843141015774442141201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P03AtanH2 = N3.frac (19093600607173422095325401996955160144129049957607836197197028017500507317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_84789f8ac775adb6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082P03AtanH3 = N3.frac (9023464739188370921653580882797496239276285041439) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3e7b05eb4e1ff9bb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-843141015774442141201 : Int) * (9023464739188370921653580882797496239276285041439 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-7608053226004144688748250655350882013084822649695066742697826174228239 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082P03AtanDown ^ 2)) * q11EdgeS001G013082P03AtanH3) = N3.frac (-7608053226004144688748250655350882013084822649695066742697826174228239) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-7608053226004144688748250655350882013084822649695066742697826174228239 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19093600607173422095325401996955160144129049957607836197197028017500507317 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G013082P03AtanDown ^ 2)) * q11EdgeS001G013082P03AtanH3)) = N3.frac (19093600607173422095325401996955160144129049957607836197197028017500507317) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19093600607173422095325401996955160144129049957607836197197028017500507317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19093600607173422095325401996955160144129049957607836197197028017500507317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G013082P03AtanDown ^ 2)) * q11EdgeS001G013082P03AtanH3)) = q11EdgeS001G013082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082P03AtanDown ^ 2) 2 3 q11EdgeS001G013082P03AtanH3 q11EdgeS001G013082P03AtanH2 q11EdgeS001G013082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ee8bbd29d9e06312 : q11EdgeS001G013082P03AtanH1 = N3.frac (9620874161910569831481732153499320785666394245249656154207809975739582848269757368807229730503163) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G013082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P03AtanH1_exact : hsum (-q11EdgeS001G013082P03AtanDown ^ 2) 1 5 = q11EdgeS001G013082P03AtanH1 := by
  have hBridge1 : q11EdgeS001G013082P03AtanDown = N3.frac (29036890601) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29036890601 : Int) * (29036890601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (843141015774442141201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G013082P03AtanDown * q11EdgeS001G013082P03AtanDown) = N3.frac (843141015774442141201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P03AtanDown ^ 2) = (q11EdgeS001G013082P03AtanDown * q11EdgeS001G013082P03AtanDown) := pow_two q11EdgeS001G013082P03AtanDown
  have hBridge8 : (q11EdgeS001G013082P03AtanDown ^ 2) = N3.frac (843141015774442141201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P03AtanDown ^ 2)) = N3.frac (-843141015774442141201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (843141015774442141201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P03AtanH1 = N3.frac (9620874161910569831481732153499320785666394245249656154207809975739582848269757368807229730503163) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ee8bbd29d9e06312
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082P03AtanH2 = N3.frac (19093600607173422095325401996955160144129049957607836197197028017500507317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_84789f8ac775adb6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-843141015774442141201 : Int) * (19093600607173422095325401996955160144129049957607836197197028017500507317 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-16098597810723704323932184882838168888776548976648335201694153302072555154616987741681247667717 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082P03AtanDown ^ 2)) * q11EdgeS001G013082P03AtanH2) = N3.frac (-16098597810723704323932184882838168888776548976648335201694153302072555154616987741681247667717) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-16098597810723704323932184882838168888776548976648335201694153302072555154616987741681247667717 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9620874161910569831481732153499320785666394245249656154207809975739582848269757368807229730503163 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G013082P03AtanDown ^ 2)) * q11EdgeS001G013082P03AtanH2)) = N3.frac (9620874161910569831481732153499320785666394245249656154207809975739582848269757368807229730503163) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9620874161910569831481732153499320785666394245249656154207809975739582848269757368807229730503163 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9620874161910569831481732153499320785666394245249656154207809975739582848269757368807229730503163 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G013082P03AtanDown ^ 2)) * q11EdgeS001G013082P03AtanH2)) = q11EdgeS001G013082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082P03AtanDown ^ 2) 1 4 q11EdgeS001G013082P03AtanH2 q11EdgeS001G013082P03AtanH1 q11EdgeS001G013082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9d976558e0495694 : q11EdgeS001G013082P03AtanH0 = N3.frac (8729677140498928347541880647948621497897973236728936851116993607866785359385325980560903262474212460352847402393616397397) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G013082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P03AtanH0_exact : hsum (-q11EdgeS001G013082P03AtanDown ^ 2) 0 6 = q11EdgeS001G013082P03AtanH0 := by
  have hBridge1 : q11EdgeS001G013082P03AtanDown = N3.frac (29036890601) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29036890601 : Int) * (29036890601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (843141015774442141201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G013082P03AtanDown * q11EdgeS001G013082P03AtanDown) = N3.frac (843141015774442141201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082P03AtanDown ^ 2) = (q11EdgeS001G013082P03AtanDown * q11EdgeS001G013082P03AtanDown) := pow_two q11EdgeS001G013082P03AtanDown
  have hBridge8 : (q11EdgeS001G013082P03AtanDown ^ 2) = N3.frac (843141015774442141201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082P03AtanDown ^ 2)) = N3.frac (-843141015774442141201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (843141015774442141201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082P03AtanH0 = N3.frac (8729677140498928347541880647948621497897973236728936851116993607866785359385325980560903262474212460352847402393616397397) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9d976558e0495694
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082P03AtanH1 = N3.frac (9620874161910569831481732153499320785666394245249656154207809975739582848269757368807229730503163) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ee8bbd29d9e06312
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-843141015774442141201 : Int) * (9620874161910569831481732153499320785666394245249656154207809975739582848269757368807229730503163 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-8111753613511362573119284659226299516509743889480601967219937458745900661895444626324422209066432152430420736823118763 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082P03AtanDown ^ 2)) * q11EdgeS001G013082P03AtanH1) = N3.frac (-8111753613511362573119284659226299516509743889480601967219937458745900661895444626324422209066432152430420736823118763) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-8111753613511362573119284659226299516509743889480601967219937458745900661895444626324422209066432152430420736823118763 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8729677140498928347541880647948621497897973236728936851116993607866785359385325980560903262474212460352847402393616397397 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G013082P03AtanDown ^ 2)) * q11EdgeS001G013082P03AtanH1)) = N3.frac (8729677140498928347541880647948621497897973236728936851116993607866785359385325980560903262474212460352847402393616397397) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8729677140498928347541880647948621497897973236728936851116993607866785359385325980560903262474212460352847402393616397397 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8729677140498928347541880647948621497897973236728936851116993607866785359385325980560903262474212460352847402393616397397 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G013082P03AtanDown ^ 2)) * q11EdgeS001G013082P03AtanH1)) = q11EdgeS001G013082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082P03AtanDown ^ 2) 0 5 q11EdgeS001G013082P03AtanH1 q11EdgeS001G013082P03AtanH0 q11EdgeS001G013082P03AtanH1_exact hBridge33
theorem q11EdgeS001G013082P03AtanP0_exact : (q11EdgeS001G013082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G013082P03AtanP0 := by
  have hBridge1 : q11EdgeS001G013082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G013082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fde56c40141c22db : q11EdgeS001G013082P03AtanP1 = N3.frac (843141015774442141201) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G013082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P03AtanP1_exact : (q11EdgeS001G013082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G013082P03AtanP1 := by
  have hBridge1 : q11EdgeS001G013082P03AtanP1 = N3.frac (843141015774442141201) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fde56c40141c22db
  have hBridge2 : q11EdgeS001G013082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G013082P03AtanDown = N3.frac (29036890601) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29036890601 : Int) * (29036890601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (843141015774442141201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G013082P03AtanDown * q11EdgeS001G013082P03AtanDown) = N3.frac (843141015774442141201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P03AtanDown ^ 2) = (q11EdgeS001G013082P03AtanDown * q11EdgeS001G013082P03AtanDown) := pow_two q11EdgeS001G013082P03AtanDown
  have hBridge10 : (q11EdgeS001G013082P03AtanDown ^ 2) = N3.frac (843141015774442141201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (843141015774442141201 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (843141015774442141201 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P03AtanP0 * (q11EdgeS001G013082P03AtanDown ^ 2)) = N3.frac (843141015774442141201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (843141015774442141201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (843141015774442141201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082P03AtanP0 * (q11EdgeS001G013082P03AtanDown ^ 2)) = q11EdgeS001G013082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P03AtanDown ^ 2) 0 q11EdgeS001G013082P03AtanP0 q11EdgeS001G013082P03AtanP1 q11EdgeS001G013082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7ab9f2bf16fc07a3 : q11EdgeS001G013082P03AtanP2 = N3.frac (710886772481158091581729548097989621722401) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G013082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P03AtanP2_exact : (q11EdgeS001G013082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G013082P03AtanP2 := by
  have hBridge1 : q11EdgeS001G013082P03AtanP2 = N3.frac (710886772481158091581729548097989621722401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7ab9f2bf16fc07a3
  have hBridge2 : q11EdgeS001G013082P03AtanP1 = N3.frac (843141015774442141201) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fde56c40141c22db
  have hBridge3 : q11EdgeS001G013082P03AtanDown = N3.frac (29036890601) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29036890601 : Int) * (29036890601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (843141015774442141201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G013082P03AtanDown * q11EdgeS001G013082P03AtanDown) = N3.frac (843141015774442141201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P03AtanDown ^ 2) = (q11EdgeS001G013082P03AtanDown * q11EdgeS001G013082P03AtanDown) := pow_two q11EdgeS001G013082P03AtanDown
  have hBridge10 : (q11EdgeS001G013082P03AtanDown ^ 2) = N3.frac (843141015774442141201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (843141015774442141201 : Int) * (843141015774442141201 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (710886772481158091581729548097989621722401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P03AtanP1 * (q11EdgeS001G013082P03AtanDown ^ 2)) = N3.frac (710886772481158091581729548097989621722401) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (710886772481158091581729548097989621722401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (710886772481158091581729548097989621722401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082P03AtanP1 * (q11EdgeS001G013082P03AtanDown ^ 2)) = q11EdgeS001G013082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P03AtanDown ^ 2) 1 q11EdgeS001G013082P03AtanP1 q11EdgeS001G013082P03AtanP2 q11EdgeS001G013082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_598e70ca513256f0 : q11EdgeS001G013082P03AtanP3 = N3.frac (599377795450378375943458602511571773238388426987187252066743601) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G013082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P03AtanP3_exact : (q11EdgeS001G013082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G013082P03AtanP3 := by
  have hBridge1 : q11EdgeS001G013082P03AtanP3 = N3.frac (599377795450378375943458602511571773238388426987187252066743601) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_598e70ca513256f0
  have hBridge2 : q11EdgeS001G013082P03AtanP2 = N3.frac (710886772481158091581729548097989621722401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7ab9f2bf16fc07a3
  have hBridge3 : q11EdgeS001G013082P03AtanDown = N3.frac (29036890601) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29036890601 : Int) * (29036890601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (843141015774442141201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G013082P03AtanDown * q11EdgeS001G013082P03AtanDown) = N3.frac (843141015774442141201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P03AtanDown ^ 2) = (q11EdgeS001G013082P03AtanDown * q11EdgeS001G013082P03AtanDown) := pow_two q11EdgeS001G013082P03AtanDown
  have hBridge10 : (q11EdgeS001G013082P03AtanDown ^ 2) = N3.frac (843141015774442141201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (710886772481158091581729548097989621722401 : Int) * (843141015774442141201 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (599377795450378375943458602511571773238388426987187252066743601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P03AtanP2 * (q11EdgeS001G013082P03AtanDown ^ 2)) = N3.frac (599377795450378375943458602511571773238388426987187252066743601) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (599377795450378375943458602511571773238388426987187252066743601 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (599377795450378375943458602511571773238388426987187252066743601 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082P03AtanP2 * (q11EdgeS001G013082P03AtanDown ^ 2)) = q11EdgeS001G013082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P03AtanDown ^ 2) 2 q11EdgeS001G013082P03AtanP2 q11EdgeS001G013082P03AtanP3 q11EdgeS001G013082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_607601b8864366bd : q11EdgeS001G013082P03AtanP4 = N3.frac (505360003288677829323945294343369202772129455740960414909110596374795241921905204801) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G013082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P03AtanP4_exact : (q11EdgeS001G013082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G013082P03AtanP4 := by
  have hBridge1 : q11EdgeS001G013082P03AtanP4 = N3.frac (505360003288677829323945294343369202772129455740960414909110596374795241921905204801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_607601b8864366bd
  have hBridge2 : q11EdgeS001G013082P03AtanP3 = N3.frac (599377795450378375943458602511571773238388426987187252066743601) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_598e70ca513256f0
  have hBridge3 : q11EdgeS001G013082P03AtanDown = N3.frac (29036890601) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29036890601 : Int) * (29036890601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (843141015774442141201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G013082P03AtanDown * q11EdgeS001G013082P03AtanDown) = N3.frac (843141015774442141201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P03AtanDown ^ 2) = (q11EdgeS001G013082P03AtanDown * q11EdgeS001G013082P03AtanDown) := pow_two q11EdgeS001G013082P03AtanDown
  have hBridge10 : (q11EdgeS001G013082P03AtanDown ^ 2) = N3.frac (843141015774442141201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (599377795450378375943458602511571773238388426987187252066743601 : Int) * (843141015774442141201 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (505360003288677829323945294343369202772129455740960414909110596374795241921905204801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P03AtanP3 * (q11EdgeS001G013082P03AtanDown ^ 2)) = N3.frac (505360003288677829323945294343369202772129455740960414909110596374795241921905204801) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (505360003288677829323945294343369202772129455740960414909110596374795241921905204801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (505360003288677829323945294343369202772129455740960414909110596374795241921905204801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082P03AtanP3 * (q11EdgeS001G013082P03AtanDown ^ 2)) = q11EdgeS001G013082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P03AtanDown ^ 2) 3 q11EdgeS001G013082P03AtanP3 q11EdgeS001G013082P03AtanP4 q11EdgeS001G013082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e3dcc74b590184f1 : q11EdgeS001G013082P03AtanP5 = N3.frac (426089746504591246048416059139035088157301081736159221891680786697093154750220200571645078246432865106001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G013082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P03AtanP5_exact : (q11EdgeS001G013082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G013082P03AtanP5 := by
  have hBridge1 : q11EdgeS001G013082P03AtanP5 = N3.frac (426089746504591246048416059139035088157301081736159221891680786697093154750220200571645078246432865106001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e3dcc74b590184f1
  have hBridge2 : q11EdgeS001G013082P03AtanP4 = N3.frac (505360003288677829323945294343369202772129455740960414909110596374795241921905204801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_607601b8864366bd
  have hBridge3 : q11EdgeS001G013082P03AtanDown = N3.frac (29036890601) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29036890601 : Int) * (29036890601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (843141015774442141201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G013082P03AtanDown * q11EdgeS001G013082P03AtanDown) = N3.frac (843141015774442141201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P03AtanDown ^ 2) = (q11EdgeS001G013082P03AtanDown * q11EdgeS001G013082P03AtanDown) := pow_two q11EdgeS001G013082P03AtanDown
  have hBridge10 : (q11EdgeS001G013082P03AtanDown ^ 2) = N3.frac (843141015774442141201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (505360003288677829323945294343369202772129455740960414909110596374795241921905204801 : Int) * (843141015774442141201 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (426089746504591246048416059139035088157301081736159221891680786697093154750220200571645078246432865106001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P03AtanP4 * (q11EdgeS001G013082P03AtanDown ^ 2)) = N3.frac (426089746504591246048416059139035088157301081736159221891680786697093154750220200571645078246432865106001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (426089746504591246048416059139035088157301081736159221891680786697093154750220200571645078246432865106001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (426089746504591246048416059139035088157301081736159221891680786697093154750220200571645078246432865106001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082P03AtanP4 * (q11EdgeS001G013082P03AtanDown ^ 2)) = q11EdgeS001G013082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P03AtanDown ^ 2) 4 q11EdgeS001G013082P03AtanP4 q11EdgeS001G013082P03AtanP5 q11EdgeS001G013082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_35bb653be58fd417 : q11EdgeS001G013082P03AtanP6 = N3.frac (359253741678955620980183205211802033303709891949233295788346620899440962184141710750800987949400324619012420124003612274447201) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G013082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P03AtanP6_exact : (q11EdgeS001G013082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G013082P03AtanP6 := by
  have hBridge1 : q11EdgeS001G013082P03AtanP6 = N3.frac (359253741678955620980183205211802033303709891949233295788346620899440962184141710750800987949400324619012420124003612274447201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_35bb653be58fd417
  have hBridge2 : q11EdgeS001G013082P03AtanP5 = N3.frac (426089746504591246048416059139035088157301081736159221891680786697093154750220200571645078246432865106001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e3dcc74b590184f1
  have hBridge3 : q11EdgeS001G013082P03AtanDown = N3.frac (29036890601) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29036890601 : Int) * (29036890601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (843141015774442141201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G013082P03AtanDown * q11EdgeS001G013082P03AtanDown) = N3.frac (843141015774442141201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082P03AtanDown ^ 2) = (q11EdgeS001G013082P03AtanDown * q11EdgeS001G013082P03AtanDown) := pow_two q11EdgeS001G013082P03AtanDown
  have hBridge10 : (q11EdgeS001G013082P03AtanDown ^ 2) = N3.frac (843141015774442141201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (426089746504591246048416059139035088157301081736159221891680786697093154750220200571645078246432865106001 : Int) * (843141015774442141201 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (359253741678955620980183205211802033303709891949233295788346620899440962184141710750800987949400324619012420124003612274447201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082P03AtanP5 * (q11EdgeS001G013082P03AtanDown ^ 2)) = N3.frac (359253741678955620980183205211802033303709891949233295788346620899440962184141710750800987949400324619012420124003612274447201) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (359253741678955620980183205211802033303709891949233295788346620899440962184141710750800987949400324619012420124003612274447201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (359253741678955620980183205211802033303709891949233295788346620899440962184141710750800987949400324619012420124003612274447201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082P03AtanP5 * (q11EdgeS001G013082P03AtanDown ^ 2)) = q11EdgeS001G013082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082P03AtanDown ^ 2) 5 q11EdgeS001G013082P03AtanP5 q11EdgeS001G013082P03AtanP6 q11EdgeS001G013082P03AtanP5_exact hBridge19
def q11EdgeS001G013082P03AtanSeries : QI := ⟨((995935709635628040423871555019881641019501825464777495451182707399175496011442654696101774512958269832532356467259663223076647312730290223371007900136257519 : Rat) / (45045 * 2 ^ 507)), ((995935709652793537940645948108897292446386572700377124521337604372103521344074701405344501178514324150109450765777731559498166032294537634398739065461000209 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G013082P03AtanShifted : QI := ⟨((995935709635628040423871555019881641019501825464777495451182707399175496011442654696101774512958269832532356467259663223076647312730290223371007900136257519 : Rat) / (45045 * 2 ^ 507)), ((995935709652793537940645948108897292446386572700377124521337604372103521344074701405344501178514324150109450765777731559498166032294537634398739065461000209 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G013082P03AtanPositive : QI := ⟨((546467241340191698692793920432258848808732746679925706283092952227951935501334064749406263577982740130478608827809795938217072100756884469732171803801844182866300530569971 : Rat) / (859165191650390625 * 2 ^ 507)), ((546467241340519104576795505748839276859138649358749236852352176684546294547043445030889199457792065084042221024468180148843540773679798043686529973564164959028558630243597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G013082P03AtanValue : QI := ⟨((1669088957951 : Rat) / 1099511627776), ((1669088957953 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8f175066d3b86e13 : q11EdgeS001G013082P03AtanSeries.lo = N3.frac (995935709635628040423871555019881641019501825464777495451182707399175496011442654696101774512958269832532356467259663223076647312730290223371007900136257519) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G013082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_37860b15be99c5fa : q11EdgeS001G013082P03AtanSeries.hi = N3.frac (995935709652793537940645948108897292446386572700377124521337604372103521344074701405344501178514324150109450765777731559498166032294537634398739065461000209) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G013082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P03AtanSeries_exact : atser q11EdgeS001G013082P03AtanRatio = q11EdgeS001G013082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G013082P03AtanRatio q11EdgeS001G013082P03AtanDown q11EdgeS001G013082P03AtanUp q11EdgeS001G013082P03AtanH0 q11EdgeS001G013082P03AtanP6 q11EdgeS001G013082P03AtanSeries
    q11EdgeS001G013082P03AtanDown_exact q11EdgeS001G013082P03AtanUp_exact q11EdgeS001G013082P03AtanH0_exact q11EdgeS001G013082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P03AtanDown = N3.frac (29036890601) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G013082P03AtanUp = N3.frac (58073781203) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G013082P03AtanH0 = N3.frac (8729677140498928347541880647948621497897973236728936851116993607866785359385325980560903262474212460352847402393616397397) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9d976558e0495694
  have hBridge7 : q11EdgeS001G013082P03AtanP6 = N3.frac (359253741678955620980183205211802033303709891949233295788346620899440962184141710750800987949400324619012420124003612274447201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_35bb653be58fd417
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (29036890601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29036890601 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G013082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (29036890601 : Int) * (8729677140498928347541880647948621497897973236728936851116993607866785359385325980560903262474212460352847402393616397397 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (253482680110717888985311295640283117503220200334524014436921568043644139462020179102270000650207695794896679882150464871976430165597 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G013082P03AtanDown * q11EdgeS001G013082P03AtanH0) = N3.frac (253482680110717888985311295640283117503220200334524014436921568043644139462020179102270000650207695794896679882150464871976430165597) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (29036890601 : Int) * (359253741678955620980183205211802033303709891949233295788346620899440962184141710750800987949400324619012420124003612274447201 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (10431611595131748430335600118672628675109182739971417855632894881725087440999100872151993860209456549516150647800943743741944163187657801 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G013082P03AtanDown * q11EdgeS001G013082P03AtanP6) = N3.frac (10431611595131748430335600118672628675109182739971417855632894881725087440999100872151993860209456549516150647800943743741944163187657801) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (10431611595131748430335600118672628675109182739971417855632894881725087440999100872151993860209456549516150647800943743741944163187657801 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (10431611595131748430335600118672628675109182739971417855632894881725087440999100872151993860209456549516150647800943743741944163187657801 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G013082P03AtanDown * q11EdgeS001G013082P03AtanP6) / (13 : Rat)) = N3.frac (10431611595131748430335600118672628675109182739971417855632894881725087440999100872151993860209456549516150647800943743741944163187657801) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((253482680110717888985311295640283117503220200334524014436921568043644139462020179102270000650207695794896679882150464871976430165597 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (10431611595131748430335600118672628675109182739971417855632894881725087440999100872151993860209456549516150647800943743741944163187657801 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (995935709635628040423871555019881641019501825464777495451182707399175496011442654696101774512958269832532356467259663223076647312730290223371007900136257519 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G013082P03AtanDown * q11EdgeS001G013082P03AtanH0) - ((q11EdgeS001G013082P03AtanDown * q11EdgeS001G013082P03AtanP6) / (13 : Rat))) = N3.frac (995935709635628040423871555019881641019501825464777495451182707399175496011442654696101774512958269832532356467259663223076647312730290223371007900136257519) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((253482680110717888985311295640283117503220200334524014436921568043644139462020179102270000650207695794896679882150464871976430165597 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (10431611595131748430335600118672628675109182739971417855632894881725087440999100872151993860209456549516150647800943743741944163187657801 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (995935709635628112714939909282898263245210647866094213957819095401101235547404185050957740636727313845849807718793551370000636573270434355044058790604818449 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G013082P03AtanDown * q11EdgeS001G013082P03AtanH0) + ((q11EdgeS001G013082P03AtanDown * q11EdgeS001G013082P03AtanP6) / (13 : Rat))) = N3.frac (995935709635628112714939909282898263245210647866094213957819095401101235547404185050957740636727313845849807718793551370000636573270434355044058790604818449) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((58073781203 : Int) * 549755813888 - (29036890601 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G013082P03AtanUp - q11EdgeS001G013082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((995935709635628112714939909282898263245210647866094213957819095401101235547404185050957740636727313845849807718793551370000636573270434355044058790604818449 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (995935709652793537940645948108897292446386572700377124521337604372103521344074701405344501178514324150109450765777731559498166032294537634398739065461000209 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G013082P03AtanDown * q11EdgeS001G013082P03AtanH0) + ((q11EdgeS001G013082P03AtanDown * q11EdgeS001G013082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G013082P03AtanUp - q11EdgeS001G013082P03AtanDown)) = N3.frac (995935709652793537940645948108897292446386572700377124521337604372103521344074701405344501178514324150109450765777731559498166032294537634398739065461000209) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G013082P03AtanSeries.lo = N3.frac (995935709635628040423871555019881641019501825464777495451182707399175496011442654696101774512958269832532356467259663223076647312730290223371007900136257519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8f175066d3b86e13
  have hBridge52 : q11EdgeS001G013082P03AtanSeries.hi = N3.frac (995935709652793537940645948108897292446386572700377124521337604372103521344074701405344501178514324150109450765777731559498166032294537634398739065461000209) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_37860b15be99c5fa
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (995935709635628040423871555019881641019501825464777495451182707399175496011442654696101774512958269832532356467259663223076647312730290223371007900136257519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (995935709635628040423871555019881641019501825464777495451182707399175496011442654696101774512958269832532356467259663223076647312730290223371007900136257519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G013082P03AtanDown * q11EdgeS001G013082P03AtanH0) - ((q11EdgeS001G013082P03AtanDown * q11EdgeS001G013082P03AtanP6) / (13 : Rat))) = q11EdgeS001G013082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (995935709652793537940645948108897292446386572700377124521337604372103521344074701405344501178514324150109450765777731559498166032294537634398739065461000209 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (995935709652793537940645948108897292446386572700377124521337604372103521344074701405344501178514324150109450765777731559498166032294537634398739065461000209 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G013082P03AtanDown * q11EdgeS001G013082P03AtanH0) + ((q11EdgeS001G013082P03AtanDown * q11EdgeS001G013082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G013082P03AtanUp - q11EdgeS001G013082P03AtanDown)) = q11EdgeS001G013082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5b21fa251d383368 : q11EdgeS001G013082P03AtanShifted.lo = N3.frac (995935709635628040423871555019881641019501825464777495451182707399175496011442654696101774512958269832532356467259663223076647312730290223371007900136257519) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G013082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_49b95ef7d63b2828 : q11EdgeS001G013082P03AtanShifted.hi = N3.frac (995935709652793537940645948108897292446386572700377124521337604372103521344074701405344501178514324150109450765777731559498166032294537634398739065461000209) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G013082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P03AtanShifted_exact : atanS q11EdgeS001G013082P03AtanReduced = q11EdgeS001G013082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G013082P03AtanReduced q11EdgeS001G013082P03AtanRatio q11EdgeS001G013082P03AtanIndex q11EdgeS001G013082P03AtanSeries q11EdgeS001G013082P03AtanShifted
    q11EdgeS001G013082P03AtanIndex_exact q11EdgeS001G013082P03AtanRatio_exact q11EdgeS001G013082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P03AtanSeries.lo = N3.frac (995935709635628040423871555019881641019501825464777495451182707399175496011442654696101774512958269832532356467259663223076647312730290223371007900136257519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8f175066d3b86e13
  have hBridge5 : q11EdgeS001G013082P03AtanSeries.hi = N3.frac (995935709652793537940645948108897292446386572700377124521337604372103521344074701405344501178514324150109450765777731559498166032294537634398739065461000209) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_37860b15be99c5fa
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (995935709635628040423871555019881641019501825464777495451182707399175496011442654696101774512958269832532356467259663223076647312730290223371007900136257519 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (995935709635628040423871555019881641019501825464777495451182707399175496011442654696101774512958269832532356467259663223076647312730290223371007900136257519 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G013082P03AtanSeries.lo) = N3.frac (995935709635628040423871555019881641019501825464777495451182707399175496011442654696101774512958269832532356467259663223076647312730290223371007900136257519) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (995935709652793537940645948108897292446386572700377124521337604372103521344074701405344501178514324150109450765777731559498166032294537634398739065461000209 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (995935709652793537940645948108897292446386572700377124521337604372103521344074701405344501178514324150109450765777731559498166032294537634398739065461000209 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G013082P03AtanSeries.hi) = N3.frac (995935709652793537940645948108897292446386572700377124521337604372103521344074701405344501178514324150109450765777731559498166032294537634398739065461000209) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G013082P03AtanShifted.lo = N3.frac (995935709635628040423871555019881641019501825464777495451182707399175496011442654696101774512958269832532356467259663223076647312730290223371007900136257519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5b21fa251d383368
  have hBridge17 : q11EdgeS001G013082P03AtanShifted.hi = N3.frac (995935709652793537940645948108897292446386572700377124521337604372103521344074701405344501178514324150109450765777731559498166032294537634398739065461000209) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_49b95ef7d63b2828
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (995935709635628040423871555019881641019501825464777495451182707399175496011442654696101774512958269832532356467259663223076647312730290223371007900136257519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (995935709635628040423871555019881641019501825464777495451182707399175496011442654696101774512958269832532356467259663223076647312730290223371007900136257519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G013082P03AtanSeries.lo) = q11EdgeS001G013082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (995935709652793537940645948108897292446386572700377124521337604372103521344074701405344501178514324150109450765777731559498166032294537634398739065461000209 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (995935709652793537940645948108897292446386572700377124521337604372103521344074701405344501178514324150109450765777731559498166032294537634398739065461000209 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G013082P03AtanSeries.hi) = q11EdgeS001G013082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G013082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_329edd4debe35900 : q11EdgeS001G013082P03AtanPositive.lo = N3.frac (546467241340191698692793920432258848808732746679925706283092952227951935501334064749406263577982740130478608827809795938217072100756884469732171803801844182866300530569971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G013082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_74552bd1da902b72 : q11EdgeS001G013082P03AtanPositive.hi = N3.frac (546467241340519104576795505748839276859138649358749236852352176684546294547043445030889199457792065084042221024468180148843540773679798043686529973564164959028558630243597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G013082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082P03AtanPositive_exact : atanP q11EdgeS001G013082P03AtanMagnitude = q11EdgeS001G013082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G013082P03AtanMagnitude q11EdgeS001G013082P03AtanReduced q11EdgeS001G013082P03AtanShifted q11EdgeS001G013082P03AtanPositive
    q11EdgeS001G013082P03AtanReduced_exact q11EdgeS001G013082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P03AtanMagnitude = N3.frac (34767446503117610871) (1836339907812500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1836339907812500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1836339907812499999 rfl
  have hInt7 : (1 : Int) * 1836339907812500000 < (34767446503117610871 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32931106595305110870 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G013082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G013082P03AtanShifted.lo = N3.frac (995935709635628040423871555019881641019501825464777495451182707399175496011442654696101774512958269832532356467259663223076647312730290223371007900136257519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5b21fa251d383368
  have hBridge24 : q11EdgeS001G013082P03AtanShifted.hi = N3.frac (995935709652793537940645948108897292446386572700377124521337604372103521344074701405344501178514324150109450765777731559498166032294537634398739065461000209) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_49b95ef7d63b2828
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (995935709652793537940645948108897292446386572700377124521337604372103521344074701405344501178514324150109450765777731559498166032294537634398739065461000209 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (546467241340191698692793920432258848808732746679925706283092952227951935501334064749406263577982740130478608827809795938217072100756884469732171803801844182866300530569971 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G013082P03AtanShifted.hi) = N3.frac (546467241340191698692793920432258848808732746679925706283092952227951935501334064749406263577982740130478608827809795938217072100756884469732171803801844182866300530569971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (995935709635628040423871555019881641019501825464777495451182707399175496011442654696101774512958269832532356467259663223076647312730290223371007900136257519 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (546467241340519104576795505748839276859138649358749236852352176684546294547043445030889199457792065084042221024468180148843540773679798043686529973564164959028558630243597 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G013082P03AtanShifted.lo) = N3.frac (546467241340519104576795505748839276859138649358749236852352176684546294547043445030889199457792065084042221024468180148843540773679798043686529973564164959028558630243597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G013082P03AtanPositive.lo = N3.frac (546467241340191698692793920432258848808732746679925706283092952227951935501334064749406263577982740130478608827809795938217072100756884469732171803801844182866300530569971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_329edd4debe35900
  have hBridge46 : q11EdgeS001G013082P03AtanPositive.hi = N3.frac (546467241340519104576795505748839276859138649358749236852352176684546294547043445030889199457792065084042221024468180148843540773679798043686529973564164959028558630243597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_74552bd1da902b72
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (546467241340191698692793920432258848808732746679925706283092952227951935501334064749406263577982740130478608827809795938217072100756884469732171803801844182866300530569971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (546467241340191698692793920432258848808732746679925706283092952227951935501334064749406263577982740130478608827809795938217072100756884469732171803801844182866300530569971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G013082P03AtanShifted.hi) = q11EdgeS001G013082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (546467241340519104576795505748839276859138649358749236852352176684546294547043445030889199457792065084042221024468180148843540773679798043686529973564164959028558630243597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (546467241340519104576795505748839276859138649358749236852352176684546294547043445030889199457792065084042221024468180148843540773679798043686529973564164959028558630243597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G013082P03AtanShifted.lo) = q11EdgeS001G013082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G013082P03AtanValue_exact : atanI q11EdgeS001G013082P03AtanArgument = q11EdgeS001G013082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G013082P03AtanArgument q11EdgeS001G013082P03AtanMagnitude q11EdgeS001G013082P03AtanPositive q11EdgeS001G013082P03AtanValue
    q11EdgeS001G013082P03AtanMagnitude_exact q11EdgeS001G013082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P03AtanArgument = N3.frac (34767446503117610871) (1836339907812500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1836339907812500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1836339907812499999 rfl
  have hInt7 : (0 : Int) * 1836339907812500000 ≤ (34767446503117610871 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34767446503117610871 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G013082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G013082P03AtanPositive.lo = N3.frac (546467241340191698692793920432258848808732746679925706283092952227951935501334064749406263577982740130478608827809795938217072100756884469732171803801844182866300530569971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_329edd4debe35900
  have hBridge10 : q11EdgeS001G013082P03AtanPositive.hi = N3.frac (546467241340519104576795505748839276859138649358749236852352176684546294547043445030889199457792065084042221024468180148843540773679798043686529973564164959028558630243597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_74552bd1da902b72
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1669088957951 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (546467241340191698692793920432258848808732746679925706283092952227951935501334064749406263577982740130478608827809795938217072100756884469732171803801844182866300530569971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 359477230228457959047160805538070556144839637096428677155340760568914690427078925414079731729202745778374080916460589827644830089801291595523388282727505742201263275114496 rfl
  have hInt13 : (546467241340191698692793920432258848808732746679925706283092952227951935501334064749406263577982740130478608827809795938217072100756884469732171803801844182866300530569971 : Int) * 1099511627776 < ((1669088957951 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 507828200940748313054355334974375035821107444611004100213096061676976709270111023217390606784443574315593611190639172868332315250972882228524620747694257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G013082P03AtanPositive.lo) = N3.frac (1669088957951) 1099511627776 := root129_rdn_cert (1669088957951 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1669088957953 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (546467241340519104576795505748839276859138649358749236852352176684546294547043445030889199457792065084042221024468180148843540773679798043686529973564164959028558630243597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 359478748261082559684832372389669856876077913412894784673199675625633725216229789353368181589678414735951457612734768103274907151871135482464935008880447210190240871350271 rfl
  have hInt17 : (546467241340519104576795505748839276859138649358749236852352176684546294547043445030889199457792065084042221024468180148843540773679798043686529973564164959028558630243597 : Int) * 1099511627776 ≤ (1669088957953 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 506310168316147675382788483375074304582831128144896582354181004957941920119247083928940746308774616738216914916460897238255253181128995286977894594752789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G013082P03AtanPositive.hi) = N3.frac (1669088957953) 1099511627776 := root129_rup_cert (1669088957953 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G013082P03AtanValue.lo = N3.frac (1669088957951) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G013082P03AtanValue.hi = N3.frac (1669088957953) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1669088957951 : Int) * 1099511627776 = (1669088957951 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G013082P03AtanPositive.lo) = q11EdgeS001G013082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1669088957953 : Int) * 1099511627776 = (1669088957953 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G013082P03AtanPositive.hi) = q11EdgeS001G013082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G013082P03 : EV := ⟨⟨((-335537055655 : Rat) / 549755813888), ((-83884263913 : Rat) / 137438953472)⟩, ⟨((633730369921 : Rat) / 1099511627776), ((1267460739847 : Rat) / 2199023255552)⟩, ⟨((1669088957951 : Rat) / 1099511627776), ((1669088957953 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G013082P03AtU_exact : edge q11EdgeS001G013082P03U q11EdgeS001G013082Y = q11EdgeS001G013082P03 := by
  refine q11Edge082_exact q11EdgeS001G013082P03U q11EdgeS001G013082Y q11EdgeS001G013082P03LogArgument q11EdgeS001G013082P03AtanArgument q11EdgeS001G013082P03LogValue q11EdgeS001G013082P03AtanValue q11EdgeS001G013082P03
    q11EdgeS001G013082P03LogArgument_exact q11EdgeS001G013082P03AtanArgument_exact q11EdgeS001G013082P03LogValue_exact q11EdgeS001G013082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082P03U = N3.frac (34767446503117610871) (19564173435090801250) := rfl
  have hBridge5 : q11EdgeS001G013082Y = N3.frac (1469071926250000) (15651338748072641) := rfl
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
  have hInt17 : 0 < (19564173435090801250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19564173435090801249 rfl
  have hInt18 : (0 : Int) * 19564173435090801250 ≤ (34767446503117610871 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34767446503117610871 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G013082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15651338748072641 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15651338748072640 rfl
  have hInt22 : (0 : Int) * 15651338748072641 ≤ (1469071926250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1469071926250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G013082P03LogValue.lo = N3.frac (633730369921) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G013082P03LogValue.hi = N3.frac (1267460739847) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (633730369921 : Int) * (1099511627776 : Int) = (633730369921 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P03LogValue.lo) = N3.frac (633730369921) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1267460739847 : Int) * (2199023255552 : Int) = (1267460739847 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P03LogValue.hi) = N3.frac (1267460739847) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G013082P03AtanValue.lo = N3.frac (1669088957951) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G013082P03AtanValue.hi = N3.frac (1669088957953) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((633730369921 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-465781257855 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P03LogValue.lo) - (1 : Rat)) = N3.frac (-465781257855) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19564173435090801250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4302207235941732872150319104000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34767446503117610871 : Int) * (-465781257855 : Int) * (4302207235941732872150319104000 : Int) = (-3238804992925708394099360428341 : Int) * 19564173435090801250 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G013082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P03LogValue.lo) - (1 : Rat))) = N3.frac (-3238804992925708394099360428341) (4302207235941732872150319104000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1075551808985433218037579776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1469071926250000 : Int) * (1669088957951 : Int) * (1075551808985433218037579776 : Int) = (153250733158730051444609375 : Int) * 15651338748072641 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G013082Y * q11EdgeS001G013082P03AtanValue.lo) = N3.frac (153250733158730051444609375) (1075551808985433218037579776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4302207235941732872150319104000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1075551808985433218037579776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (4302207235941732872150319104000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3238804992925708394099360428341 : Int) * 1075551808985433218037579776 + (153250733158730051444609375 : Int) * 4302207235941732872150319104000) * (4302207235941732872150319104000 : Int) = (-2625802060290788188320922928341 : Int) * 4302207235941732872150319104000 * 1075551808985433218037579776 := rfl
  have hBridge57 : ((q11EdgeS001G013082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082P03AtanValue.lo)) = N3.frac (-2625802060290788188320922928341) (4302207235941732872150319104000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1267460739847 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-931562515705 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P03LogValue.hi) - (1 : Rat)) = N3.frac (-931562515705) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19564173435090801250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (8604414471883465744300638208000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34767446503117610871 : Int) * (-931562515705 : Int) * (8604414471883465744300638208000 : Int) = (-6477609985816649341695603245811 : Int) * 19564173435090801250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G013082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P03LogValue.hi) - (1 : Rat))) = N3.frac (-6477609985816649341695603245811) (8604414471883465744300638208000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1075551808985433218037579776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1469071926250000 : Int) * (1669088957953 : Int) * (1075551808985433218037579776 : Int) = (153250733158913685435390625 : Int) * 15651338748072641 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G013082Y * q11EdgeS001G013082P03AtanValue.hi) = N3.frac (153250733158913685435390625) (1075551808985433218037579776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (8604414471883465744300638208000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1075551808985433218037579776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (8604414471883465744300638208000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-6477609985816649341695603245811 : Int) * 1075551808985433218037579776 + (153250733158913685435390625 : Int) * 8604414471883465744300638208000) * (8604414471883465744300638208000 : Int) = (-5251604120545339858212478245811 : Int) * 8604414471883465744300638208000 * 1075551808985433218037579776 := rfl
  have hBridge77 : ((q11EdgeS001G013082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082P03AtanValue.hi)) = N3.frac (-5251604120545339858212478245811) (8604414471883465744300638208000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4302207235941732872150319104000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-671074111310 : Int) * 4302207235941732872150319104000 ≤ (-2625802060290788188320922928341 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3150865280917240230861953040384 rfl
  have hInt80 : (-2625802060290788188320922928341 : Int) * 1099511627776 < ((-671074111310 : Int)+1) * 4302207235941732872150319104000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1151341955024492641288366063615 rfl
  have hBridge81 : (rdn ((q11EdgeS001G013082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082P03AtanValue.lo))) = N3.frac (-671074111310) 1099511627776 := root129_rdn_cert (-671074111310 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (8604414471883465744300638208000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-671074111304 : Int)-1) * 8604414471883465744300638208000 < (-5251604120545339858212478245811 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3122131565626156451286078193663 rfl
  have hInt84 : (-5251604120545339858212478245811 : Int) * 1099511627776 ≤ (-671074111304 : Int) * 8604414471883465744300638208000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5482282906257309293014560014336 rfl
  have hBridge85 : (rup ((q11EdgeS001G013082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082P03AtanValue.hi))) = N3.frac (-671074111304) 1099511627776 := root129_rup_cert (-671074111304 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G013082P03.g.lo = N3.frac (-335537055655) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-671074111310 : Int) * 549755813888 = (-335537055655 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G013082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082P03AtanValue.lo))) = q11EdgeS001G013082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G013082P03.g.hi = N3.frac (-83884263913) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-671074111304 : Int) * 137438953472 = (-83884263913 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G013082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082P03AtanValue.hi))) = q11EdgeS001G013082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G013082P03.l.lo = N3.frac (633730369921) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (633730369921 : Int) * 1099511627776 = (633730369921 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P03LogValue.lo) = q11EdgeS001G013082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G013082P03.l.hi = N3.frac (1267460739847) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1267460739847 : Int) * 2199023255552 = (1267460739847 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082P03LogValue.hi) = q11EdgeS001G013082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G013082P03.a.lo = N3.frac (1669088957951) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1669088957951 : Int) * 1099511627776 = (1669088957951 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G013082P03AtanValue.lo = q11EdgeS001G013082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G013082P03.a.hi = N3.frac (1669088957953) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1669088957953 : Int) * 1099511627776 = (1669088957953 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G013082P03AtanValue.hi = q11EdgeS001G013082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G013082P03_exact : edge (q11EdgeS001G013082X - pinnedEdge 3) q11EdgeS001G013082Y = q11EdgeS001G013082P03 := by
  rw [q11EdgeS001G013082P03U_exact]
  exact q11EdgeS001G013082P03AtU_exact

end Li2Lean.P0.Q11Data
end
