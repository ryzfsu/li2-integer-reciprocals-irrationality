/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G024.Coordinates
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
def q11EdgeS002G024082P03U : Rat := ((22204982879213886519 : Rat) / 12580646440642561250)
def q11EdgeS002G024082P03LogArgument : Rat := ((498347739658352514764996063845009937361 : Rat) / 158272664864452345405001784960001562500)
def q11EdgeS002G024082P03AtanArgument : Rat := ((7401660959737962173 : Rat) / 766411188750000000)
theorem q11EdgeS002G024082P03U_exact : q11EdgeS002G024082X - pinnedEdge 3 = q11EdgeS002G024082P03U := by
  have hBridge1 : q11EdgeS002G024082X = N3.frac (120271547618461949201) (50322585762570245000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (50322585762570245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12580646440642561250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120271547618461949201 : Int) * 32 - (20 : Int) * 50322585762570245000) * (12580646440642561250 : Int) = (22204982879213886519 : Int) * 50322585762570245000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G024082X - pinnedEdge 3) = N3.frac (22204982879213886519) (12580646440642561250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G024082P03U = N3.frac (22204982879213886519) (12580646440642561250) := rfl
  have hInt9 : (12580646440642561250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12580646440642561250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (22204982879213886519 : Int) * 12580646440642561250 = (22204982879213886519 : Int) * 12580646440642561250 := rfl
  have hBridge12 : (q11EdgeS002G024082X - pinnedEdge 3) = q11EdgeS002G024082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G024082P03LogArgument_exact : q11EdgeS002G024082P03U ^ 2 + q11EdgeS002G024082Y ^ 2 = q11EdgeS002G024082P03LogArgument := by
  have hBridge1 : q11EdgeS002G024082P03U = N3.frac (22204982879213886519) (12580646440642561250) := rfl
  have hInt2 : (12580646440642561250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (12580646440642561250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (158272664864452345405001784960001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22204982879213886519 : Int) * (22204982879213886519 : Int) * (158272664864452345405001784960001562500 : Int) = (493061264666181821625933563845009937361 : Int) * 12580646440642561250 * 12580646440642561250 := rfl
  have hBridge6 : (q11EdgeS002G024082P03U * q11EdgeS002G024082P03U) = N3.frac (493061264666181821625933563845009937361) (158272664864452345405001784960001562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P03U ^ 2) = (q11EdgeS002G024082P03U * q11EdgeS002G024082P03U) := pow_two q11EdgeS002G024082P03U
  have hBridge8 : (q11EdgeS002G024082P03U ^ 2) = N3.frac (493061264666181821625933563845009937361) (158272664864452345405001784960001562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082Y = N3.frac (1839386853000000) (10064517152514049) := rfl
  have hInt10 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101294505513249501059201142374401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1839386853000000 : Int) * (1839386853000000 : Int) * (101294505513249501059201142374401 : Int) = (3383343994989243609000000000000 : Int) * 10064517152514049 * 10064517152514049 := rfl
  have hBridge14 : (q11EdgeS002G024082Y * q11EdgeS002G024082Y) = N3.frac (3383343994989243609000000000000) (101294505513249501059201142374401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G024082Y ^ 2) = (q11EdgeS002G024082Y * q11EdgeS002G024082Y) := pow_two q11EdgeS002G024082Y
  have hBridge16 : (q11EdgeS002G024082Y ^ 2) = N3.frac (3383343994989243609000000000000) (101294505513249501059201142374401) := hBridge15.trans hBridge14
  have hInt17 : (158272664864452345405001784960001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (101294505513249501059201142374401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (158272664864452345405001784960001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((493061264666181821625933563845009937361 : Int) * 101294505513249501059201142374401 + (3383343994989243609000000000000 : Int) * 158272664864452345405001784960001562500) * (158272664864452345405001784960001562500 : Int) = (498347739658352514764996063845009937361 : Int) * 158272664864452345405001784960001562500 * 101294505513249501059201142374401 := rfl
  have hBridge21 : ((q11EdgeS002G024082P03U ^ 2) + (q11EdgeS002G024082Y ^ 2)) = N3.frac (498347739658352514764996063845009937361) (158272664864452345405001784960001562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G024082P03LogArgument = N3.frac (498347739658352514764996063845009937361) (158272664864452345405001784960001562500) := rfl
  have hInt23 : (158272664864452345405001784960001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (158272664864452345405001784960001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (498347739658352514764996063845009937361 : Int) * 158272664864452345405001784960001562500 = (498347739658352514764996063845009937361 : Int) * 158272664864452345405001784960001562500 := rfl
  have hBridge26 : ((q11EdgeS002G024082P03U ^ 2) + (q11EdgeS002G024082Y ^ 2)) = q11EdgeS002G024082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G024082P03AtanArgument_exact : q11EdgeS002G024082P03U / q11EdgeS002G024082Y = q11EdgeS002G024082P03AtanArgument := by
  have hBridge1 : q11EdgeS002G024082P03U = N3.frac (22204982879213886519) (12580646440642561250) := rfl
  have hBridge2 : q11EdgeS002G024082Y = N3.frac (1839386853000000) (10064517152514049) := rfl
  have hInt3 : (12580646440642561250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (766411188750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1839386853000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22204982879213886519 : Int) * 10064517152514049 * (766411188750000000 : Int) = (7401660959737962173 : Int) * 12580646440642561250 * (1839386853000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G024082P03U / q11EdgeS002G024082Y) = N3.frac (7401660959737962173) (766411188750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G024082P03AtanArgument = N3.frac (7401660959737962173) (766411188750000000) := rfl
  have hInt10 : (766411188750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (766411188750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7401660959737962173 : Int) * 766411188750000000 = (7401660959737962173 : Int) * 766411188750000000 := rfl
  have hBridge13 : (q11EdgeS002G024082P03U / q11EdgeS002G024082Y) = q11EdgeS002G024082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G024082P03LogK : Int := 2
def q11EdgeS002G024082P03LogDown : Rat := ((865498686869 : Rat) / 1099511627776)
def q11EdgeS002G024082P03LogUp : Rat := ((432749343435 : Rat) / 549755813888)
def q11EdgeS002G024082P03LogY : Rat := ((-234012940907 : Rat) / 1965010314645)
theorem q11EdgeS002G024082P03LogK_exact : logRed q11EdgeS002G024082P03LogArgument = q11EdgeS002G024082P03LogK := by
  have hBridge1 : q11EdgeS002G024082P03LogArgument = N3.frac (498347739658352514764996063845009937361) (158272664864452345405001784960001562500) := rfl
  have hInt2 : (158272664864452345405001784960001562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-18675425820263347852714548947975238759 : Int) * 498347739658352514764996063845009937361 + (58802676082165155726007395732666701830 : Int) * 158272664864452345405001784960001562500 = 1 := rfl
  have hBridge4 : q11EdgeS002G024082P03LogArgument.num = (498347739658352514764996063845009937361 : Int) ∧ q11EdgeS002G024082P03LogArgument.den = (158272664864452345405001784960001562500 : Nat) := N3.canonical hInt2 (-18675425820263347852714548947975238759) (58802676082165155726007395732666701830) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 128 ≤ 498347739658352514764996063845009937361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (498347739658352514764996063845009937361 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 498347739658352514764996063845009937361 = 128 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 158272664864452345405001784960001562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (158272664864452345405001784960001562500 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 158272664864452345405001784960001562500 = 126 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (158272664864452345405001784960001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (633090659457809381620007139840006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (498347739658352514764996063845009937361 : Int) * 1 * (633090659457809381620007139840006250000 : Int) = (498347739658352514764996063845009937361 : Int) * 158272664864452345405001784960001562500 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G024082P03LogArgument / pow2z (2 : Int)) = N3.frac (498347739658352514764996063845009937361) (633090659457809381620007139840006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (633090659457809381620007139840006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 633090659457809381620007139840006249999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (498347739658352514764996063845009937361 : Int) * 3 ≤ (4 : Int) * 633090659457809381620007139840006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1037319418856179982185040367824995187917 rfl
  have hBridge42 : (q11EdgeS002G024082P03LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (633090659457809381620007139840006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 633090659457809381620007139840006249999 rfl
  have hInt45 : (2 : Int) * 633090659457809381620007139840006250000 ≤ (498347739658352514764996063845009937361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 228861900059438781054973911855017312083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G024082P03LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (128 : Int) - 126 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G024082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G024082P03LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 498347739658352514764996063845009937361 : Int) - (Nat.log2 158272664864452345405001784960001562500 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G024082P03LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G024082P03LogDown_exact : rdn (q11EdgeS002G024082P03LogArgument / pow2z q11EdgeS002G024082P03LogK) = q11EdgeS002G024082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G024082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G024082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G024082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P03LogArgument = N3.frac (498347739658352514764996063845009937361) (158272664864452345405001784960001562500) := rfl
  have hInt10 : (158272664864452345405001784960001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (633090659457809381620007139840006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (498347739658352514764996063845009937361 : Int) * 1 * (633090659457809381620007139840006250000 : Int) = (498347739658352514764996063845009937361 : Int) * 158272664864452345405001784960001562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P03LogArgument / pow2z q11EdgeS002G024082P03LogK) = N3.frac (498347739658352514764996063845009937361) (633090659457809381620007139840006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (633090659457809381620007139840006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (865498686869 : Int) * 633090659457809381620007139840006250000 ≤ (498347739658352514764996063845009937361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 482168324258812794529833474935976489136 rfl
  have hInt18 : (498347739658352514764996063845009937361 : Int) * 1099511627776 < ((865498686869 : Int)+1) * 633090659457809381620007139840006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 150922335198996587090173664904029760863 rfl
  have hBridge19 : (rdn (q11EdgeS002G024082P03LogArgument / pow2z q11EdgeS002G024082P03LogK)) = N3.frac (865498686869) 1099511627776 := root129_rdn_cert (865498686869 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G024082P03LogDown = N3.frac (865498686869) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (865498686869 : Int) * 1099511627776 = (865498686869 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G024082P03LogArgument / pow2z q11EdgeS002G024082P03LogK)) = q11EdgeS002G024082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G024082P03LogUp_exact : rup (q11EdgeS002G024082P03LogArgument / pow2z q11EdgeS002G024082P03LogK) = q11EdgeS002G024082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G024082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G024082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G024082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P03LogArgument = N3.frac (498347739658352514764996063845009937361) (158272664864452345405001784960001562500) := rfl
  have hInt10 : (158272664864452345405001784960001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (633090659457809381620007139840006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (498347739658352514764996063845009937361 : Int) * 1 * (633090659457809381620007139840006250000 : Int) = (498347739658352514764996063845009937361 : Int) * 158272664864452345405001784960001562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P03LogArgument / pow2z q11EdgeS002G024082P03LogK) = N3.frac (498347739658352514764996063845009937361) (633090659457809381620007139840006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (633090659457809381620007139840006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((865498686870 : Int)-1) * 633090659457809381620007139840006250000 < (498347739658352514764996063845009937361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 482168324258812794529833474935976489135 rfl
  have hInt18 : (498347739658352514764996063845009937361 : Int) * 1099511627776 ≤ (865498686870 : Int) * 633090659457809381620007139840006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 150922335198996587090173664904029760864 rfl
  have hBridge19 : (rup (q11EdgeS002G024082P03LogArgument / pow2z q11EdgeS002G024082P03LogK)) = N3.frac (865498686870) 1099511627776 := root129_rup_cert (865498686870 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G024082P03LogUp = N3.frac (432749343435) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (865498686870 : Int) * 549755813888 = (432749343435 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G024082P03LogArgument / pow2z q11EdgeS002G024082P03LogK)) = q11EdgeS002G024082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G024082P03LogY_exact : logCoordinate q11EdgeS002G024082P03LogDown = q11EdgeS002G024082P03LogY := by
  have hBridge1 : q11EdgeS002G024082P03LogDown = N3.frac (865498686869) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((865498686869 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-234012940907 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G024082P03LogDown - (1 : Rat)) = N3.frac (-234012940907) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((865498686869 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1965010314645 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G024082P03LogDown + (1 : Rat)) = N3.frac (1965010314645) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1965010314645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1965010314645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-234012940907 : Int) * 1099511627776 * (1965010314645 : Int) = (-234012940907 : Int) * 1099511627776 * (1965010314645 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G024082P03LogDown - (1 : Rat)) / (q11EdgeS002G024082P03LogDown + (1 : Rat))) = N3.frac (-234012940907) (1965010314645) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G024082P03LogDown = ((q11EdgeS002G024082P03LogDown - (1 : Rat)) / (q11EdgeS002G024082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G024082P03LogDown = N3.frac (-234012940907) (1965010314645) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G024082P03LogY = N3.frac (-234012940907) (1965010314645) := rfl
  have hInt23 : (1965010314645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1965010314645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-234012940907 : Int) * 1965010314645 = (-234012940907 : Int) * 1965010314645 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G024082P03LogDown = q11EdgeS002G024082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G024082P03LogH0 : Rat := ((9486518808664410702492370908031622703504074030994317566004502107725563828841525506724357144399057223953318611122234990346724 : Rat) / 9441500688127470248379879610084437216526039614005288421745012554043001928625751369996313161213880318618568066004523544921875)
def q11EdgeS002G024082P03LogH1 : Rat := ((822067749174511701644191600008848052742115564855159844389719504872664411166563261139780096276227801 : Rat) / 2445182958406777859969019667260258689406209775199203773734694372693123629708353194878203124754296875)
def q11EdgeS002G024082P03LogH2 : Rat := ((127949231369551918092205773857995378432331113691709693298526673757034331424 : Rat) / 633259467703191953027409088904239516387049123906320785982419731479142671875)
def q11EdgeS002G024082P03LogH3 : Rat := ((23690451227495276314753485868782110488669424025601 : Rat) / 164003086990686112693636272355980720683810147806875)
def q11EdgeS002G024082P03LogH4 : Rat := ((4774086601320127620231124 : Rat) / 42473920903273660916236275)
def q11EdgeS002G024082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G024082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G024082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G024082P03LogP1 : Rat := ((54762056511943073982649 : Rat) / 3861265536661241901476025)
def q11EdgeS002G024082P03LogP2 : Rat := ((2998882833417246834585646131492027446353057201 : Rat) / 14909371544607828426694206577816429153073649800625)
def q11EdgeS002G024082P03LogP3 : Rat := ((164224991196291238774823543320872317576064305563201280556103978505449 : Rat) / 57569042518471995729764462627658137853368102173301889634765430134467515625)
def q11EdgeS002G024082P03LogP4 : Rat := ((8993298248564654627899064624860345115227797082087273894523350295539389243924526679177954401 : Rat) / 222289359855161623633547242478205335400564525018109433975881306608465784518941199534382102250390625)
def q11EdgeS002G024082P03LogP5 : Rat := ((492491506916656286966630399378349194706416305250550690256897628862884009714961356417991242235047762669351987188249 : Rat) / 858318244375224568034534510007676110593276328545935311067728414003909266238704669999664832837625483510778915091320322265625)
def q11EdgeS002G024082P03LogP6 : Rat := ((26969847733421934880878745276671522632509444991257304887025113588592187258243791518521275958057021701654179119864362459028883407722691601 : Rat) / 3314194656493636464794472354243062569330560966826421307362438282010764551677234094467366054816559797520496060451827727694592021551200258359619140625)
theorem q11EdgeS002G024082P03LogH6_exact : hsum (q11EdgeS002G024082P03LogY ^ 2) 6 0 = q11EdgeS002G024082P03LogH6 := by
  have hBridge1 : q11EdgeS002G024082P03LogY = N3.frac (-234012940907) (1965010314645) := rfl
  have hInt2 : (1965010314645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1965010314645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3861265536661241901476025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-234012940907 : Int) * (-234012940907 : Int) * (3861265536661241901476025 : Int) = (54762056511943073982649 : Int) * 1965010314645 * 1965010314645 := rfl
  have hBridge6 : (q11EdgeS002G024082P03LogY * q11EdgeS002G024082P03LogY) = N3.frac (54762056511943073982649) (3861265536661241901476025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P03LogY ^ 2) = (q11EdgeS002G024082P03LogY * q11EdgeS002G024082P03LogY) := pow_two q11EdgeS002G024082P03LogY
  have hBridge8 : (q11EdgeS002G024082P03LogY ^ 2) = N3.frac (54762056511943073982649) (3861265536661241901476025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G024082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G024082P03LogH5_exact : hsum (q11EdgeS002G024082P03LogY ^ 2) 5 1 = q11EdgeS002G024082P03LogH5 := by
  have hBridge1 : q11EdgeS002G024082P03LogY = N3.frac (-234012940907) (1965010314645) := rfl
  have hInt2 : (1965010314645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1965010314645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3861265536661241901476025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-234012940907 : Int) * (-234012940907 : Int) * (3861265536661241901476025 : Int) = (54762056511943073982649 : Int) * 1965010314645 * 1965010314645 := rfl
  have hBridge6 : (q11EdgeS002G024082P03LogY * q11EdgeS002G024082P03LogY) = N3.frac (54762056511943073982649) (3861265536661241901476025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P03LogY ^ 2) = (q11EdgeS002G024082P03LogY * q11EdgeS002G024082P03LogY) := pow_two q11EdgeS002G024082P03LogY
  have hBridge8 : (q11EdgeS002G024082P03LogY ^ 2) = N3.frac (54762056511943073982649) (3861265536661241901476025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3861265536661241901476025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (54762056511943073982649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3861265536661241901476025 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G024082P03LogY ^ 2) * q11EdgeS002G024082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G024082P03LogY ^ 2) * q11EdgeS002G024082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G024082P03LogY ^ 2) * q11EdgeS002G024082P03LogH6)) = q11EdgeS002G024082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082P03LogY ^ 2) 5 0 q11EdgeS002G024082P03LogH6 q11EdgeS002G024082P03LogH5 q11EdgeS002G024082P03LogH6_exact hBridge32
theorem q11EdgeS002G024082P03LogH4_exact : hsum (q11EdgeS002G024082P03LogY ^ 2) 4 2 = q11EdgeS002G024082P03LogH4 := by
  have hBridge1 : q11EdgeS002G024082P03LogY = N3.frac (-234012940907) (1965010314645) := rfl
  have hInt2 : (1965010314645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1965010314645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3861265536661241901476025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-234012940907 : Int) * (-234012940907 : Int) * (3861265536661241901476025 : Int) = (54762056511943073982649 : Int) * 1965010314645 * 1965010314645 := rfl
  have hBridge6 : (q11EdgeS002G024082P03LogY * q11EdgeS002G024082P03LogY) = N3.frac (54762056511943073982649) (3861265536661241901476025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P03LogY ^ 2) = (q11EdgeS002G024082P03LogY * q11EdgeS002G024082P03LogY) := pow_two q11EdgeS002G024082P03LogY
  have hBridge8 : (q11EdgeS002G024082P03LogY ^ 2) = N3.frac (54762056511943073982649) (3861265536661241901476025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P03LogH4 = N3.frac (4774086601320127620231124) (42473920903273660916236275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3861265536661241901476025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42473920903273660916236275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (54762056511943073982649 : Int) * (1 : Int) * (42473920903273660916236275 : Int) = (54762056511943073982649 : Int) * 3861265536661241901476025 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G024082P03LogY ^ 2) * q11EdgeS002G024082P03LogH5) = N3.frac (54762056511943073982649) (42473920903273660916236275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42473920903273660916236275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42473920903273660916236275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42473920903273660916236275 + (54762056511943073982649 : Int) * 9) * (42473920903273660916236275 : Int) = (4774086601320127620231124 : Int) * 9 * 42473920903273660916236275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G024082P03LogY ^ 2) * q11EdgeS002G024082P03LogH5)) = N3.frac (4774086601320127620231124) (42473920903273660916236275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42473920903273660916236275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42473920903273660916236275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4774086601320127620231124 : Int) * 42473920903273660916236275 = (4774086601320127620231124 : Int) * 42473920903273660916236275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G024082P03LogY ^ 2) * q11EdgeS002G024082P03LogH5)) = q11EdgeS002G024082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082P03LogY ^ 2) 4 1 q11EdgeS002G024082P03LogH5 q11EdgeS002G024082P03LogH4 q11EdgeS002G024082P03LogH5_exact hBridge32
theorem q11EdgeS002G024082P03LogH3_exact : hsum (q11EdgeS002G024082P03LogY ^ 2) 3 3 = q11EdgeS002G024082P03LogH3 := by
  have hBridge1 : q11EdgeS002G024082P03LogY = N3.frac (-234012940907) (1965010314645) := rfl
  have hInt2 : (1965010314645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1965010314645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3861265536661241901476025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-234012940907 : Int) * (-234012940907 : Int) * (3861265536661241901476025 : Int) = (54762056511943073982649 : Int) * 1965010314645 * 1965010314645 := rfl
  have hBridge6 : (q11EdgeS002G024082P03LogY * q11EdgeS002G024082P03LogY) = N3.frac (54762056511943073982649) (3861265536661241901476025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P03LogY ^ 2) = (q11EdgeS002G024082P03LogY * q11EdgeS002G024082P03LogY) := pow_two q11EdgeS002G024082P03LogY
  have hBridge8 : (q11EdgeS002G024082P03LogY ^ 2) = N3.frac (54762056511943073982649) (3861265536661241901476025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P03LogH3 = N3.frac (23690451227495276314753485868782110488669424025601) (164003086990686112693636272355980720683810147806875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082P03LogH4 = N3.frac (4774086601320127620231124) (42473920903273660916236275) := rfl
  have hInt19 : (3861265536661241901476025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42473920903273660916236275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (164003086990686112693636272355980720683810147806875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (54762056511943073982649 : Int) * (4774086601320127620231124 : Int) * (164003086990686112693636272355980720683810147806875 : Int) = (261438800254403072805446960784864676696545767476 : Int) * 3861265536661241901476025 * 42473920903273660916236275 := rfl
  have hBridge23 : ((q11EdgeS002G024082P03LogY ^ 2) * q11EdgeS002G024082P03LogH4) = N3.frac (261438800254403072805446960784864676696545767476) (164003086990686112693636272355980720683810147806875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (164003086990686112693636272355980720683810147806875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (164003086990686112693636272355980720683810147806875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 164003086990686112693636272355980720683810147806875 + (261438800254403072805446960784864676696545767476 : Int) * 7) * (164003086990686112693636272355980720683810147806875 : Int) = (23690451227495276314753485868782110488669424025601 : Int) * 7 * 164003086990686112693636272355980720683810147806875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G024082P03LogY ^ 2) * q11EdgeS002G024082P03LogH4)) = N3.frac (23690451227495276314753485868782110488669424025601) (164003086990686112693636272355980720683810147806875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (164003086990686112693636272355980720683810147806875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (164003086990686112693636272355980720683810147806875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23690451227495276314753485868782110488669424025601 : Int) * 164003086990686112693636272355980720683810147806875 = (23690451227495276314753485868782110488669424025601 : Int) * 164003086990686112693636272355980720683810147806875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G024082P03LogY ^ 2) * q11EdgeS002G024082P03LogH4)) = q11EdgeS002G024082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082P03LogY ^ 2) 3 2 q11EdgeS002G024082P03LogH4 q11EdgeS002G024082P03LogH3 q11EdgeS002G024082P03LogH4_exact hBridge32
theorem q11EdgeS002G024082P03LogH2_exact : hsum (q11EdgeS002G024082P03LogY ^ 2) 2 4 = q11EdgeS002G024082P03LogH2 := by
  have hBridge1 : q11EdgeS002G024082P03LogY = N3.frac (-234012940907) (1965010314645) := rfl
  have hInt2 : (1965010314645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1965010314645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3861265536661241901476025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-234012940907 : Int) * (-234012940907 : Int) * (3861265536661241901476025 : Int) = (54762056511943073982649 : Int) * 1965010314645 * 1965010314645 := rfl
  have hBridge6 : (q11EdgeS002G024082P03LogY * q11EdgeS002G024082P03LogY) = N3.frac (54762056511943073982649) (3861265536661241901476025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P03LogY ^ 2) = (q11EdgeS002G024082P03LogY * q11EdgeS002G024082P03LogY) := pow_two q11EdgeS002G024082P03LogY
  have hBridge8 : (q11EdgeS002G024082P03LogY ^ 2) = N3.frac (54762056511943073982649) (3861265536661241901476025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P03LogH2 = N3.frac (127949231369551918092205773857995378432331113691709693298526673757034331424) (633259467703191953027409088904239516387049123906320785982419731479142671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082P03LogH3 = N3.frac (23690451227495276314753485868782110488669424025601) (164003086990686112693636272355980720683810147806875) := rfl
  have hInt19 : (3861265536661241901476025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (164003086990686112693636272355980720683810147806875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (633259467703191953027409088904239516387049123906320785982419731479142671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (54762056511943073982649 : Int) * (23690451227495276314753485868782110488669424025601 : Int) * (633259467703191953027409088904239516387049123906320785982419731479142671875 : Int) = (1297337828913527486723956077147475154921288910445536102042727461205797049 : Int) * 3861265536661241901476025 * 164003086990686112693636272355980720683810147806875 := rfl
  have hBridge23 : ((q11EdgeS002G024082P03LogY ^ 2) * q11EdgeS002G024082P03LogH3) = N3.frac (1297337828913527486723956077147475154921288910445536102042727461205797049) (633259467703191953027409088904239516387049123906320785982419731479142671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (633259467703191953027409088904239516387049123906320785982419731479142671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (633259467703191953027409088904239516387049123906320785982419731479142671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 633259467703191953027409088904239516387049123906320785982419731479142671875 + (1297337828913527486723956077147475154921288910445536102042727461205797049 : Int) * 5) * (633259467703191953027409088904239516387049123906320785982419731479142671875 : Int) = (127949231369551918092205773857995378432331113691709693298526673757034331424 : Int) * 5 * 633259467703191953027409088904239516387049123906320785982419731479142671875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G024082P03LogY ^ 2) * q11EdgeS002G024082P03LogH3)) = N3.frac (127949231369551918092205773857995378432331113691709693298526673757034331424) (633259467703191953027409088904239516387049123906320785982419731479142671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (633259467703191953027409088904239516387049123906320785982419731479142671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (633259467703191953027409088904239516387049123906320785982419731479142671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (127949231369551918092205773857995378432331113691709693298526673757034331424 : Int) * 633259467703191953027409088904239516387049123906320785982419731479142671875 = (127949231369551918092205773857995378432331113691709693298526673757034331424 : Int) * 633259467703191953027409088904239516387049123906320785982419731479142671875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G024082P03LogY ^ 2) * q11EdgeS002G024082P03LogH3)) = q11EdgeS002G024082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082P03LogY ^ 2) 2 3 q11EdgeS002G024082P03LogH3 q11EdgeS002G024082P03LogH2 q11EdgeS002G024082P03LogH3_exact hBridge32
theorem q11EdgeS002G024082P03LogH1_exact : hsum (q11EdgeS002G024082P03LogY ^ 2) 1 5 = q11EdgeS002G024082P03LogH1 := by
  have hBridge1 : q11EdgeS002G024082P03LogY = N3.frac (-234012940907) (1965010314645) := rfl
  have hInt2 : (1965010314645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1965010314645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3861265536661241901476025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-234012940907 : Int) * (-234012940907 : Int) * (3861265536661241901476025 : Int) = (54762056511943073982649 : Int) * 1965010314645 * 1965010314645 := rfl
  have hBridge6 : (q11EdgeS002G024082P03LogY * q11EdgeS002G024082P03LogY) = N3.frac (54762056511943073982649) (3861265536661241901476025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P03LogY ^ 2) = (q11EdgeS002G024082P03LogY * q11EdgeS002G024082P03LogY) := pow_two q11EdgeS002G024082P03LogY
  have hBridge8 : (q11EdgeS002G024082P03LogY ^ 2) = N3.frac (54762056511943073982649) (3861265536661241901476025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P03LogH1 = N3.frac (822067749174511701644191600008848052742115564855159844389719504872664411166563261139780096276227801) (2445182958406777859969019667260258689406209775199203773734694372693123629708353194878203124754296875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082P03LogH2 = N3.frac (127949231369551918092205773857995378432331113691709693298526673757034331424) (633259467703191953027409088904239516387049123906320785982419731479142671875) := rfl
  have hInt19 : (3861265536661241901476025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (633259467703191953027409088904239516387049123906320785982419731479142671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2445182958406777859969019667260258689406209775199203773734694372693123629708353194878203124754296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (54762056511943073982649 : Int) * (127949231369551918092205773857995378432331113691709693298526673757034331424 : Int) * (2445182958406777859969019667260258689406209775199203773734694372693123629708353194878203124754296875 : Int) = (7006763038919081654518377588761822940045639788758586478154713974956534597112196180379054691462176 : Int) * 3861265536661241901476025 * 633259467703191953027409088904239516387049123906320785982419731479142671875 := rfl
  have hBridge23 : ((q11EdgeS002G024082P03LogY ^ 2) * q11EdgeS002G024082P03LogH2) = N3.frac (7006763038919081654518377588761822940045639788758586478154713974956534597112196180379054691462176) (2445182958406777859969019667260258689406209775199203773734694372693123629708353194878203124754296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2445182958406777859969019667260258689406209775199203773734694372693123629708353194878203124754296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2445182958406777859969019667260258689406209775199203773734694372693123629708353194878203124754296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2445182958406777859969019667260258689406209775199203773734694372693123629708353194878203124754296875 + (7006763038919081654518377588761822940045639788758586478154713974956534597112196180379054691462176 : Int) * 3) * (2445182958406777859969019667260258689406209775199203773734694372693123629708353194878203124754296875 : Int) = (822067749174511701644191600008848052742115564855159844389719504872664411166563261139780096276227801 : Int) * 3 * 2445182958406777859969019667260258689406209775199203773734694372693123629708353194878203124754296875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G024082P03LogY ^ 2) * q11EdgeS002G024082P03LogH2)) = N3.frac (822067749174511701644191600008848052742115564855159844389719504872664411166563261139780096276227801) (2445182958406777859969019667260258689406209775199203773734694372693123629708353194878203124754296875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2445182958406777859969019667260258689406209775199203773734694372693123629708353194878203124754296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2445182958406777859969019667260258689406209775199203773734694372693123629708353194878203124754296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (822067749174511701644191600008848052742115564855159844389719504872664411166563261139780096276227801 : Int) * 2445182958406777859969019667260258689406209775199203773734694372693123629708353194878203124754296875 = (822067749174511701644191600008848052742115564855159844389719504872664411166563261139780096276227801 : Int) * 2445182958406777859969019667260258689406209775199203773734694372693123629708353194878203124754296875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G024082P03LogY ^ 2) * q11EdgeS002G024082P03LogH2)) = q11EdgeS002G024082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082P03LogY ^ 2) 1 4 q11EdgeS002G024082P03LogH2 q11EdgeS002G024082P03LogH1 q11EdgeS002G024082P03LogH2_exact hBridge32
theorem q11EdgeS002G024082P03LogH0_exact : hsum (q11EdgeS002G024082P03LogY ^ 2) 0 6 = q11EdgeS002G024082P03LogH0 := by
  have hBridge1 : q11EdgeS002G024082P03LogY = N3.frac (-234012940907) (1965010314645) := rfl
  have hInt2 : (1965010314645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1965010314645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3861265536661241901476025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-234012940907 : Int) * (-234012940907 : Int) * (3861265536661241901476025 : Int) = (54762056511943073982649 : Int) * 1965010314645 * 1965010314645 := rfl
  have hBridge6 : (q11EdgeS002G024082P03LogY * q11EdgeS002G024082P03LogY) = N3.frac (54762056511943073982649) (3861265536661241901476025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P03LogY ^ 2) = (q11EdgeS002G024082P03LogY * q11EdgeS002G024082P03LogY) := pow_two q11EdgeS002G024082P03LogY
  have hBridge8 : (q11EdgeS002G024082P03LogY ^ 2) = N3.frac (54762056511943073982649) (3861265536661241901476025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G024082P03LogH0 = N3.frac (9486518808664410702492370908031622703504074030994317566004502107725563828841525506724357144399057223953318611122234990346724) (9441500688127470248379879610084437216526039614005288421745012554043001928625751369996313161213880318618568066004523544921875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G024082P03LogH1 = N3.frac (822067749174511701644191600008848052742115564855159844389719504872664411166563261139780096276227801) (2445182958406777859969019667260258689406209775199203773734694372693123629708353194878203124754296875) := rfl
  have hInt19 : (3861265536661241901476025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2445182958406777859969019667260258689406209775199203773734694372693123629708353194878203124754296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9441500688127470248379879610084437216526039614005288421745012554043001928625751369996313161213880318618568066004523544921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (54762056511943073982649 : Int) * (822067749174511701644191600008848052742115564855159844389719504872664411166563261139780096276227801 : Int) * (9441500688127470248379879610084437216526039614005288421745012554043001928625751369996313161213880318618568066004523544921875 : Int) = (45018120536940454112491297947185486978034416989029144259489553682561900215774136728043983185176905334750545117711445424849 : Int) * 3861265536661241901476025 * 2445182958406777859969019667260258689406209775199203773734694372693123629708353194878203124754296875 := rfl
  have hBridge23 : ((q11EdgeS002G024082P03LogY ^ 2) * q11EdgeS002G024082P03LogH1) = N3.frac (45018120536940454112491297947185486978034416989029144259489553682561900215774136728043983185176905334750545117711445424849) (9441500688127470248379879610084437216526039614005288421745012554043001928625751369996313161213880318618568066004523544921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9441500688127470248379879610084437216526039614005288421745012554043001928625751369996313161213880318618568066004523544921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9441500688127470248379879610084437216526039614005288421745012554043001928625751369996313161213880318618568066004523544921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9441500688127470248379879610084437216526039614005288421745012554043001928625751369996313161213880318618568066004523544921875 + (45018120536940454112491297947185486978034416989029144259489553682561900215774136728043983185176905334750545117711445424849 : Int) * 1) * (9441500688127470248379879610084437216526039614005288421745012554043001928625751369996313161213880318618568066004523544921875 : Int) = (9486518808664410702492370908031622703504074030994317566004502107725563828841525506724357144399057223953318611122234990346724 : Int) * 1 * 9441500688127470248379879610084437216526039614005288421745012554043001928625751369996313161213880318618568066004523544921875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G024082P03LogY ^ 2) * q11EdgeS002G024082P03LogH1)) = N3.frac (9486518808664410702492370908031622703504074030994317566004502107725563828841525506724357144399057223953318611122234990346724) (9441500688127470248379879610084437216526039614005288421745012554043001928625751369996313161213880318618568066004523544921875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9441500688127470248379879610084437216526039614005288421745012554043001928625751369996313161213880318618568066004523544921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9441500688127470248379879610084437216526039614005288421745012554043001928625751369996313161213880318618568066004523544921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9486518808664410702492370908031622703504074030994317566004502107725563828841525506724357144399057223953318611122234990346724 : Int) * 9441500688127470248379879610084437216526039614005288421745012554043001928625751369996313161213880318618568066004523544921875 = (9486518808664410702492370908031622703504074030994317566004502107725563828841525506724357144399057223953318611122234990346724 : Int) * 9441500688127470248379879610084437216526039614005288421745012554043001928625751369996313161213880318618568066004523544921875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G024082P03LogY ^ 2) * q11EdgeS002G024082P03LogH1)) = q11EdgeS002G024082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G024082P03LogY ^ 2) 0 5 q11EdgeS002G024082P03LogH1 q11EdgeS002G024082P03LogH0 q11EdgeS002G024082P03LogH1_exact hBridge32
theorem q11EdgeS002G024082P03LogP0_exact : (q11EdgeS002G024082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G024082P03LogP0 := by
  have hBridge1 : q11EdgeS002G024082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G024082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G024082P03LogP1_exact : (q11EdgeS002G024082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G024082P03LogP1 := by
  have hBridge1 : q11EdgeS002G024082P03LogP1 = N3.frac (54762056511943073982649) (3861265536661241901476025) := rfl
  have hBridge2 : q11EdgeS002G024082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G024082P03LogY = N3.frac (-234012940907) (1965010314645) := rfl
  have hInt4 : (1965010314645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1965010314645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3861265536661241901476025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-234012940907 : Int) * (-234012940907 : Int) * (3861265536661241901476025 : Int) = (54762056511943073982649 : Int) * 1965010314645 * 1965010314645 := rfl
  have hBridge8 : (q11EdgeS002G024082P03LogY * q11EdgeS002G024082P03LogY) = N3.frac (54762056511943073982649) (3861265536661241901476025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P03LogY ^ 2) = (q11EdgeS002G024082P03LogY * q11EdgeS002G024082P03LogY) := pow_two q11EdgeS002G024082P03LogY
  have hBridge10 : (q11EdgeS002G024082P03LogY ^ 2) = N3.frac (54762056511943073982649) (3861265536661241901476025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3861265536661241901476025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3861265536661241901476025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (54762056511943073982649 : Int) * (3861265536661241901476025 : Int) = (54762056511943073982649 : Int) * 1 * 3861265536661241901476025 := rfl
  have hBridge15 : (q11EdgeS002G024082P03LogP0 * (q11EdgeS002G024082P03LogY ^ 2)) = N3.frac (54762056511943073982649) (3861265536661241901476025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3861265536661241901476025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3861265536661241901476025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (54762056511943073982649 : Int) * 3861265536661241901476025 = (54762056511943073982649 : Int) * 3861265536661241901476025 := rfl
  have hBridge19 : (q11EdgeS002G024082P03LogP0 * (q11EdgeS002G024082P03LogY ^ 2)) = q11EdgeS002G024082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P03LogY ^ 2) 0 q11EdgeS002G024082P03LogP0 q11EdgeS002G024082P03LogP1 q11EdgeS002G024082P03LogP0_exact hBridge19
theorem q11EdgeS002G024082P03LogP2_exact : (q11EdgeS002G024082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G024082P03LogP2 := by
  have hBridge1 : q11EdgeS002G024082P03LogP2 = N3.frac (2998882833417246834585646131492027446353057201) (14909371544607828426694206577816429153073649800625) := rfl
  have hBridge2 : q11EdgeS002G024082P03LogP1 = N3.frac (54762056511943073982649) (3861265536661241901476025) := rfl
  have hBridge3 : q11EdgeS002G024082P03LogY = N3.frac (-234012940907) (1965010314645) := rfl
  have hInt4 : (1965010314645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1965010314645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3861265536661241901476025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-234012940907 : Int) * (-234012940907 : Int) * (3861265536661241901476025 : Int) = (54762056511943073982649 : Int) * 1965010314645 * 1965010314645 := rfl
  have hBridge8 : (q11EdgeS002G024082P03LogY * q11EdgeS002G024082P03LogY) = N3.frac (54762056511943073982649) (3861265536661241901476025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P03LogY ^ 2) = (q11EdgeS002G024082P03LogY * q11EdgeS002G024082P03LogY) := pow_two q11EdgeS002G024082P03LogY
  have hBridge10 : (q11EdgeS002G024082P03LogY ^ 2) = N3.frac (54762056511943073982649) (3861265536661241901476025) := hBridge9.trans hBridge8
  have hInt11 : (3861265536661241901476025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3861265536661241901476025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14909371544607828426694206577816429153073649800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54762056511943073982649 : Int) * (54762056511943073982649 : Int) * (14909371544607828426694206577816429153073649800625 : Int) = (2998882833417246834585646131492027446353057201 : Int) * 3861265536661241901476025 * 3861265536661241901476025 := rfl
  have hBridge15 : (q11EdgeS002G024082P03LogP1 * (q11EdgeS002G024082P03LogY ^ 2)) = N3.frac (2998882833417246834585646131492027446353057201) (14909371544607828426694206577816429153073649800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14909371544607828426694206577816429153073649800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14909371544607828426694206577816429153073649800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2998882833417246834585646131492027446353057201 : Int) * 14909371544607828426694206577816429153073649800625 = (2998882833417246834585646131492027446353057201 : Int) * 14909371544607828426694206577816429153073649800625 := rfl
  have hBridge19 : (q11EdgeS002G024082P03LogP1 * (q11EdgeS002G024082P03LogY ^ 2)) = q11EdgeS002G024082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P03LogY ^ 2) 1 q11EdgeS002G024082P03LogP1 q11EdgeS002G024082P03LogP2 q11EdgeS002G024082P03LogP1_exact hBridge19
theorem q11EdgeS002G024082P03LogP3_exact : (q11EdgeS002G024082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G024082P03LogP3 := by
  have hBridge1 : q11EdgeS002G024082P03LogP3 = N3.frac (164224991196291238774823543320872317576064305563201280556103978505449) (57569042518471995729764462627658137853368102173301889634765430134467515625) := rfl
  have hBridge2 : q11EdgeS002G024082P03LogP2 = N3.frac (2998882833417246834585646131492027446353057201) (14909371544607828426694206577816429153073649800625) := rfl
  have hBridge3 : q11EdgeS002G024082P03LogY = N3.frac (-234012940907) (1965010314645) := rfl
  have hInt4 : (1965010314645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1965010314645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3861265536661241901476025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-234012940907 : Int) * (-234012940907 : Int) * (3861265536661241901476025 : Int) = (54762056511943073982649 : Int) * 1965010314645 * 1965010314645 := rfl
  have hBridge8 : (q11EdgeS002G024082P03LogY * q11EdgeS002G024082P03LogY) = N3.frac (54762056511943073982649) (3861265536661241901476025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P03LogY ^ 2) = (q11EdgeS002G024082P03LogY * q11EdgeS002G024082P03LogY) := pow_two q11EdgeS002G024082P03LogY
  have hBridge10 : (q11EdgeS002G024082P03LogY ^ 2) = N3.frac (54762056511943073982649) (3861265536661241901476025) := hBridge9.trans hBridge8
  have hInt11 : (14909371544607828426694206577816429153073649800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3861265536661241901476025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (57569042518471995729764462627658137853368102173301889634765430134467515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2998882833417246834585646131492027446353057201 : Int) * (54762056511943073982649 : Int) * (57569042518471995729764462627658137853368102173301889634765430134467515625 : Int) = (164224991196291238774823543320872317576064305563201280556103978505449 : Int) * 14909371544607828426694206577816429153073649800625 * 3861265536661241901476025 := rfl
  have hBridge15 : (q11EdgeS002G024082P03LogP2 * (q11EdgeS002G024082P03LogY ^ 2)) = N3.frac (164224991196291238774823543320872317576064305563201280556103978505449) (57569042518471995729764462627658137853368102173301889634765430134467515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (57569042518471995729764462627658137853368102173301889634765430134467515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (57569042518471995729764462627658137853368102173301889634765430134467515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (164224991196291238774823543320872317576064305563201280556103978505449 : Int) * 57569042518471995729764462627658137853368102173301889634765430134467515625 = (164224991196291238774823543320872317576064305563201280556103978505449 : Int) * 57569042518471995729764462627658137853368102173301889634765430134467515625 := rfl
  have hBridge19 : (q11EdgeS002G024082P03LogP2 * (q11EdgeS002G024082P03LogY ^ 2)) = q11EdgeS002G024082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P03LogY ^ 2) 2 q11EdgeS002G024082P03LogP2 q11EdgeS002G024082P03LogP3 q11EdgeS002G024082P03LogP2_exact hBridge19
theorem q11EdgeS002G024082P03LogP4_exact : (q11EdgeS002G024082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G024082P03LogP4 := by
  have hBridge1 : q11EdgeS002G024082P03LogP4 = N3.frac (8993298248564654627899064624860345115227797082087273894523350295539389243924526679177954401) (222289359855161623633547242478205335400564525018109433975881306608465784518941199534382102250390625) := rfl
  have hBridge2 : q11EdgeS002G024082P03LogP3 = N3.frac (164224991196291238774823543320872317576064305563201280556103978505449) (57569042518471995729764462627658137853368102173301889634765430134467515625) := rfl
  have hBridge3 : q11EdgeS002G024082P03LogY = N3.frac (-234012940907) (1965010314645) := rfl
  have hInt4 : (1965010314645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1965010314645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3861265536661241901476025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-234012940907 : Int) * (-234012940907 : Int) * (3861265536661241901476025 : Int) = (54762056511943073982649 : Int) * 1965010314645 * 1965010314645 := rfl
  have hBridge8 : (q11EdgeS002G024082P03LogY * q11EdgeS002G024082P03LogY) = N3.frac (54762056511943073982649) (3861265536661241901476025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P03LogY ^ 2) = (q11EdgeS002G024082P03LogY * q11EdgeS002G024082P03LogY) := pow_two q11EdgeS002G024082P03LogY
  have hBridge10 : (q11EdgeS002G024082P03LogY ^ 2) = N3.frac (54762056511943073982649) (3861265536661241901476025) := hBridge9.trans hBridge8
  have hInt11 : (57569042518471995729764462627658137853368102173301889634765430134467515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3861265536661241901476025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (222289359855161623633547242478205335400564525018109433975881306608465784518941199534382102250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (164224991196291238774823543320872317576064305563201280556103978505449 : Int) * (54762056511943073982649 : Int) * (222289359855161623633547242478205335400564525018109433975881306608465784518941199534382102250390625 : Int) = (8993298248564654627899064624860345115227797082087273894523350295539389243924526679177954401 : Int) * 57569042518471995729764462627658137853368102173301889634765430134467515625 * 3861265536661241901476025 := rfl
  have hBridge15 : (q11EdgeS002G024082P03LogP3 * (q11EdgeS002G024082P03LogY ^ 2)) = N3.frac (8993298248564654627899064624860345115227797082087273894523350295539389243924526679177954401) (222289359855161623633547242478205335400564525018109433975881306608465784518941199534382102250390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (222289359855161623633547242478205335400564525018109433975881306608465784518941199534382102250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (222289359855161623633547242478205335400564525018109433975881306608465784518941199534382102250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8993298248564654627899064624860345115227797082087273894523350295539389243924526679177954401 : Int) * 222289359855161623633547242478205335400564525018109433975881306608465784518941199534382102250390625 = (8993298248564654627899064624860345115227797082087273894523350295539389243924526679177954401 : Int) * 222289359855161623633547242478205335400564525018109433975881306608465784518941199534382102250390625 := rfl
  have hBridge19 : (q11EdgeS002G024082P03LogP3 * (q11EdgeS002G024082P03LogY ^ 2)) = q11EdgeS002G024082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P03LogY ^ 2) 3 q11EdgeS002G024082P03LogP3 q11EdgeS002G024082P03LogP4 q11EdgeS002G024082P03LogP3_exact hBridge19
theorem q11EdgeS002G024082P03LogP5_exact : (q11EdgeS002G024082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G024082P03LogP5 := by
  have hBridge1 : q11EdgeS002G024082P03LogP5 = N3.frac (492491506916656286966630399378349194706416305250550690256897628862884009714961356417991242235047762669351987188249) (858318244375224568034534510007676110593276328545935311067728414003909266238704669999664832837625483510778915091320322265625) := rfl
  have hBridge2 : q11EdgeS002G024082P03LogP4 = N3.frac (8993298248564654627899064624860345115227797082087273894523350295539389243924526679177954401) (222289359855161623633547242478205335400564525018109433975881306608465784518941199534382102250390625) := rfl
  have hBridge3 : q11EdgeS002G024082P03LogY = N3.frac (-234012940907) (1965010314645) := rfl
  have hInt4 : (1965010314645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1965010314645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3861265536661241901476025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-234012940907 : Int) * (-234012940907 : Int) * (3861265536661241901476025 : Int) = (54762056511943073982649 : Int) * 1965010314645 * 1965010314645 := rfl
  have hBridge8 : (q11EdgeS002G024082P03LogY * q11EdgeS002G024082P03LogY) = N3.frac (54762056511943073982649) (3861265536661241901476025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P03LogY ^ 2) = (q11EdgeS002G024082P03LogY * q11EdgeS002G024082P03LogY) := pow_two q11EdgeS002G024082P03LogY
  have hBridge10 : (q11EdgeS002G024082P03LogY ^ 2) = N3.frac (54762056511943073982649) (3861265536661241901476025) := hBridge9.trans hBridge8
  have hInt11 : (222289359855161623633547242478205335400564525018109433975881306608465784518941199534382102250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3861265536661241901476025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (858318244375224568034534510007676110593276328545935311067728414003909266238704669999664832837625483510778915091320322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8993298248564654627899064624860345115227797082087273894523350295539389243924526679177954401 : Int) * (54762056511943073982649 : Int) * (858318244375224568034534510007676110593276328545935311067728414003909266238704669999664832837625483510778915091320322265625 : Int) = (492491506916656286966630399378349194706416305250550690256897628862884009714961356417991242235047762669351987188249 : Int) * 222289359855161623633547242478205335400564525018109433975881306608465784518941199534382102250390625 * 3861265536661241901476025 := rfl
  have hBridge15 : (q11EdgeS002G024082P03LogP4 * (q11EdgeS002G024082P03LogY ^ 2)) = N3.frac (492491506916656286966630399378349194706416305250550690256897628862884009714961356417991242235047762669351987188249) (858318244375224568034534510007676110593276328545935311067728414003909266238704669999664832837625483510778915091320322265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (858318244375224568034534510007676110593276328545935311067728414003909266238704669999664832837625483510778915091320322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (858318244375224568034534510007676110593276328545935311067728414003909266238704669999664832837625483510778915091320322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (492491506916656286966630399378349194706416305250550690256897628862884009714961356417991242235047762669351987188249 : Int) * 858318244375224568034534510007676110593276328545935311067728414003909266238704669999664832837625483510778915091320322265625 = (492491506916656286966630399378349194706416305250550690256897628862884009714961356417991242235047762669351987188249 : Int) * 858318244375224568034534510007676110593276328545935311067728414003909266238704669999664832837625483510778915091320322265625 := rfl
  have hBridge19 : (q11EdgeS002G024082P03LogP4 * (q11EdgeS002G024082P03LogY ^ 2)) = q11EdgeS002G024082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P03LogY ^ 2) 4 q11EdgeS002G024082P03LogP4 q11EdgeS002G024082P03LogP5 q11EdgeS002G024082P03LogP4_exact hBridge19
theorem q11EdgeS002G024082P03LogP6_exact : (q11EdgeS002G024082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G024082P03LogP6 := by
  have hBridge1 : q11EdgeS002G024082P03LogP6 = N3.frac (26969847733421934880878745276671522632509444991257304887025113588592187258243791518521275958057021701654179119864362459028883407722691601) (3314194656493636464794472354243062569330560966826421307362438282010764551677234094467366054816559797520496060451827727694592021551200258359619140625) := rfl
  have hBridge2 : q11EdgeS002G024082P03LogP5 = N3.frac (492491506916656286966630399378349194706416305250550690256897628862884009714961356417991242235047762669351987188249) (858318244375224568034534510007676110593276328545935311067728414003909266238704669999664832837625483510778915091320322265625) := rfl
  have hBridge3 : q11EdgeS002G024082P03LogY = N3.frac (-234012940907) (1965010314645) := rfl
  have hInt4 : (1965010314645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1965010314645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3861265536661241901476025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-234012940907 : Int) * (-234012940907 : Int) * (3861265536661241901476025 : Int) = (54762056511943073982649 : Int) * 1965010314645 * 1965010314645 := rfl
  have hBridge8 : (q11EdgeS002G024082P03LogY * q11EdgeS002G024082P03LogY) = N3.frac (54762056511943073982649) (3861265536661241901476025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P03LogY ^ 2) = (q11EdgeS002G024082P03LogY * q11EdgeS002G024082P03LogY) := pow_two q11EdgeS002G024082P03LogY
  have hBridge10 : (q11EdgeS002G024082P03LogY ^ 2) = N3.frac (54762056511943073982649) (3861265536661241901476025) := hBridge9.trans hBridge8
  have hInt11 : (858318244375224568034534510007676110593276328545935311067728414003909266238704669999664832837625483510778915091320322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3861265536661241901476025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3314194656493636464794472354243062569330560966826421307362438282010764551677234094467366054816559797520496060451827727694592021551200258359619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (492491506916656286966630399378349194706416305250550690256897628862884009714961356417991242235047762669351987188249 : Int) * (54762056511943073982649 : Int) * (3314194656493636464794472354243062569330560966826421307362438282010764551677234094467366054816559797520496060451827727694592021551200258359619140625 : Int) = (26969847733421934880878745276671522632509444991257304887025113588592187258243791518521275958057021701654179119864362459028883407722691601 : Int) * 858318244375224568034534510007676110593276328545935311067728414003909266238704669999664832837625483510778915091320322265625 * 3861265536661241901476025 := rfl
  have hBridge15 : (q11EdgeS002G024082P03LogP5 * (q11EdgeS002G024082P03LogY ^ 2)) = N3.frac (26969847733421934880878745276671522632509444991257304887025113588592187258243791518521275958057021701654179119864362459028883407722691601) (3314194656493636464794472354243062569330560966826421307362438282010764551677234094467366054816559797520496060451827727694592021551200258359619140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3314194656493636464794472354243062569330560966826421307362438282010764551677234094467366054816559797520496060451827727694592021551200258359619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3314194656493636464794472354243062569330560966826421307362438282010764551677234094467366054816559797520496060451827727694592021551200258359619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26969847733421934880878745276671522632509444991257304887025113588592187258243791518521275958057021701654179119864362459028883407722691601 : Int) * 3314194656493636464794472354243062569330560966826421307362438282010764551677234094467366054816559797520496060451827727694592021551200258359619140625 = (26969847733421934880878745276671522632509444991257304887025113588592187258243791518521275958057021701654179119864362459028883407722691601 : Int) * 3314194656493636464794472354243062569330560966826421307362438282010764551677234094467366054816559797520496060451827727694592021551200258359619140625 := rfl
  have hBridge19 : (q11EdgeS002G024082P03LogP5 * (q11EdgeS002G024082P03LogY ^ 2)) = q11EdgeS002G024082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P03LogY ^ 2) 5 q11EdgeS002G024082P03LogP5 q11EdgeS002G024082P03LogP6 q11EdgeS002G024082P03LogP5_exact hBridge19
def q11EdgeS002G024082P03LogPositive : QI := ⟨((1261116563793 : Rat) / 1099511627776), ((157639570475 : Rat) / 137438953472)⟩
theorem q11EdgeS002G024082P03LogPositive_exact : logPos q11EdgeS002G024082P03LogArgument q11EdgeS002G024082P03LogK = q11EdgeS002G024082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G024082P03LogArgument q11EdgeS002G024082P03LogK q11EdgeS002G024082P03LogDown q11EdgeS002G024082P03LogUp q11EdgeS002G024082P03LogY q11EdgeS002G024082P03LogH0 q11EdgeS002G024082P03LogP6 q11EdgeS002G024082P03LogPositive
    q11EdgeS002G024082P03LogDown_exact q11EdgeS002G024082P03LogUp_exact q11EdgeS002G024082P03LogY_exact q11EdgeS002G024082P03LogH0_exact q11EdgeS002G024082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P03LogDown = N3.frac (865498686869) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G024082P03LogUp = N3.frac (432749343435) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G024082P03LogY = N3.frac (-234012940907) (1965010314645) := rfl
  have hBridge7 : q11EdgeS002G024082P03LogH0 = N3.frac (9486518808664410702492370908031622703504074030994317566004502107725563828841525506724357144399057223953318611122234990346724) (9441500688127470248379879610084437216526039614005288421745012554043001928625751369996313161213880318618568066004523544921875) := rfl
  have hBridge8 : q11EdgeS002G024082P03LogP6 = N3.frac (26969847733421934880878745276671522632509444991257304887025113588592187258243791518521275958057021701654179119864362459028883407722691601) (3314194656493636464794472354243062569330560966826421307362438282010764551677234094467366054816559797520496060451827727694592021551200258359619140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (865498686869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 865498686868 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G024082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1965010314645 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1965010314644 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-234012940907 : Int) * 1 < (0 : Int) * 1965010314645 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 234012940906 rfl
  have hBridge16 : q11EdgeS002G024082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G024082P03LogY) = N3.frac (234012940907) (1965010314645) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-234012940907) (1965010314645))
  have hInt18 : (1965010314645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9441500688127470248379879610084437216526039614005288421745012554043001928625751369996313161213880318618568066004523544921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18552646237898344328636823534099239889863581095752266150307142578779514286629229532005995137406841575030045287118897939000244385693359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-234012940907 : Int) * (9486518808664410702492370908031622703504074030994317566004502107725563828841525506724357144399057223953318611122234990346724 : Int) * (18552646237898344328636823534099239889863581095752266150307142578779514286629229532005995137406841575030045287118897939000244385693359375 : Int) = (-2219968165385128781316325550919530055402418458048826523026203623831139316451948570672820219569819844175499413071090889749775638853038668 : Int) * 1965010314645 * 9441500688127470248379879610084437216526039614005288421745012554043001928625751369996313161213880318618568066004523544921875 := rfl
  have hBridge22 : (q11EdgeS002G024082P03LogY * q11EdgeS002G024082P03LogH0) = N3.frac (-2219968165385128781316325550919530055402418458048826523026203623831139316451948570672820219569819844175499413071090889749775638853038668) (18552646237898344328636823534099239889863581095752266150307142578779514286629229532005995137406841575030045287118897939000244385693359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (18552646237898344328636823534099239889863581095752266150307142578779514286629229532005995137406841575030045287118897939000244385693359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18552646237898344328636823534099239889863581095752266150307142578779514286629229532005995137406841575030045287118897939000244385693359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2219968165385128781316325550919530055402418458048826523026203623831139316451948570672820219569819844175499413071090889749775638853038668 : Int) * (18552646237898344328636823534099239889863581095752266150307142578779514286629229532005995137406841575030045287118897939000244385693359375 : Int) = (-4439936330770257562632651101839060110804836916097653046052407247662278632903897141345640439139639688350998826142181779499551277706077336 : Int) * 1 * 18552646237898344328636823534099239889863581095752266150307142578779514286629229532005995137406841575030045287118897939000244385693359375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G024082P03LogY * q11EdgeS002G024082P03LogH0)) = N3.frac (-4439936330770257562632651101839060110804836916097653046052407247662278632903897141345640439139639688350998826142181779499551277706077336) (18552646237898344328636823534099239889863581095752266150307142578779514286629229532005995137406841575030045287118897939000244385693359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1965010314645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3314194656493636464794472354243062569330560966826421307362438282010764551677234094467366054816559797520496060451827727694592021551200258359619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6512426684751338282126031586067914280168667732437941540279597103588365694968294130452640625059480485482207454584928944062485648733230640656640499081895751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (234012940907 : Int) * (26969847733421934880878745276671522632509444991257304887025113588592187258243791518521275958057021701654179119864362459028883407722691601 : Int) * (6512426684751338282126031586067914280168667732437941540279597103588365694968294130452640625059480485482207454584928944062485648733230640656640499081895751953125 : Int) = (6311293383912055136176679902662038391451145827858462820159490217232186226185282733223347146795037630005616002526412321979955301497603017067798222107 : Int) * 1965010314645 * 3314194656493636464794472354243062569330560966826421307362438282010764551677234094467366054816559797520496060451827727694592021551200258359619140625 := rfl
  have hBridge32 : ((-q11EdgeS002G024082P03LogY) * q11EdgeS002G024082P03LogP6) = N3.frac (6311293383912055136176679902662038391451145827858462820159490217232186226185282733223347146795037630005616002526412321979955301497603017067798222107) (6512426684751338282126031586067914280168667732437941540279597103588365694968294130452640625059480485482207454584928944062485648733230640656640499081895751953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1965010314645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1965010314645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3861265536661241901476025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-234012940907 : Int) * (-234012940907 : Int) * (3861265536661241901476025 : Int) = (54762056511943073982649 : Int) * 1965010314645 * 1965010314645 := rfl
  have hBridge37 : (q11EdgeS002G024082P03LogY * q11EdgeS002G024082P03LogY) = N3.frac (54762056511943073982649) (3861265536661241901476025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G024082P03LogY ^ 2) = (q11EdgeS002G024082P03LogY * q11EdgeS002G024082P03LogY) := pow_two q11EdgeS002G024082P03LogY
  have hBridge39 : (q11EdgeS002G024082P03LogY ^ 2) = N3.frac (54762056511943073982649) (3861265536661241901476025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3861265536661241901476025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3861265536661241901476025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3861265536661241901476025 - (54762056511943073982649 : Int) * 1) * (3861265536661241901476025 : Int) = (3806503480149298827493376 : Int) * 1 * 3861265536661241901476025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G024082P03LogY ^ 2)) = N3.frac (3806503480149298827493376) (3861265536661241901476025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6512426684751338282126031586067914280168667732437941540279597103588365694968294130452640625059480485482207454584928944062485648733230640656640499081895751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3861265536661241901476025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6420064770048985809401086234770142645477551875577382067867896681864629765970123003170090842284041582884189419619612754419546479126842009352514882764800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3806503480149298827493376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (6311293383912055136176679902662038391451145827858462820159490217232186226185282733223347146795037630005616002526412321979955301497603017067798222107 : Int) * 3861265536661241901476025 * (6420064770048985809401086234770142645477551875577382067867896681864629765970123003170090842284041582884189419619612754419546479126842009352514882764800000000000 : Int) = (6311293383912055136176679902662038391451145827858462820159490217232186226185282733223347146795037630005616002526412321979955301497603017067798222107 : Int) * 6512426684751338282126031586067914280168667732437941540279597103588365694968294130452640625059480485482207454584928944062485648733230640656640499081895751953125 * (3806503480149298827493376 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G024082P03LogY) * q11EdgeS002G024082P03LogP6) / ((1 : Rat) - (q11EdgeS002G024082P03LogY ^ 2))) = N3.frac (6311293383912055136176679902662038391451145827858462820159490217232186226185282733223347146795037630005616002526412321979955301497603017067798222107) (6420064770048985809401086234770142645477551875577382067867896681864629765970123003170090842284041582884189419619612754419546479126842009352514882764800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6420064770048985809401086234770142645477551875577382067867896681864629765970123003170090842284041582884189419619612754419546479126842009352514882764800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3210032385024492904700543117385071322738775937788691033933948340932314882985061501585045421142020791442094709809806377209773239563421004676257441382400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (6311293383912055136176679902662038391451145827858462820159490217232186226185282733223347146795037630005616002526412321979955301497603017067798222107 : Int) * (3210032385024492904700543117385071322738775937788691033933948340932314882985061501585045421142020791442094709809806377209773239563421004676257441382400000000000 : Int) = (6311293383912055136176679902662038391451145827858462820159490217232186226185282733223347146795037630005616002526412321979955301497603017067798222107 : Int) * 1 * 6420064770048985809401086234770142645477551875577382067867896681864629765970123003170090842284041582884189419619612754419546479126842009352514882764800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G024082P03LogY) * q11EdgeS002G024082P03LogP6) / ((1 : Rat) - (q11EdgeS002G024082P03LogY ^ 2)))) = N3.frac (6311293383912055136176679902662038391451145827858462820159490217232186226185282733223347146795037630005616002526412321979955301497603017067798222107) (3210032385024492904700543117385071322738775937788691033933948340932314882985061501585045421142020791442094709809806377209773239563421004676257441382400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G024082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G024082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G024082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G024082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((432749343435 : Int) * 1099511627776 - (865498686869 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G024082P03LogUp - q11EdgeS002G024082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (865498686869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (865498686869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (865498686869 : Int) = (1 : Int) * 1099511627776 * (865498686869 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G024082P03LogUp - q11EdgeS002G024082P03LogDown) / q11EdgeS002G024082P03LogDown) = N3.frac (1) (865498686869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (18552646237898344328636823534099239889863581095752266150307142578779514286629229532005995137406841575030045287118897939000244385693359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3210032385024492904700543117385071322738775937788691033933948340932314882985061501585045421142020791442094709809806377209773239563421004676257441382400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (7062071247053884390341194858247156910025307063135120274654686350051092742567135303487099926512445741172608361581574029861501127039526210287766371041280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4439936330770257562632651101839060110804836916097653046052407247662278632903897141345640439139639688350998826142181779499551277706077336 : Int) * 3210032385024492904700543117385071322738775937788691033933948340932314882985061501585045421142020791442094709809806377209773239563421004676257441382400000000000 - (6311293383912055136176679902662038391451145827858462820159490217232186226185282733223347146795037630005616002526412321979955301497603017067798222107 : Int) * 18552646237898344328636823534099239889863581095752266150307142578779514286629229532005995137406841575030045287118897939000244385693359375) * (7062071247053884390341194858247156910025307063135120274654686350051092742567135303487099926512445741172608361581574029861501127039526210287766371041280000000000 : Int) = (-1690063309485714223543281108149114410619263825391670984657209886819239131750886424133264826426383079201954311302066203041448273985696954369631575460109004461269 : Int) * 18552646237898344328636823534099239889863581095752266150307142578779514286629229532005995137406841575030045287118897939000244385693359375 * 3210032385024492904700543117385071322738775937788691033933948340932314882985061501585045421142020791442094709809806377209773239563421004676257441382400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G024082P03LogY * q11EdgeS002G024082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G024082P03LogY) * q11EdgeS002G024082P03LogP6) / ((1 : Rat) - (q11EdgeS002G024082P03LogY ^ 2))))) = N3.frac (-1690063309485714223543281108149114410619263825391670984657209886819239131750886424133264826426383079201954311302066203041448273985696954369631575460109004461269) (7062071247053884390341194858247156910025307063135120274654686350051092742567135303487099926512445741172608361581574029861501127039526210287766371041280000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G024082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (7062071247053884390341194858247156910025307063135120274654686350051092742567135303487099926512445741172608361581574029861501127039526210287766371041280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (344827697610052948747128655187849458497329446442144544660873356936088512820660903490581051099240514705693767655350294426831109718726865736707342336000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1690063309485714223543281108149114410619263825391670984657209886819239131750886424133264826426383079201954311302066203041448273985696954369631575460109004461269 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 7062071247053884390341194858247156910025307063135120274654686350051092742567135303487099926512445741172608361581574029861501127039526210287766371041280000000000) * (344827697610052948747128655187849458497329446442144544660873356936088512820660903490581051099240514705693767655350294426831109718726865736707342336000000000000000000000 : Int) = (395510070221289045995689867614385362401818079784670437282885434588263339420105281613243434729834553536605040592380406510719438029112374047702948228975306894754126765599 : Int) * 7062071247053884390341194858247156910025307063135120274654686350051092742567135303487099926512445741172608361581574029861501127039526210287766371041280000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G024082P03LogY * q11EdgeS002G024082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G024082P03LogY) * q11EdgeS002G024082P03LogP6) / ((1 : Rat) - (q11EdgeS002G024082P03LogY ^ 2))))) + ((q11EdgeS002G024082P03LogK : Rat) * L2.lo)) = N3.frac (395510070221289045995689867614385362401818079784670437282885434588263339420105281613243434729834553536605040592380406510719438029112374047702948228975306894754126765599) (344827697610052948747128655187849458497329446442144544660873356936088512820660903490581051099240514705693767655350294426831109718726865736707342336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (18552646237898344328636823534099239889863581095752266150307142578779514286629229532005995137406841575030045287118897939000244385693359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3210032385024492904700543117385071322738775937788691033933948340932314882985061501585045421142020791442094709809806377209773239563421004676257441382400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (11770118745089807317235324763745261516708845105225200457757810583418487904278558839145166544187409568621013935969290049769168545065877017146277285068800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4439936330770257562632651101839060110804836916097653046052407247662278632903897141345640439139639688350998826142181779499551277706077336 : Int) * 3210032385024492904700543117385071322738775937788691033933948340932314882985061501585045421142020791442094709809806377209773239563421004676257441382400000000000 + (6311293383912055136176679902662038391451145827858462820159490217232186226185282733223347146795037630005616002526412321979955301497603017067798222107 : Int) * 18552646237898344328636823534099239889863581095752266150307142578779514286629229532005995137406841575030045287118897939000244385693359375) * (11770118745089807317235324763745261516708845105225200457757810583418487904278558839145166544187409568621013935969290049769168545065877017146277285068800000000000 : Int) = (-2816772182429907554423446775916561698412584760782143238357721084017562291325108007896749304000333919593426909550069154383886766281641918405070203641684487139997 : Int) * 18552646237898344328636823534099239889863581095752266150307142578779514286629229532005995137406841575030045287118897939000244385693359375 * 3210032385024492904700543117385071322738775937788691033933948340932314882985061501585045421142020791442094709809806377209773239563421004676257441382400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G024082P03LogY * q11EdgeS002G024082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G024082P03LogY) * q11EdgeS002G024082P03LogP6) / ((1 : Rat) - (q11EdgeS002G024082P03LogY ^ 2))))) = N3.frac (-2816772182429907554423446775916561698412584760782143238357721084017562291325108007896749304000333919593426909550069154383886766281641918405070203641684487139997) (11770118745089807317235324763745261516708845105225200457757810583418487904278558839145166544187409568621013935969290049769168545065877017146277285068800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (11770118745089807317235324763745261516708845105225200457757810583418487904278558839145166544187409568621013935969290049769168545065877017146277285068800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (865498686869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (11770118745089807317235324763745261516708845105225200457757810583418487904278558839145166544187409568621013935969290049769168545065877017146277285068800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2816772182429907554423446775916561698412584760782143238357721084017562291325108007896749304000333919593426909550069154383886766281641918405070203641684487139997 : Int) * 865498686869 + (1 : Int) * 11770118745089807317235324763745261516708845105225200457757810583418487904278558839145166544187409568621013935969290049769168545065877017146277285068800000000000) * (11770118745089807317235324763745261516708845105225200457757810583418487904278558839145166544187409568621013935969290049769168545065877017146277285068800000000000 : Int) = (-2816772182416308320913724181840565157255843747253324427015606980101452297045672553184286402937056157990679618104922329897388701776201004899353196486484487139997 : Int) * 11770118745089807317235324763745261516708845105225200457757810583418487904278558839145166544187409568621013935969290049769168545065877017146277285068800000000000 * 865498686869 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G024082P03LogY * q11EdgeS002G024082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G024082P03LogY) * q11EdgeS002G024082P03LogP6) / ((1 : Rat) - (q11EdgeS002G024082P03LogY ^ 2))))) + ((q11EdgeS002G024082P03LogUp - q11EdgeS002G024082P03LogDown) / q11EdgeS002G024082P03LogDown)) = N3.frac (-2816772182416308320913724181840565157255843747253324427015606980101452297045672553184286402937056157990679618104922329897388701776201004899353196486484487139997) (11770118745089807317235324763745261516708845105225200457757810583418487904278558839145166544187409568621013935969290049769168545065877017146277285068800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G024082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (11770118745089807317235324763745261516708845105225200457757810583418487904278558839145166544187409568621013935969290049769168545065877017146277285068800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (114942565870017649582376218395949819499109815480714848220291118978696170940220301163527017033080171568564589218450098142277036572908955245569114112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2816772182416308320913724181840565157255843747253324427015606980101452297045672553184286402937056157990679618104922329897388701776201004899353196486484487139997 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 11770118745089807317235324763745261516708845105225200457757810583418487904278558839145166544187409568621013935969290049769168545065877017146277285068800000000000) * (114942565870017649582376218395949819499109815480714848220291118978696170940220301163527017033080171568564589218450098142277036572908955245569114112000000000000000000000 : Int) = (131836690074347800992853177576196212679617093762145527308290853080277851324813613807975597549093348168036978704819147492267160815093764973741846346870306800169447410507 : Int) * 11770118745089807317235324763745261516708845105225200457757810583418487904278558839145166544187409568621013935969290049769168545065877017146277285068800000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G024082P03LogY * q11EdgeS002G024082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G024082P03LogY) * q11EdgeS002G024082P03LogP6) / ((1 : Rat) - (q11EdgeS002G024082P03LogY ^ 2))))) + ((q11EdgeS002G024082P03LogUp - q11EdgeS002G024082P03LogDown) / q11EdgeS002G024082P03LogDown)) + ((q11EdgeS002G024082P03LogK : Rat) * L2.hi)) = N3.frac (131836690074347800992853177576196212679617093762145527308290853080277851324813613807975597549093348168036978704819147492267160815093764973741846346870306800169447410507) (114942565870017649582376218395949819499109815480714848220291118978696170940220301163527017033080171568564589218450098142277036572908955245569114112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (344827697610052948747128655187849458497329446442144544660873356936088512820660903490581051099240514705693767655350294426831109718726865736707342336000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1261116563793 : Int) * 344827697610052948747128655187849458497329446442144544660873356936088512820660903490581051099240514705693767655350294426831109718726865736707342336000000000000000000000 ≤ (395510070221289045995689867614385362401818079784670437282885434588263339420105281613243434729834553536605040592380406510719438029112374047702948228975306894754126765599 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 167930314953066914976943662642789121677474528069850376677868668254041422571797695513257412509616824883646445913630149799512005024415448105262411912265835337206489677824 rfl
  have hInt115 : (395510070221289045995689867614385362401818079784670437282885434588263339420105281613243434729834553536605040592380406510719438029112374047702948228975306894754126765599 : Int) * 1099511627776 < ((1261116563793 : Int)+1) * 344827697610052948747128655187849458497329446442144544660873356936088512820660903490581051099240514705693767655350294426831109718726865736707342336000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 176897382656986033770184992545060336819854918372294167983004688682047090248863207977323638589623689822047321741720144627319104694311417631444930423734164662793510322175 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G024082P03LogY * q11EdgeS002G024082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G024082P03LogY) * q11EdgeS002G024082P03LogP6) / ((1 : Rat) - (q11EdgeS002G024082P03LogY ^ 2))))) + ((q11EdgeS002G024082P03LogK : Rat) * L2.lo))) = N3.frac (1261116563793) 1099511627776 := root129_rdn_cert (1261116563793 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (114942565870017649582376218395949819499109815480714848220291118978696170940220301163527017033080171568564589218450098142277036572908955245569114112000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1261116563800 : Int)-1) * 114942565870017649582376218395949819499109815480714848220291118978696170940220301163527017033080171568564589218450098142277036572908955245569114112000000000000000000000 < (131836690074347800992853177576196212679617093762145527308290853080277851324813613807975597549093348168036978704819147492267160815093764973741846346870306800169447410507 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9300010409322286621272088180423700418999761205369096897974531136189370404165844431293435782695348334998333172564588142115703380073965365090921526831074948979655442431 rfl
  have hInt119 : (131836690074347800992853177576196212679617093762145527308290853080277851324813613807975597549093348168036978704819147492267160815093764973741846346870306800169447410507 : Int) * 1099511627776 ≤ (1261116563800 : Int) * 114942565870017649582376218395949819499109815480714848220291118978696170940220301163527017033080171568564589218450098142277036572908955245569114112000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 105642555460695362961104130215526119080110054275345751322316587842506800536054456732233581250384823233566256045885510000161333192834989880478192585168925051020344557568 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G024082P03LogY * q11EdgeS002G024082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G024082P03LogY) * q11EdgeS002G024082P03LogP6) / ((1 : Rat) - (q11EdgeS002G024082P03LogY ^ 2))))) + ((q11EdgeS002G024082P03LogUp - q11EdgeS002G024082P03LogDown) / q11EdgeS002G024082P03LogDown)) + ((q11EdgeS002G024082P03LogK : Rat) * L2.hi))) = N3.frac (1261116563800) 1099511627776 := root129_rup_cert (1261116563800 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G024082P03LogPositive.lo = N3.frac (1261116563793) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G024082P03LogPositive.hi = N3.frac (157639570475) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1261116563793 : Int) * 1099511627776 = (1261116563793 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G024082P03LogY * q11EdgeS002G024082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G024082P03LogY) * q11EdgeS002G024082P03LogP6) / ((1 : Rat) - (q11EdgeS002G024082P03LogY ^ 2))))) + ((q11EdgeS002G024082P03LogK : Rat) * L2.lo))) = q11EdgeS002G024082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1261116563800 : Int) * 137438953472 = (157639570475 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G024082P03LogY * q11EdgeS002G024082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G024082P03LogY) * q11EdgeS002G024082P03LogP6) / ((1 : Rat) - (q11EdgeS002G024082P03LogY ^ 2))))) + ((q11EdgeS002G024082P03LogUp - q11EdgeS002G024082P03LogDown) / q11EdgeS002G024082P03LogDown)) + ((q11EdgeS002G024082P03LogK : Rat) * L2.hi))) = q11EdgeS002G024082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G024082P03LogValue : QI := ⟨((1261116563793 : Rat) / 1099511627776), ((157639570475 : Rat) / 137438953472)⟩
theorem q11EdgeS002G024082P03LogValue_exact : logI q11EdgeS002G024082P03LogArgument = q11EdgeS002G024082P03LogValue := by
  refine q11LogI082_exact q11EdgeS002G024082P03LogArgument q11EdgeS002G024082P03LogK q11EdgeS002G024082P03LogPositive q11EdgeS002G024082P03LogValue q11EdgeS002G024082P03LogK_exact q11EdgeS002G024082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P03LogArgument = N3.frac (498347739658352514764996063845009937361) (158272664864452345405001784960001562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (158272664864452345405001784960001562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 158272664864452345405001784960001562499 rfl
  have hInt7 : (0 : Int) * 158272664864452345405001784960001562500 < (498347739658352514764996063845009937361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 498347739658352514764996063845009937360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G024082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G024082P03LogPositive.lo = N3.frac (1261116563793) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G024082P03LogPositive.hi = N3.frac (157639570475) (137438953472) := rfl
  have hBridge11 : q11EdgeS002G024082P03LogValue.lo = N3.frac (1261116563793) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G024082P03LogValue.hi = N3.frac (157639570475) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1261116563793 : Int) * 1099511627776 = (1261116563793 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G024082P03LogPositive.lo = q11EdgeS002G024082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (157639570475 : Int) * 137438953472 = (157639570475 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS002G024082P03LogPositive.hi = q11EdgeS002G024082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G024082P03AtanMagnitude : Rat := ((7401660959737962173 : Rat) / 766411188750000000)
def q11EdgeS002G024082P03AtanReduced : Rat := ((766411188750000000 : Rat) / 7401660959737962173)
def q11EdgeS002G024082P03AtanRatio : Rat := ((766411188750000000 : Rat) / 7401660959737962173)
def q11EdgeS002G024082P03AtanDown : Rat := ((56924926599 : Rat) / 549755813888)
def q11EdgeS002G024082P03AtanUp : Rat := ((113849853199 : Rat) / 1099511627776)
def q11EdgeS002G024082P03AtanIndex : Nat := 0
theorem q11EdgeS002G024082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G024082P03AtanArgument = q11EdgeS002G024082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G024082P03AtanArgument = N3.frac (7401660959737962173) (766411188750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (766411188750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 766411188749999999 rfl
  have hInt5 : (0 : Int) * 766411188750000000 ≤ (7401660959737962173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7401660959737962173 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G024082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G024082P03AtanMagnitude = N3.frac (7401660959737962173) (766411188750000000) := rfl
  have hInt8 : (766411188750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (766411188750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7401660959737962173 : Int) * 766411188750000000 = (7401660959737962173 : Int) * 766411188750000000 := rfl
  have hBridge11 : q11EdgeS002G024082P03AtanArgument = q11EdgeS002G024082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G024082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G024082P03AtanMagnitude = q11EdgeS002G024082P03AtanReduced := by
  have hBridge1 : q11EdgeS002G024082P03AtanMagnitude = N3.frac (7401660959737962173) (766411188750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (766411188750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 766411188749999999 rfl
  have hInt5 : (1 : Int) * 766411188750000000 < (7401660959737962173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6635249770987962172 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G024082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (766411188750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7401660959737962173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7401660959737962173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 766411188750000000 * (7401660959737962173 : Int) = (766411188750000000 : Int) * 1 * (7401660959737962173 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G024082P03AtanMagnitude) = N3.frac (766411188750000000) (7401660959737962173) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G024082P03AtanReduced = N3.frac (766411188750000000) (7401660959737962173) := rfl
  have hInt14 : (7401660959737962173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7401660959737962173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (766411188750000000 : Int) * 7401660959737962173 = (766411188750000000 : Int) * 7401660959737962173 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G024082P03AtanMagnitude) = q11EdgeS002G024082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G024082P03AtanIndex_exact : atIdx q11EdgeS002G024082P03AtanReduced = q11EdgeS002G024082P03AtanIndex := by
  have hBridge1 : q11EdgeS002G024082P03AtanReduced = N3.frac (766411188750000000) (7401660959737962173) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (7401660959737962173 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7401660959737962172 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (766411188750000000 : Int) * 8 < (1 : Int) * 7401660959737962173 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1270371449737962172 rfl
  have hBridge13 : q11EdgeS002G024082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G024082P03AtanIndex]
theorem q11EdgeS002G024082P03AtanRatio_exact : (q11EdgeS002G024082P03AtanReduced - (q11EdgeS002G024082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G024082P03AtanReduced * ((q11EdgeS002G024082P03AtanIndex : Rat) / 4)) = q11EdgeS002G024082P03AtanRatio := by
  have hBridge1 : q11EdgeS002G024082P03AtanReduced = N3.frac (766411188750000000) (7401660959737962173) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G024082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G024082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G024082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G024082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7401660959737962173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7401660959737962173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((766411188750000000 : Int) * 1 - (0 : Int) * 7401660959737962173) * (7401660959737962173 : Int) = (766411188750000000 : Int) * 7401660959737962173 * 1 := rfl
  have hBridge16 : (q11EdgeS002G024082P03AtanReduced - ((q11EdgeS002G024082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (766411188750000000) (7401660959737962173) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7401660959737962173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (766411188750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 7401660959737962173 * 1 := rfl
  have hBridge22 : (q11EdgeS002G024082P03AtanReduced * ((q11EdgeS002G024082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G024082P03AtanReduced * ((q11EdgeS002G024082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7401660959737962173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7401660959737962173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (766411188750000000 : Int) * 1 * (7401660959737962173 : Int) = (766411188750000000 : Int) * 7401660959737962173 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G024082P03AtanReduced - ((q11EdgeS002G024082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G024082P03AtanReduced * ((q11EdgeS002G024082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (766411188750000000) (7401660959737962173) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G024082P03AtanRatio = N3.frac (766411188750000000) (7401660959737962173) := rfl
  have hInt35 : (7401660959737962173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7401660959737962173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (766411188750000000 : Int) * 7401660959737962173 = (766411188750000000 : Int) * 7401660959737962173 := rfl
  have hBridge38 : ((q11EdgeS002G024082P03AtanReduced - ((q11EdgeS002G024082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G024082P03AtanReduced * ((q11EdgeS002G024082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G024082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G024082P03AtanDown_exact : rdn q11EdgeS002G024082P03AtanRatio = q11EdgeS002G024082P03AtanDown := by
  have hBridge1 : q11EdgeS002G024082P03AtanRatio = N3.frac (766411188750000000) (7401660959737962173) := rfl
  have hInt2 : 0 < (7401660959737962173 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (113849853198 : Int) * 7401660959737962173 ≤ (766411188750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 716896776272920746 rfl
  have hInt4 : (766411188750000000 : Int) * 1099511627776 < ((113849853198 : Int)+1) * 7401660959737962173 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6684764183465041426 rfl
  have hBridge5 : (rdn q11EdgeS002G024082P03AtanRatio) = N3.frac (113849853198) 1099511627776 := root129_rdn_cert (113849853198 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G024082P03AtanDown = N3.frac (56924926599) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (113849853198 : Int) * 549755813888 = (56924926599 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G024082P03AtanRatio) = q11EdgeS002G024082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G024082P03AtanUp_exact : rup q11EdgeS002G024082P03AtanRatio = q11EdgeS002G024082P03AtanUp := by
  have hBridge1 : q11EdgeS002G024082P03AtanRatio = N3.frac (766411188750000000) (7401660959737962173) := rfl
  have hInt2 : 0 < (7401660959737962173 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((113849853199 : Int)-1) * 7401660959737962173 < (766411188750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 716896776272920745 rfl
  have hInt4 : (766411188750000000 : Int) * 1099511627776 ≤ (113849853199 : Int) * 7401660959737962173 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6684764183465041427 rfl
  have hBridge5 : (rup q11EdgeS002G024082P03AtanRatio) = N3.frac (113849853199) 1099511627776 := root129_rup_cert (113849853199 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G024082P03AtanUp = N3.frac (113849853199) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (113849853199 : Int) * 1099511627776 = (113849853199 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G024082P03AtanRatio) = q11EdgeS002G024082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G024082P03AtanH0 : Rat := ((967417795337256804036417568249760691859321396030542730922789209123583017737501613812610197793397357917706702018863211533 : Rat) / (385 * 2 ^ 390))
def q11EdgeS002G024082P03AtanH1 : Rat := ((3191816181329397374586608510548902710270942893848588032871236053809759452375948817053575643521321 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS002G024082P03AtanH2 : Rat := ((2109592721108424340827575614509645217361982165320077562965664778576416813 : Rat) / (385 * 2 ^ 234))
def q11EdgeS002G024082P03AtanH3 : Rat := ((996476866696966658123007333215630715937430850471 : Rat) / (77 * 2 ^ 156))
def q11EdgeS002G024082P03AtanH4 : Rat := ((3295381978525516391080775 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G024082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G024082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G024082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G024082P03AtanP1 : Rat := ((3240447268301537706801 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G024082P03AtanP2 : Rat := ((10500498498642897900495495927958805841653601 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G024082P03AtanP3 : Rat := ((34026311675731776446811688469579826529874783777098697571343840401 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G024082P03AtanP4 : Rat := ((110260468720001752881453934605054630475646577612420019329241441122755324194394076267201 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G024082P03AtanP5 : Rat := ((357293234665376825968551250583373849759085283854669331394940618803178901277190684551626020954178487670934001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G024082P03AtanP6 : Rat := ((1157789886254040612536812640565962207519621630359893426771045097167964809006392731530437193625975120811933121619898958163359840801 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G024082P03AtanH6_exact : hsum (-q11EdgeS002G024082P03AtanDown ^ 2) 6 0 = q11EdgeS002G024082P03AtanH6 := by
  have hBridge1 : q11EdgeS002G024082P03AtanDown = N3.frac (56924926599) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56924926599 : Int) * (56924926599 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3240447268301537706801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G024082P03AtanDown * q11EdgeS002G024082P03AtanDown) = N3.frac (3240447268301537706801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P03AtanDown ^ 2) = (q11EdgeS002G024082P03AtanDown * q11EdgeS002G024082P03AtanDown) := pow_two q11EdgeS002G024082P03AtanDown
  have hBridge8 : (q11EdgeS002G024082P03AtanDown ^ 2) = N3.frac (3240447268301537706801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P03AtanDown ^ 2)) = N3.frac (-3240447268301537706801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3240447268301537706801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G024082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G024082P03AtanH5_exact : hsum (-q11EdgeS002G024082P03AtanDown ^ 2) 5 1 = q11EdgeS002G024082P03AtanH5 := by
  have hBridge1 : q11EdgeS002G024082P03AtanDown = N3.frac (56924926599) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56924926599 : Int) * (56924926599 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3240447268301537706801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G024082P03AtanDown * q11EdgeS002G024082P03AtanDown) = N3.frac (3240447268301537706801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P03AtanDown ^ 2) = (q11EdgeS002G024082P03AtanDown * q11EdgeS002G024082P03AtanDown) := pow_two q11EdgeS002G024082P03AtanDown
  have hBridge8 : (q11EdgeS002G024082P03AtanDown ^ 2) = N3.frac (3240447268301537706801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P03AtanDown ^ 2)) = N3.frac (-3240447268301537706801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3240447268301537706801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3240447268301537706801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G024082P03AtanDown ^ 2)) * q11EdgeS002G024082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G024082P03AtanDown ^ 2)) * q11EdgeS002G024082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G024082P03AtanDown ^ 2)) * q11EdgeS002G024082P03AtanH6)) = q11EdgeS002G024082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082P03AtanDown ^ 2) 5 0 q11EdgeS002G024082P03AtanH6 q11EdgeS002G024082P03AtanH5 q11EdgeS002G024082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_26808810183dc6fc : q11EdgeS002G024082P03AtanH4 = N3.frac (3295381978525516391080775) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G024082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P03AtanH4_exact : hsum (-q11EdgeS002G024082P03AtanDown ^ 2) 4 2 = q11EdgeS002G024082P03AtanH4 := by
  have hBridge1 : q11EdgeS002G024082P03AtanDown = N3.frac (56924926599) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56924926599 : Int) * (56924926599 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3240447268301537706801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G024082P03AtanDown * q11EdgeS002G024082P03AtanDown) = N3.frac (3240447268301537706801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P03AtanDown ^ 2) = (q11EdgeS002G024082P03AtanDown * q11EdgeS002G024082P03AtanDown) := pow_two q11EdgeS002G024082P03AtanDown
  have hBridge8 : (q11EdgeS002G024082P03AtanDown ^ 2) = N3.frac (3240447268301537706801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P03AtanDown ^ 2)) = N3.frac (-3240447268301537706801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3240447268301537706801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P03AtanH4 = N3.frac (3295381978525516391080775) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_26808810183dc6fc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3240447268301537706801 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3240447268301537706801 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G024082P03AtanDown ^ 2)) * q11EdgeS002G024082P03AtanH5) = N3.frac (-3240447268301537706801) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3240447268301537706801 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3295381978525516391080775 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G024082P03AtanDown ^ 2)) * q11EdgeS002G024082P03AtanH5)) = N3.frac (3295381978525516391080775) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3295381978525516391080775 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3295381978525516391080775 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G024082P03AtanDown ^ 2)) * q11EdgeS002G024082P03AtanH5)) = q11EdgeS002G024082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082P03AtanDown ^ 2) 4 1 q11EdgeS002G024082P03AtanH5 q11EdgeS002G024082P03AtanH4 q11EdgeS002G024082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cbacfe341a703ea5 : q11EdgeS002G024082P03AtanH3 = N3.frac (996476866696966658123007333215630715937430850471) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G024082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P03AtanH3_exact : hsum (-q11EdgeS002G024082P03AtanDown ^ 2) 3 3 = q11EdgeS002G024082P03AtanH3 := by
  have hBridge1 : q11EdgeS002G024082P03AtanDown = N3.frac (56924926599) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56924926599 : Int) * (56924926599 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3240447268301537706801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G024082P03AtanDown * q11EdgeS002G024082P03AtanDown) = N3.frac (3240447268301537706801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P03AtanDown ^ 2) = (q11EdgeS002G024082P03AtanDown * q11EdgeS002G024082P03AtanDown) := pow_two q11EdgeS002G024082P03AtanDown
  have hBridge8 : (q11EdgeS002G024082P03AtanDown ^ 2) = N3.frac (3240447268301537706801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P03AtanDown ^ 2)) = N3.frac (-3240447268301537706801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3240447268301537706801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P03AtanH3 = N3.frac (996476866696966658123007333215630715937430850471) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cbacfe341a703ea5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082P03AtanH4 = N3.frac (3295381978525516391080775) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_26808810183dc6fc
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3240447268301537706801 : Int) * (3295381978525516391080775 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-1186501281147014020289427039544837153717538975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082P03AtanDown ^ 2)) * q11EdgeS002G024082P03AtanH4) = N3.frac (-1186501281147014020289427039544837153717538975) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-1186501281147014020289427039544837153717538975 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (996476866696966658123007333215630715937430850471 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G024082P03AtanDown ^ 2)) * q11EdgeS002G024082P03AtanH4)) = N3.frac (996476866696966658123007333215630715937430850471) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (996476866696966658123007333215630715937430850471 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (996476866696966658123007333215630715937430850471 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G024082P03AtanDown ^ 2)) * q11EdgeS002G024082P03AtanH4)) = q11EdgeS002G024082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082P03AtanDown ^ 2) 3 2 q11EdgeS002G024082P03AtanH4 q11EdgeS002G024082P03AtanH3 q11EdgeS002G024082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b9294940c634e71a : q11EdgeS002G024082P03AtanH2 = N3.frac (2109592721108424340827575614509645217361982165320077562965664778576416813) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G024082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P03AtanH2_exact : hsum (-q11EdgeS002G024082P03AtanDown ^ 2) 2 4 = q11EdgeS002G024082P03AtanH2 := by
  have hBridge1 : q11EdgeS002G024082P03AtanDown = N3.frac (56924926599) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56924926599 : Int) * (56924926599 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3240447268301537706801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G024082P03AtanDown * q11EdgeS002G024082P03AtanDown) = N3.frac (3240447268301537706801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P03AtanDown ^ 2) = (q11EdgeS002G024082P03AtanDown * q11EdgeS002G024082P03AtanDown) := pow_two q11EdgeS002G024082P03AtanDown
  have hBridge8 : (q11EdgeS002G024082P03AtanDown ^ 2) = N3.frac (3240447268301537706801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P03AtanDown ^ 2)) = N3.frac (-3240447268301537706801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3240447268301537706801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P03AtanH2 = N3.frac (2109592721108424340827575614509645217361982165320077562965664778576416813) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b9294940c634e71a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082P03AtanH3 = N3.frac (996476866696966658123007333215630715937430850471) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cbacfe341a703ea5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3240447268301537706801 : Int) * (996476866696966658123007333215630715937430850471 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-3229030740613861140465838214335724398591879621680299204878536470753271 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082P03AtanDown ^ 2)) * q11EdgeS002G024082P03AtanH3) = N3.frac (-3229030740613861140465838214335724398591879621680299204878536470753271) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-3229030740613861140465838214335724398591879621680299204878536470753271 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2109592721108424340827575614509645217361982165320077562965664778576416813 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G024082P03AtanDown ^ 2)) * q11EdgeS002G024082P03AtanH3)) = N3.frac (2109592721108424340827575614509645217361982165320077562965664778576416813) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2109592721108424340827575614509645217361982165320077562965664778576416813 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2109592721108424340827575614509645217361982165320077562965664778576416813 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G024082P03AtanDown ^ 2)) * q11EdgeS002G024082P03AtanH3)) = q11EdgeS002G024082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082P03AtanDown ^ 2) 2 3 q11EdgeS002G024082P03AtanH3 q11EdgeS002G024082P03AtanH2 q11EdgeS002G024082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f51ddbf118e2631c : q11EdgeS002G024082P03AtanH1 = N3.frac (3191816181329397374586608510548902710270942893848588032871236053809759452375948817053575643521321) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G024082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P03AtanH1_exact : hsum (-q11EdgeS002G024082P03AtanDown ^ 2) 1 5 = q11EdgeS002G024082P03AtanH1 := by
  have hBridge1 : q11EdgeS002G024082P03AtanDown = N3.frac (56924926599) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56924926599 : Int) * (56924926599 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3240447268301537706801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G024082P03AtanDown * q11EdgeS002G024082P03AtanDown) = N3.frac (3240447268301537706801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P03AtanDown ^ 2) = (q11EdgeS002G024082P03AtanDown * q11EdgeS002G024082P03AtanDown) := pow_two q11EdgeS002G024082P03AtanDown
  have hBridge8 : (q11EdgeS002G024082P03AtanDown ^ 2) = N3.frac (3240447268301537706801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P03AtanDown ^ 2)) = N3.frac (-3240447268301537706801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3240447268301537706801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P03AtanH1 = N3.frac (3191816181329397374586608510548902710270942893848588032871236053809759452375948817053575643521321) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f51ddbf118e2631c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082P03AtanH2 = N3.frac (2109592721108424340827575614509645217361982165320077562965664778576416813) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b9294940c634e71a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3240447268301537706801 : Int) * (2109592721108424340827575614509645217361982165320077562965664778576416813 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-6836023970344601338426534081716758193593568075615598977310663068041894032947545043131560845213 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082P03AtanDown ^ 2)) * q11EdgeS002G024082P03AtanH2) = N3.frac (-6836023970344601338426534081716758193593568075615598977310663068041894032947545043131560845213) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-6836023970344601338426534081716758193593568075615598977310663068041894032947545043131560845213 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3191816181329397374586608510548902710270942893848588032871236053809759452375948817053575643521321 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G024082P03AtanDown ^ 2)) * q11EdgeS002G024082P03AtanH2)) = N3.frac (3191816181329397374586608510548902710270942893848588032871236053809759452375948817053575643521321) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3191816181329397374586608510548902710270942893848588032871236053809759452375948817053575643521321 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3191816181329397374586608510548902710270942893848588032871236053809759452375948817053575643521321 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G024082P03AtanDown ^ 2)) * q11EdgeS002G024082P03AtanH2)) = q11EdgeS002G024082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082P03AtanDown ^ 2) 1 4 q11EdgeS002G024082P03AtanH2 q11EdgeS002G024082P03AtanH1 q11EdgeS002G024082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d167d96d5dd2c33f : q11EdgeS002G024082P03AtanH0 = N3.frac (967417795337256804036417568249760691859321396030542730922789209123583017737501613812610197793397357917706702018863211533) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G024082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P03AtanH0_exact : hsum (-q11EdgeS002G024082P03AtanDown ^ 2) 0 6 = q11EdgeS002G024082P03AtanH0 := by
  have hBridge1 : q11EdgeS002G024082P03AtanDown = N3.frac (56924926599) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56924926599 : Int) * (56924926599 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3240447268301537706801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G024082P03AtanDown * q11EdgeS002G024082P03AtanDown) = N3.frac (3240447268301537706801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G024082P03AtanDown ^ 2) = (q11EdgeS002G024082P03AtanDown * q11EdgeS002G024082P03AtanDown) := pow_two q11EdgeS002G024082P03AtanDown
  have hBridge8 : (q11EdgeS002G024082P03AtanDown ^ 2) = N3.frac (3240447268301537706801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G024082P03AtanDown ^ 2)) = N3.frac (-3240447268301537706801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3240447268301537706801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G024082P03AtanH0 = N3.frac (967417795337256804036417568249760691859321396030542730922789209123583017737501613812610197793397357917706702018863211533) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d167d96d5dd2c33f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G024082P03AtanH1 = N3.frac (3191816181329397374586608510548902710270942893848588032871236053809759452375948817053575643521321) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f51ddbf118e2631c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3240447268301537706801 : Int) * (3191816181329397374586608510548902710270942893848588032871236053809759452375948817053575643521321 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-3447637341903163754137979817777952297843379593725874975456740357031566712189655652637322726966963471768611662296734707 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G024082P03AtanDown ^ 2)) * q11EdgeS002G024082P03AtanH1) = N3.frac (-3447637341903163754137979817777952297843379593725874975456740357031566712189655652637322726966963471768611662296734707) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-3447637341903163754137979817777952297843379593725874975456740357031566712189655652637322726966963471768611662296734707 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (967417795337256804036417568249760691859321396030542730922789209123583017737501613812610197793397357917706702018863211533 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G024082P03AtanDown ^ 2)) * q11EdgeS002G024082P03AtanH1)) = N3.frac (967417795337256804036417568249760691859321396030542730922789209123583017737501613812610197793397357917706702018863211533) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (967417795337256804036417568249760691859321396030542730922789209123583017737501613812610197793397357917706702018863211533 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (967417795337256804036417568249760691859321396030542730922789209123583017737501613812610197793397357917706702018863211533 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G024082P03AtanDown ^ 2)) * q11EdgeS002G024082P03AtanH1)) = q11EdgeS002G024082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G024082P03AtanDown ^ 2) 0 5 q11EdgeS002G024082P03AtanH1 q11EdgeS002G024082P03AtanH0 q11EdgeS002G024082P03AtanH1_exact hBridge33
theorem q11EdgeS002G024082P03AtanP0_exact : (q11EdgeS002G024082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G024082P03AtanP0 := by
  have hBridge1 : q11EdgeS002G024082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G024082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c36b1b87585dd320 : q11EdgeS002G024082P03AtanP1 = N3.frac (3240447268301537706801) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G024082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P03AtanP1_exact : (q11EdgeS002G024082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G024082P03AtanP1 := by
  have hBridge1 : q11EdgeS002G024082P03AtanP1 = N3.frac (3240447268301537706801) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c36b1b87585dd320
  have hBridge2 : q11EdgeS002G024082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G024082P03AtanDown = N3.frac (56924926599) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56924926599 : Int) * (56924926599 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3240447268301537706801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G024082P03AtanDown * q11EdgeS002G024082P03AtanDown) = N3.frac (3240447268301537706801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P03AtanDown ^ 2) = (q11EdgeS002G024082P03AtanDown * q11EdgeS002G024082P03AtanDown) := pow_two q11EdgeS002G024082P03AtanDown
  have hBridge10 : (q11EdgeS002G024082P03AtanDown ^ 2) = N3.frac (3240447268301537706801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3240447268301537706801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3240447268301537706801 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P03AtanP0 * (q11EdgeS002G024082P03AtanDown ^ 2)) = N3.frac (3240447268301537706801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3240447268301537706801 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3240447268301537706801 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082P03AtanP0 * (q11EdgeS002G024082P03AtanDown ^ 2)) = q11EdgeS002G024082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P03AtanDown ^ 2) 0 q11EdgeS002G024082P03AtanP0 q11EdgeS002G024082P03AtanP1 q11EdgeS002G024082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_21c53b35f34836f3 : q11EdgeS002G024082P03AtanP2 = N3.frac (10500498498642897900495495927958805841653601) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G024082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P03AtanP2_exact : (q11EdgeS002G024082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G024082P03AtanP2 := by
  have hBridge1 : q11EdgeS002G024082P03AtanP2 = N3.frac (10500498498642897900495495927958805841653601) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_21c53b35f34836f3
  have hBridge2 : q11EdgeS002G024082P03AtanP1 = N3.frac (3240447268301537706801) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c36b1b87585dd320
  have hBridge3 : q11EdgeS002G024082P03AtanDown = N3.frac (56924926599) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56924926599 : Int) * (56924926599 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3240447268301537706801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G024082P03AtanDown * q11EdgeS002G024082P03AtanDown) = N3.frac (3240447268301537706801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P03AtanDown ^ 2) = (q11EdgeS002G024082P03AtanDown * q11EdgeS002G024082P03AtanDown) := pow_two q11EdgeS002G024082P03AtanDown
  have hBridge10 : (q11EdgeS002G024082P03AtanDown ^ 2) = N3.frac (3240447268301537706801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3240447268301537706801 : Int) * (3240447268301537706801 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (10500498498642897900495495927958805841653601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P03AtanP1 * (q11EdgeS002G024082P03AtanDown ^ 2)) = N3.frac (10500498498642897900495495927958805841653601) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10500498498642897900495495927958805841653601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (10500498498642897900495495927958805841653601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082P03AtanP1 * (q11EdgeS002G024082P03AtanDown ^ 2)) = q11EdgeS002G024082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P03AtanDown ^ 2) 1 q11EdgeS002G024082P03AtanP1 q11EdgeS002G024082P03AtanP2 q11EdgeS002G024082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a0ff868cd1d17f34 : q11EdgeS002G024082P03AtanP3 = N3.frac (34026311675731776446811688469579826529874783777098697571343840401) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G024082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P03AtanP3_exact : (q11EdgeS002G024082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G024082P03AtanP3 := by
  have hBridge1 : q11EdgeS002G024082P03AtanP3 = N3.frac (34026311675731776446811688469579826529874783777098697571343840401) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a0ff868cd1d17f34
  have hBridge2 : q11EdgeS002G024082P03AtanP2 = N3.frac (10500498498642897900495495927958805841653601) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_21c53b35f34836f3
  have hBridge3 : q11EdgeS002G024082P03AtanDown = N3.frac (56924926599) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56924926599 : Int) * (56924926599 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3240447268301537706801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G024082P03AtanDown * q11EdgeS002G024082P03AtanDown) = N3.frac (3240447268301537706801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P03AtanDown ^ 2) = (q11EdgeS002G024082P03AtanDown * q11EdgeS002G024082P03AtanDown) := pow_two q11EdgeS002G024082P03AtanDown
  have hBridge10 : (q11EdgeS002G024082P03AtanDown ^ 2) = N3.frac (3240447268301537706801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10500498498642897900495495927958805841653601 : Int) * (3240447268301537706801 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (34026311675731776446811688469579826529874783777098697571343840401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P03AtanP2 * (q11EdgeS002G024082P03AtanDown ^ 2)) = N3.frac (34026311675731776446811688469579826529874783777098697571343840401) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34026311675731776446811688469579826529874783777098697571343840401 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (34026311675731776446811688469579826529874783777098697571343840401 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082P03AtanP2 * (q11EdgeS002G024082P03AtanDown ^ 2)) = q11EdgeS002G024082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P03AtanDown ^ 2) 2 q11EdgeS002G024082P03AtanP2 q11EdgeS002G024082P03AtanP3 q11EdgeS002G024082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_886ac06bece7c4c6 : q11EdgeS002G024082P03AtanP4 = N3.frac (110260468720001752881453934605054630475646577612420019329241441122755324194394076267201) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G024082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P03AtanP4_exact : (q11EdgeS002G024082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G024082P03AtanP4 := by
  have hBridge1 : q11EdgeS002G024082P03AtanP4 = N3.frac (110260468720001752881453934605054630475646577612420019329241441122755324194394076267201) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_886ac06bece7c4c6
  have hBridge2 : q11EdgeS002G024082P03AtanP3 = N3.frac (34026311675731776446811688469579826529874783777098697571343840401) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a0ff868cd1d17f34
  have hBridge3 : q11EdgeS002G024082P03AtanDown = N3.frac (56924926599) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56924926599 : Int) * (56924926599 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3240447268301537706801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G024082P03AtanDown * q11EdgeS002G024082P03AtanDown) = N3.frac (3240447268301537706801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P03AtanDown ^ 2) = (q11EdgeS002G024082P03AtanDown * q11EdgeS002G024082P03AtanDown) := pow_two q11EdgeS002G024082P03AtanDown
  have hBridge10 : (q11EdgeS002G024082P03AtanDown ^ 2) = N3.frac (3240447268301537706801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34026311675731776446811688469579826529874783777098697571343840401 : Int) * (3240447268301537706801 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (110260468720001752881453934605054630475646577612420019329241441122755324194394076267201 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P03AtanP3 * (q11EdgeS002G024082P03AtanDown ^ 2)) = N3.frac (110260468720001752881453934605054630475646577612420019329241441122755324194394076267201) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (110260468720001752881453934605054630475646577612420019329241441122755324194394076267201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (110260468720001752881453934605054630475646577612420019329241441122755324194394076267201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082P03AtanP3 * (q11EdgeS002G024082P03AtanDown ^ 2)) = q11EdgeS002G024082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P03AtanDown ^ 2) 3 q11EdgeS002G024082P03AtanP3 q11EdgeS002G024082P03AtanP4 q11EdgeS002G024082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_db71e96989fae885 : q11EdgeS002G024082P03AtanP5 = N3.frac (357293234665376825968551250583373849759085283854669331394940618803178901277190684551626020954178487670934001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G024082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P03AtanP5_exact : (q11EdgeS002G024082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G024082P03AtanP5 := by
  have hBridge1 : q11EdgeS002G024082P03AtanP5 = N3.frac (357293234665376825968551250583373849759085283854669331394940618803178901277190684551626020954178487670934001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_db71e96989fae885
  have hBridge2 : q11EdgeS002G024082P03AtanP4 = N3.frac (110260468720001752881453934605054630475646577612420019329241441122755324194394076267201) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_886ac06bece7c4c6
  have hBridge3 : q11EdgeS002G024082P03AtanDown = N3.frac (56924926599) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56924926599 : Int) * (56924926599 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3240447268301537706801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G024082P03AtanDown * q11EdgeS002G024082P03AtanDown) = N3.frac (3240447268301537706801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P03AtanDown ^ 2) = (q11EdgeS002G024082P03AtanDown * q11EdgeS002G024082P03AtanDown) := pow_two q11EdgeS002G024082P03AtanDown
  have hBridge10 : (q11EdgeS002G024082P03AtanDown ^ 2) = N3.frac (3240447268301537706801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (110260468720001752881453934605054630475646577612420019329241441122755324194394076267201 : Int) * (3240447268301537706801 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (357293234665376825968551250583373849759085283854669331394940618803178901277190684551626020954178487670934001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P03AtanP4 * (q11EdgeS002G024082P03AtanDown ^ 2)) = N3.frac (357293234665376825968551250583373849759085283854669331394940618803178901277190684551626020954178487670934001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (357293234665376825968551250583373849759085283854669331394940618803178901277190684551626020954178487670934001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (357293234665376825968551250583373849759085283854669331394940618803178901277190684551626020954178487670934001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082P03AtanP4 * (q11EdgeS002G024082P03AtanDown ^ 2)) = q11EdgeS002G024082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P03AtanDown ^ 2) 4 q11EdgeS002G024082P03AtanP4 q11EdgeS002G024082P03AtanP5 q11EdgeS002G024082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_161f15fe4682a344 : q11EdgeS002G024082P03AtanP6 = N3.frac (1157789886254040612536812640565962207519621630359893426771045097167964809006392731530437193625975120811933121619898958163359840801) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G024082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P03AtanP6_exact : (q11EdgeS002G024082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G024082P03AtanP6 := by
  have hBridge1 : q11EdgeS002G024082P03AtanP6 = N3.frac (1157789886254040612536812640565962207519621630359893426771045097167964809006392731530437193625975120811933121619898958163359840801) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_161f15fe4682a344
  have hBridge2 : q11EdgeS002G024082P03AtanP5 = N3.frac (357293234665376825968551250583373849759085283854669331394940618803178901277190684551626020954178487670934001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_db71e96989fae885
  have hBridge3 : q11EdgeS002G024082P03AtanDown = N3.frac (56924926599) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56924926599 : Int) * (56924926599 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3240447268301537706801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G024082P03AtanDown * q11EdgeS002G024082P03AtanDown) = N3.frac (3240447268301537706801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G024082P03AtanDown ^ 2) = (q11EdgeS002G024082P03AtanDown * q11EdgeS002G024082P03AtanDown) := pow_two q11EdgeS002G024082P03AtanDown
  have hBridge10 : (q11EdgeS002G024082P03AtanDown ^ 2) = N3.frac (3240447268301537706801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (357293234665376825968551250583373849759085283854669331394940618803178901277190684551626020954178487670934001 : Int) * (3240447268301537706801 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1157789886254040612536812640565962207519621630359893426771045097167964809006392731530437193625975120811933121619898958163359840801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G024082P03AtanP5 * (q11EdgeS002G024082P03AtanDown ^ 2)) = N3.frac (1157789886254040612536812640565962207519621630359893426771045097167964809006392731530437193625975120811933121619898958163359840801) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1157789886254040612536812640565962207519621630359893426771045097167964809006392731530437193625975120811933121619898958163359840801 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1157789886254040612536812640565962207519621630359893426771045097167964809006392731530437193625975120811933121619898958163359840801 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G024082P03AtanP5 * (q11EdgeS002G024082P03AtanDown ^ 2)) = q11EdgeS002G024082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G024082P03AtanDown ^ 2) 5 q11EdgeS002G024082P03AtanP5 q11EdgeS002G024082P03AtanP6 q11EdgeS002G024082P03AtanP5_exact hBridge19
def q11EdgeS002G024082P03AtanSeries : QI := ⟨((216371255565977771749646967409041903968635111305176289103045575758536620368524252912436958158399425492095256615300761835826657134058923996335431138769603609 : Rat) / (5005 * 2 ^ 507)), ((216371255567935789689474758994051268746225209074049098820927876002856625675207888081960092045856145652986112466962925722449089533842350317082232420979733479 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS002G024082P03AtanShifted : QI := ⟨((216371255565977771749646967409041903968635111305176289103045575758536620368524252912436958158399425492095256615300761835826657134058923996335431138769603609 : Rat) / (5005 * 2 ^ 507)), ((216371255567935789689474758994051268746225209074049098820927876002856625675207888081960092045856145652986112466962925722449089533842350317082232420979733479 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS002G024082P03AtanPositive : QI := ⟨((58702291090897483747609725555253025915683422343288896570646520178297340236832400687750445015468916361122282505193467944130477036336000080675236884951717646265370469108469 : Rat) / (95462799072265625 * 2 ^ 507)), ((58702291090934829976215246116094057684780108649398343579204081061746992917045499482302459741422975460226075584787135929718706265812563090704143249361696702834058326537483 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS002G024082P03AtanValue : QI := ⟨((1613663264853 : Rat) / 1099511627776), ((1613663264855 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_043a38371f5d2ba7 : q11EdgeS002G024082P03AtanSeries.lo = N3.frac (216371255565977771749646967409041903968635111305176289103045575758536620368524252912436958158399425492095256615300761835826657134058923996335431138769603609) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G024082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_370a9a8de57293b8 : q11EdgeS002G024082P03AtanSeries.hi = N3.frac (216371255567935789689474758994051268746225209074049098820927876002856625675207888081960092045856145652986112466962925722449089533842350317082232420979733479) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G024082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P03AtanSeries_exact : atser q11EdgeS002G024082P03AtanRatio = q11EdgeS002G024082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G024082P03AtanRatio q11EdgeS002G024082P03AtanDown q11EdgeS002G024082P03AtanUp q11EdgeS002G024082P03AtanH0 q11EdgeS002G024082P03AtanP6 q11EdgeS002G024082P03AtanSeries
    q11EdgeS002G024082P03AtanDown_exact q11EdgeS002G024082P03AtanUp_exact q11EdgeS002G024082P03AtanH0_exact q11EdgeS002G024082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P03AtanDown = N3.frac (56924926599) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G024082P03AtanUp = N3.frac (113849853199) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G024082P03AtanH0 = N3.frac (967417795337256804036417568249760691859321396030542730922789209123583017737501613812610197793397357917706702018863211533) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d167d96d5dd2c33f
  have hBridge7 : q11EdgeS002G024082P03AtanP6 = N3.frac (1157789886254040612536812640565962207519621630359893426771045097167964809006392731530437193625975120811933121619898958163359840801) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_161f15fe4682a344
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (56924926599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56924926599 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G024082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (56924926599 : Int) * (967417795337256804036417568249760691859321396030542730922789209123583017737501613812610197793397357917706702018863211533 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (55070186990139748019786396995531700283407327302988854919912783265709224404590194415926880049988016366305985494834153429937435266267 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G024082P03AtanDown * q11EdgeS002G024082P03AtanH0) = N3.frac (55070186990139748019786396995531700283407327302988854919912783265709224404590194415926880049988016366305985494834153429937435266267) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (56924926599 : Int) * (1157789886254040612536812640565962207519621630359893426771045097167964809006392731530437193625975120811933121619898958163359840801 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (65907104292075820935823058749632768480862467160489643272404323734805219526903960364137250181538184412019450231509688171245830788821250365799 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G024082P03AtanDown * q11EdgeS002G024082P03AtanP6) = N3.frac (65907104292075820935823058749632768480862467160489643272404323734805219526903960364137250181538184412019450231509688171245830788821250365799) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (65907104292075820935823058749632768480862467160489643272404323734805219526903960364137250181538184412019450231509688171245830788821250365799 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (65907104292075820935823058749632768480862467160489643272404323734805219526903960364137250181538184412019450231509688171245830788821250365799 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G024082P03AtanDown * q11EdgeS002G024082P03AtanP6) / (13 : Rat)) = N3.frac (65907104292075820935823058749632768480862467160489643272404323734805219526903960364137250181538184412019450231509688171245830788821250365799) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((55070186990139748019786396995531700283407327302988854919912783265709224404590194415926880049988016366305985494834153429937435266267 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (65907104292075820935823058749632768480862467160489643272404323734805219526903960364137250181538184412019450231509688171245830788821250365799 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (216371255565977771749646967409041903968635111305176289103045575758536620368524252912436958158399425492095256615300761835826657134058923996335431138769603609 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G024082P03AtanDown * q11EdgeS002G024082P03AtanH0) - ((q11EdgeS002G024082P03AtanDown * q11EdgeS002G024082P03AtanP6) / (13 : Rat))) = N3.frac (216371255565977771749646967409041903968635111305176289103045575758536620368524252912436958158399425492095256615300761835826657134058923996335431138769603609) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((55070186990139748019786396995531700283407327302988854919912783265709224404590194415926880049988016366305985494834153429937435266267 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (65907104292075820935823058749632768480862467160489643272404323734805219526903960364137250181538184412019450231509688171245830788821250365799 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (216371255566028520219951865791162487723872328536906553202759152783856371697800052931472674207879811174735041017298016812504919593950783286042823501551268839 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G024082P03AtanDown * q11EdgeS002G024082P03AtanH0) + ((q11EdgeS002G024082P03AtanDown * q11EdgeS002G024082P03AtanP6) / (13 : Rat))) = N3.frac (216371255566028520219951865791162487723872328536906553202759152783856371697800052931472674207879811174735041017298016812504919593950783286042823501551268839) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((113849853199 : Int) * 549755813888 - (56924926599 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G024082P03AtanUp - q11EdgeS002G024082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((216371255566028520219951865791162487723872328536906553202759152783856371697800052931472674207879811174735041017298016812504919593950783286042823501551268839 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (216371255567935789689474758994051268746225209074049098820927876002856625675207888081960092045856145652986112466962925722449089533842350317082232420979733479 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G024082P03AtanDown * q11EdgeS002G024082P03AtanH0) + ((q11EdgeS002G024082P03AtanDown * q11EdgeS002G024082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G024082P03AtanUp - q11EdgeS002G024082P03AtanDown)) = N3.frac (216371255567935789689474758994051268746225209074049098820927876002856625675207888081960092045856145652986112466962925722449089533842350317082232420979733479) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G024082P03AtanSeries.lo = N3.frac (216371255565977771749646967409041903968635111305176289103045575758536620368524252912436958158399425492095256615300761835826657134058923996335431138769603609) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_043a38371f5d2ba7
  have hBridge52 : q11EdgeS002G024082P03AtanSeries.hi = N3.frac (216371255567935789689474758994051268746225209074049098820927876002856625675207888081960092045856145652986112466962925722449089533842350317082232420979733479) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_370a9a8de57293b8
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (216371255565977771749646967409041903968635111305176289103045575758536620368524252912436958158399425492095256615300761835826657134058923996335431138769603609 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (216371255565977771749646967409041903968635111305176289103045575758536620368524252912436958158399425492095256615300761835826657134058923996335431138769603609 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G024082P03AtanDown * q11EdgeS002G024082P03AtanH0) - ((q11EdgeS002G024082P03AtanDown * q11EdgeS002G024082P03AtanP6) / (13 : Rat))) = q11EdgeS002G024082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (216371255567935789689474758994051268746225209074049098820927876002856625675207888081960092045856145652986112466962925722449089533842350317082232420979733479 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (216371255567935789689474758994051268746225209074049098820927876002856625675207888081960092045856145652986112466962925722449089533842350317082232420979733479 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G024082P03AtanDown * q11EdgeS002G024082P03AtanH0) + ((q11EdgeS002G024082P03AtanDown * q11EdgeS002G024082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G024082P03AtanUp - q11EdgeS002G024082P03AtanDown)) = q11EdgeS002G024082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0b6555f147e64b29 : q11EdgeS002G024082P03AtanShifted.lo = N3.frac (216371255565977771749646967409041903968635111305176289103045575758536620368524252912436958158399425492095256615300761835826657134058923996335431138769603609) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G024082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_78b7afb50bc28beb : q11EdgeS002G024082P03AtanShifted.hi = N3.frac (216371255567935789689474758994051268746225209074049098820927876002856625675207888081960092045856145652986112466962925722449089533842350317082232420979733479) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G024082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P03AtanShifted_exact : atanS q11EdgeS002G024082P03AtanReduced = q11EdgeS002G024082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G024082P03AtanReduced q11EdgeS002G024082P03AtanRatio q11EdgeS002G024082P03AtanIndex q11EdgeS002G024082P03AtanSeries q11EdgeS002G024082P03AtanShifted
    q11EdgeS002G024082P03AtanIndex_exact q11EdgeS002G024082P03AtanRatio_exact q11EdgeS002G024082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P03AtanSeries.lo = N3.frac (216371255565977771749646967409041903968635111305176289103045575758536620368524252912436958158399425492095256615300761835826657134058923996335431138769603609) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_043a38371f5d2ba7
  have hBridge5 : q11EdgeS002G024082P03AtanSeries.hi = N3.frac (216371255567935789689474758994051268746225209074049098820927876002856625675207888081960092045856145652986112466962925722449089533842350317082232420979733479) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_370a9a8de57293b8
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (216371255565977771749646967409041903968635111305176289103045575758536620368524252912436958158399425492095256615300761835826657134058923996335431138769603609 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (216371255565977771749646967409041903968635111305176289103045575758536620368524252912436958158399425492095256615300761835826657134058923996335431138769603609 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G024082P03AtanSeries.lo) = N3.frac (216371255565977771749646967409041903968635111305176289103045575758536620368524252912436958158399425492095256615300761835826657134058923996335431138769603609) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (216371255567935789689474758994051268746225209074049098820927876002856625675207888081960092045856145652986112466962925722449089533842350317082232420979733479 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (216371255567935789689474758994051268746225209074049098820927876002856625675207888081960092045856145652986112466962925722449089533842350317082232420979733479 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G024082P03AtanSeries.hi) = N3.frac (216371255567935789689474758994051268746225209074049098820927876002856625675207888081960092045856145652986112466962925722449089533842350317082232420979733479) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G024082P03AtanShifted.lo = N3.frac (216371255565977771749646967409041903968635111305176289103045575758536620368524252912436958158399425492095256615300761835826657134058923996335431138769603609) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0b6555f147e64b29
  have hBridge17 : q11EdgeS002G024082P03AtanShifted.hi = N3.frac (216371255567935789689474758994051268746225209074049098820927876002856625675207888081960092045856145652986112466962925722449089533842350317082232420979733479) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_78b7afb50bc28beb
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (216371255565977771749646967409041903968635111305176289103045575758536620368524252912436958158399425492095256615300761835826657134058923996335431138769603609 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (216371255565977771749646967409041903968635111305176289103045575758536620368524252912436958158399425492095256615300761835826657134058923996335431138769603609 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G024082P03AtanSeries.lo) = q11EdgeS002G024082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (216371255567935789689474758994051268746225209074049098820927876002856625675207888081960092045856145652986112466962925722449089533842350317082232420979733479 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (216371255567935789689474758994051268746225209074049098820927876002856625675207888081960092045856145652986112466962925722449089533842350317082232420979733479 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G024082P03AtanSeries.hi) = q11EdgeS002G024082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G024082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_74d641d7cb8b28ac : q11EdgeS002G024082P03AtanPositive.lo = N3.frac (58702291090897483747609725555253025915683422343288896570646520178297340236832400687750445015468916361122282505193467944130477036336000080675236884951717646265370469108469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G024082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ead287be16790bef : q11EdgeS002G024082P03AtanPositive.hi = N3.frac (58702291090934829976215246116094057684780108649398343579204081061746992917045499482302459741422975460226075584787135929718706265812563090704143249361696702834058326537483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G024082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G024082P03AtanPositive_exact : atanP q11EdgeS002G024082P03AtanMagnitude = q11EdgeS002G024082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G024082P03AtanMagnitude q11EdgeS002G024082P03AtanReduced q11EdgeS002G024082P03AtanShifted q11EdgeS002G024082P03AtanPositive
    q11EdgeS002G024082P03AtanReduced_exact q11EdgeS002G024082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P03AtanMagnitude = N3.frac (7401660959737962173) (766411188750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (766411188750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 766411188749999999 rfl
  have hInt7 : (1 : Int) * 766411188750000000 < (7401660959737962173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6635249770987962172 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G024082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G024082P03AtanShifted.lo = N3.frac (216371255565977771749646967409041903968635111305176289103045575758536620368524252912436958158399425492095256615300761835826657134058923996335431138769603609) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0b6555f147e64b29
  have hBridge24 : q11EdgeS002G024082P03AtanShifted.hi = N3.frac (216371255567935789689474758994051268746225209074049098820927876002856625675207888081960092045856145652986112466962925722449089533842350317082232420979733479) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_78b7afb50bc28beb
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (216371255567935789689474758994051268746225209074049098820927876002856625675207888081960092045856145652986112466962925722449089533842350317082232420979733479 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (58702291090897483747609725555253025915683422343288896570646520178297340236832400687750445015468916361122282505193467944130477036336000080675236884951717646265370469108469 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G024082P03AtanShifted.hi) = N3.frac (58702291090897483747609725555253025915683422343288896570646520178297340236832400687750445015468916361122282505193467944130477036336000080675236884951717646265370469108469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (216371255565977771749646967409041903968635111305176289103045575758536620368524252912436958158399425492095256615300761835826657134058923996335431138769603609 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (58702291090934829976215246116094057684780108649398343579204081061746992917045499482302459741422975460226075584787135929718706265812563090704143249361696702834058326537483 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G024082P03AtanShifted.lo) = N3.frac (58702291090934829976215246116094057684780108649398343579204081061746992917045499482302459741422975460226075584787135929718706265812563090704143249361696702834058326537483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G024082P03AtanPositive.lo = N3.frac (58702291090897483747609725555253025915683422343288896570646520178297340236832400687750445015468916361122282505193467944130477036336000080675236884951717646265370469108469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_74d641d7cb8b28ac
  have hBridge46 : q11EdgeS002G024082P03AtanPositive.hi = N3.frac (58702291090934829976215246116094057684780108649398343579204081061746992917045499482302459741422975460226075584787135929718706265812563090704143249361696702834058326537483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ead287be16790bef
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (58702291090897483747609725555253025915683422343288896570646520178297340236832400687750445015468916361122282505193467944130477036336000080675236884951717646265370469108469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (58702291090897483747609725555253025915683422343288896570646520178297340236832400687750445015468916361122282505193467944130477036336000080675236884951717646265370469108469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G024082P03AtanShifted.hi) = q11EdgeS002G024082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (58702291090934829976215246116094057684780108649398343579204081061746992917045499482302459741422975460226075584787135929718706265812563090704143249361696702834058326537483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (58702291090934829976215246116094057684780108649398343579204081061746992917045499482302459741422975460226075584787135929718706265812563090704143249361696702834058326537483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G024082P03AtanShifted.lo) = q11EdgeS002G024082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G024082P03AtanValue_exact : atanI q11EdgeS002G024082P03AtanArgument = q11EdgeS002G024082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G024082P03AtanArgument q11EdgeS002G024082P03AtanMagnitude q11EdgeS002G024082P03AtanPositive q11EdgeS002G024082P03AtanValue
    q11EdgeS002G024082P03AtanMagnitude_exact q11EdgeS002G024082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P03AtanArgument = N3.frac (7401660959737962173) (766411188750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (766411188750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 766411188749999999 rfl
  have hInt7 : (0 : Int) * 766411188750000000 ≤ (7401660959737962173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7401660959737962173 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G024082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G024082P03AtanPositive.lo = N3.frac (58702291090897483747609725555253025915683422343288896570646520178297340236832400687750445015468916361122282505193467944130477036336000080675236884951717646265370469108469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_74d641d7cb8b28ac
  have hBridge10 : q11EdgeS002G024082P03AtanPositive.hi = N3.frac (58702291090934829976215246116094057684780108649398343579204081061746992917045499482302459741422975460226075584787135929718706265812563090704143249361696702834058326537483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ead287be16790bef
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1613663264853 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (58702291090897483747609725555253025915683422343288896570646520178297340236832400687750445015468916361122282505193467944130477036336000080675236884951717646265370469108469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 35332185794349914986401564063957404849408593166959300916845917671204091623072164014298396410099491110726800312707513493577667653209388855670943777142451749133473697234944 rfl
  have hInt13 : (58702291090897483747609725555253025915683422343288896570646520178297340236832400687750445015468916361122282505193467944130477036336000080675236884951717646265370469108469 : Int) * 1099511627776 < ((1613663264853 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4666154031138830275844564921936476392887045115378441444882288621083871392077728923179061627232418817349830190364845284257128169574196086301490989910348250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS002G024082P03AtanPositive.lo) = N3.frac (1613663264853) 1099511627776 := root129_rdn_cert (1613663264853 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1613663264855 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (58702291090934829976215246116094057684780108649398343579204081061746992917045499482302459741422975460226075584787135929718706265812563090704143249361696702834058326537483 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 36396458574211696154314719088890057165159648874959127309069947941861570762911383110891013022883212902567985306247983682940907429138853459200815315996423023354471207927807 rfl
  have hInt17 : (58702291090934829976215246116094057684780108649398343579204081061746992917045499482302459741422975460226075584787135929718706265812563090704143249361696702834058326537483 : Int) * 1099511627776 ≤ (1613663264855 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3601881251277049107931409897003824077135989407378615052658258350426392252238509826586445014448697025508645196824375094893888393644731482771619451056376976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS002G024082P03AtanPositive.hi) = N3.frac (1613663264855) 1099511627776 := root129_rup_cert (1613663264855 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G024082P03AtanValue.lo = N3.frac (1613663264853) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G024082P03AtanValue.hi = N3.frac (1613663264855) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1613663264853 : Int) * 1099511627776 = (1613663264853 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G024082P03AtanPositive.lo) = q11EdgeS002G024082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1613663264855 : Int) * 1099511627776 = (1613663264855 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G024082P03AtanPositive.hi) = q11EdgeS002G024082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G024082P03 : EV := ⟨⟨((-4162465131 : Rat) / 8589934592), ((-532795536761 : Rat) / 1099511627776)⟩, ⟨((1261116563793 : Rat) / 2199023255552), ((157639570475 : Rat) / 274877906944)⟩, ⟨((1613663264853 : Rat) / 1099511627776), ((1613663264855 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G024082P03AtU_exact : edge q11EdgeS002G024082P03U q11EdgeS002G024082Y = q11EdgeS002G024082P03 := by
  refine q11Edge082_exact q11EdgeS002G024082P03U q11EdgeS002G024082Y q11EdgeS002G024082P03LogArgument q11EdgeS002G024082P03AtanArgument q11EdgeS002G024082P03LogValue q11EdgeS002G024082P03AtanValue q11EdgeS002G024082P03
    q11EdgeS002G024082P03LogArgument_exact q11EdgeS002G024082P03AtanArgument_exact q11EdgeS002G024082P03LogValue_exact q11EdgeS002G024082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G024082P03U = N3.frac (22204982879213886519) (12580646440642561250) := rfl
  have hBridge5 : q11EdgeS002G024082Y = N3.frac (1839386853000000) (10064517152514049) := rfl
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
  have hInt17 : 0 < (12580646440642561250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12580646440642561249 rfl
  have hInt18 : (0 : Int) * 12580646440642561250 ≤ (22204982879213886519 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22204982879213886519 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G024082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10064517152514049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10064517152514048 rfl
  have hInt22 : (0 : Int) * 10064517152514049 ≤ (1839386853000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1839386853000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G024082P03LogValue.lo = N3.frac (1261116563793) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G024082P03LogValue.hi = N3.frac (157639570475) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1261116563793 : Int) * (2199023255552 : Int) = (1261116563793 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P03LogValue.lo) = N3.frac (1261116563793) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (157639570475 : Int) * (274877906944 : Int) = (157639570475 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P03LogValue.hi) = N3.frac (157639570475) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G024082P03AtanValue.lo = N3.frac (1613663264853) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G024082P03AtanValue.hi = N3.frac (1613663264855) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1261116563793 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-937906691759 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P03LogValue.lo) - (1 : Rat)) = N3.frac (-937906691759) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (12580646440642561250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (27665134092850486166746562560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (22204982879213886519 : Int) * (-937906691759 : Int) * (27665134092850486166746562560000 : Int) = (-20826202032808730991608138496921 : Int) * 12580646440642561250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G024082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P03LogValue.lo) - (1 : Rat))) = N3.frac (-20826202032808730991608138496921) (27665134092850486166746562560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (172907088080315538542166016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1839386853000000 : Int) * (1613663264853 : Int) * (172907088080315538542166016 : Int) = (46377359289682268400140625 : Int) * 10064517152514049 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G024082Y * q11EdgeS002G024082P03AtanValue.lo) = N3.frac (46377359289682268400140625) (172907088080315538542166016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (27665134092850486166746562560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (172907088080315538542166016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (27665134092850486166746562560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-20826202032808730991608138496921 : Int) * 172907088080315538542166016 + (46377359289682268400140625 : Int) * 27665134092850486166746562560000) * (27665134092850486166746562560000 : Int) = (-13405824546459568047585638496921 : Int) * 27665134092850486166746562560000 * 172907088080315538542166016 := rfl
  have hBridge57 : ((q11EdgeS002G024082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082P03AtanValue.lo)) = N3.frac (-13405824546459568047585638496921) (27665134092850486166746562560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((157639570475 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-117238336469 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P03LogValue.hi) - (1 : Rat)) = N3.frac (-117238336469) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (12580646440642561250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3458141761606310770843320320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (22204982879213886519 : Int) * (-117238336469 : Int) * (3458141761606310770843320320000 : Int) = (-2603275254081662013931705161411 : Int) * 12580646440642561250 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS002G024082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P03LogValue.hi) - (1 : Rat))) = N3.frac (-2603275254081662013931705161411) (3458141761606310770843320320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10064517152514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (172907088080315538542166016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1839386853000000 : Int) * (1613663264855 : Int) * (172907088080315538542166016 : Int) = (46377359289739749239296875 : Int) * 10064517152514049 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G024082Y * q11EdgeS002G024082P03AtanValue.hi) = N3.frac (46377359289739749239296875) (172907088080315538542166016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3458141761606310770843320320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (172907088080315538542166016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3458141761606310770843320320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2603275254081662013931705161411 : Int) * 172907088080315538542166016 + (46377359289739749239296875 : Int) * 3458141761606310770843320320000) * (3458141761606310770843320320000 : Int) = (-1675728068286867029145767661411 : Int) * 3458141761606310770843320320000 * 172907088080315538542166016 := rfl
  have hBridge77 : ((q11EdgeS002G024082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082P03AtanValue.hi)) = N3.frac (-1675728068286867029145767661411) (3458141761606310770843320320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (27665134092850486166746562560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-532795536768 : Int) * 27665134092850486166746562560000 ≤ (-13405824546459568047585638496921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1754926610769940864193532002304 rfl
  have hInt80 : (-13405824546459568047585638496921 : Int) * 1099511627776 < ((-532795536768 : Int)+1) * 27665134092850486166746562560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25910207482080545302553030557695 rfl
  have hBridge81 : (rdn ((q11EdgeS002G024082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082P03AtanValue.lo))) = N3.frac (-532795536768) 1099511627776 := root129_rdn_cert (-532795536768 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3458141761606310770843320320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-532795536761 : Int)-1) * 3458141761606310770843320320000 < (-1675728068286867029145767661411 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2097339538720593117592172888063 rfl
  have hInt84 : (-1675728068286867029145767661411 : Int) * 1099511627776 ≤ (-532795536761 : Int) * 3458141761606310770843320320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1360802222885717653251147431936 rfl
  have hBridge85 : (rup ((q11EdgeS002G024082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082P03AtanValue.hi))) = N3.frac (-532795536761) 1099511627776 := root129_rup_cert (-532795536761 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G024082P03.g.lo = N3.frac (-4162465131) (8589934592) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-532795536768 : Int) * 8589934592 = (-4162465131 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G024082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082P03AtanValue.lo))) = q11EdgeS002G024082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G024082P03.g.hi = N3.frac (-532795536761) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-532795536761 : Int) * 1099511627776 = (-532795536761 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G024082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G024082Y * q11EdgeS002G024082P03AtanValue.hi))) = q11EdgeS002G024082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G024082P03.l.lo = N3.frac (1261116563793) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1261116563793 : Int) * 2199023255552 = (1261116563793 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P03LogValue.lo) = q11EdgeS002G024082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G024082P03.l.hi = N3.frac (157639570475) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (157639570475 : Int) * 274877906944 = (157639570475 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G024082P03LogValue.hi) = q11EdgeS002G024082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G024082P03.a.lo = N3.frac (1613663264853) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1613663264853 : Int) * 1099511627776 = (1613663264853 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G024082P03AtanValue.lo = q11EdgeS002G024082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G024082P03.a.hi = N3.frac (1613663264855) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1613663264855 : Int) * 1099511627776 = (1613663264855 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G024082P03AtanValue.hi = q11EdgeS002G024082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G024082P03_exact : edge (q11EdgeS002G024082X - pinnedEdge 3) q11EdgeS002G024082Y = q11EdgeS002G024082P03 := by
  rw [q11EdgeS002G024082P03U_exact]
  exact q11EdgeS002G024082P03AtU_exact

end Li2Lean.P0.Q11Data
end
