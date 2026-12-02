/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G016.Coordinates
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
def q11EdgeS003G016082P03U : Rat := ((34556790551728714191 : Rat) / 19835917438430451250)
def q11EdgeS003G016082P03LogArgument : Rat := ((1225376978585131489537579249104164784481 : Rat) / 393463620624229274756353083278626562500)
def q11EdgeS003G016082P03AtanArgument : Rat := ((34556790551728714191 : Rat) / 5586161951562500000)
theorem q11EdgeS003G016082P03U_exact : q11EdgeS003G016082X - pinnedEdge 3 = q11EdgeS003G016082P03U := by
  have hBridge1 : q11EdgeS003G016082X = N3.frac (187816955802990984889) (79343669753721805000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (79343669753721805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19835917438430451250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187816955802990984889 : Int) * 32 - (20 : Int) * 79343669753721805000) * (19835917438430451250 : Int) = (34556790551728714191 : Int) * 79343669753721805000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G016082X - pinnedEdge 3) = N3.frac (34556790551728714191) (19835917438430451250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G016082P03U = N3.frac (34556790551728714191) (19835917438430451250) := rfl
  have hInt9 : (19835917438430451250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19835917438430451250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34556790551728714191 : Int) * 19835917438430451250 = (34556790551728714191 : Int) * 19835917438430451250 := rfl
  have hBridge12 : (q11EdgeS003G016082X - pinnedEdge 3) = q11EdgeS003G016082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G016082P03LogArgument_exact : q11EdgeS003G016082P03U ^ 2 + q11EdgeS003G016082Y ^ 2 = q11EdgeS003G016082P03LogArgument := by
  have hBridge1 : q11EdgeS003G016082P03U = N3.frac (34556790551728714191) (19835917438430451250) := rfl
  have hInt2 : (19835917438430451250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19835917438430451250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (393463620624229274756353083278626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34556790551728714191 : Int) * (34556790551728714191 : Int) * (393463620624229274756353083278626562500 : Int) = (1194171773236046930941387842854164784481 : Int) * 19835917438430451250 * 19835917438430451250 := rfl
  have hBridge6 : (q11EdgeS003G016082P03U * q11EdgeS003G016082P03U) = N3.frac (1194171773236046930941387842854164784481) (393463620624229274756353083278626562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P03U ^ 2) = (q11EdgeS003G016082P03U * q11EdgeS003G016082P03U) := pow_two q11EdgeS003G016082P03U
  have hBridge8 : (q11EdgeS003G016082P03U ^ 2) = N3.frac (1194171773236046930941387842854164784481) (393463620624229274756353083278626562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082Y = N3.frac (4468929561250000) (15868733950744361) := rfl
  have hInt10 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (251816717199506735844065973298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4468929561250000 : Int) * (4468929561250000 : Int) * (251816717199506735844065973298321 : Int) = (19971331423414117501562500000000 : Int) * 15868733950744361 * 15868733950744361 := rfl
  have hBridge14 : (q11EdgeS003G016082Y * q11EdgeS003G016082Y) = N3.frac (19971331423414117501562500000000) (251816717199506735844065973298321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G016082Y ^ 2) = (q11EdgeS003G016082Y * q11EdgeS003G016082Y) := pow_two q11EdgeS003G016082Y
  have hBridge16 : (q11EdgeS003G016082Y ^ 2) = N3.frac (19971331423414117501562500000000) (251816717199506735844065973298321) := hBridge15.trans hBridge14
  have hInt17 : (393463620624229274756353083278626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (251816717199506735844065973298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (393463620624229274756353083278626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1194171773236046930941387842854164784481 : Int) * 251816717199506735844065973298321 + (19971331423414117501562500000000 : Int) * 393463620624229274756353083278626562500) * (393463620624229274756353083278626562500 : Int) = (1225376978585131489537579249104164784481 : Int) * 393463620624229274756353083278626562500 * 251816717199506735844065973298321 := rfl
  have hBridge21 : ((q11EdgeS003G016082P03U ^ 2) + (q11EdgeS003G016082Y ^ 2)) = N3.frac (1225376978585131489537579249104164784481) (393463620624229274756353083278626562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G016082P03LogArgument = N3.frac (1225376978585131489537579249104164784481) (393463620624229274756353083278626562500) := rfl
  have hInt23 : (393463620624229274756353083278626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (393463620624229274756353083278626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1225376978585131489537579249104164784481 : Int) * 393463620624229274756353083278626562500 = (1225376978585131489537579249104164784481 : Int) * 393463620624229274756353083278626562500 := rfl
  have hBridge26 : ((q11EdgeS003G016082P03U ^ 2) + (q11EdgeS003G016082Y ^ 2)) = q11EdgeS003G016082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G016082P03AtanArgument_exact : q11EdgeS003G016082P03U / q11EdgeS003G016082Y = q11EdgeS003G016082P03AtanArgument := by
  have hBridge1 : q11EdgeS003G016082P03U = N3.frac (34556790551728714191) (19835917438430451250) := rfl
  have hBridge2 : q11EdgeS003G016082Y = N3.frac (4468929561250000) (15868733950744361) := rfl
  have hInt3 : (19835917438430451250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5586161951562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4468929561250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34556790551728714191 : Int) * 15868733950744361 * (5586161951562500000 : Int) = (34556790551728714191 : Int) * 19835917438430451250 * (4468929561250000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G016082P03U / q11EdgeS003G016082Y) = N3.frac (34556790551728714191) (5586161951562500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G016082P03AtanArgument = N3.frac (34556790551728714191) (5586161951562500000) := rfl
  have hInt10 : (5586161951562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5586161951562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34556790551728714191 : Int) * 5586161951562500000 = (34556790551728714191 : Int) * 5586161951562500000 := rfl
  have hBridge13 : (q11EdgeS003G016082P03U / q11EdgeS003G016082Y) = q11EdgeS003G016082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G016082P03LogK : Int := 2
def q11EdgeS003G016082P03LogDown : Rat := ((856061504635 : Rat) / 1099511627776)
def q11EdgeS003G016082P03LogUp : Rat := ((214015376159 : Rat) / 274877906944)
def q11EdgeS003G016082P03LogY : Rat := ((-243450123141 : Rat) / 1955573132411)
theorem q11EdgeS003G016082P03LogK_exact : logRed q11EdgeS003G016082P03LogArgument = q11EdgeS003G016082P03LogK := by
  have hBridge1 : q11EdgeS003G016082P03LogArgument = N3.frac (1225376978585131489537579249104164784481) (393463620624229274756353083278626562500) := rfl
  have hInt2 : (393463620624229274756353083278626562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-113645302466189735154618116738278633579 : Int) * 1225376978585131489537579249104164784481 + (353929385251627295247249144039236079251 : Int) * 393463620624229274756353083278626562500 = 1 := rfl
  have hBridge4 : q11EdgeS003G016082P03LogArgument.num = (1225376978585131489537579249104164784481 : Int) ∧ q11EdgeS003G016082P03LogArgument.den = (393463620624229274756353083278626562500 : Nat) := N3.canonical hInt2 (-113645302466189735154618116738278633579) (353929385251627295247249144039236079251) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 1225376978585131489537579249104164784481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1225376978585131489537579249104164784481 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1225376978585131489537579249104164784481 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 393463620624229274756353083278626562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (393463620624229274756353083278626562500 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 393463620624229274756353083278626562500 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (393463620624229274756353083278626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (786927241248458549512706166557253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1225376978585131489537579249104164784481 : Int) * 1 * (786927241248458549512706166557253125000 : Int) = (1225376978585131489537579249104164784481 : Int) * 393463620624229274756353083278626562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G016082P03LogArgument / pow2z (1 : Int)) = N3.frac (1225376978585131489537579249104164784481) (786927241248458549512706166557253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (786927241248458549512706166557253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 786927241248458549512706166557253124999 rfl
  have hInt41 : (4 : Int) * 786927241248458549512706166557253125000 < (1225376978585131489537579249104164784481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 528421970761560270561913081083481853442 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G016082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (129 : Int) - 128 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G016082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G016082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1225376978585131489537579249104164784481 : Int) - (Nat.log2 393463620624229274756353083278626562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G016082P03LogArgument (1) he hBridge42
theorem q11EdgeS003G016082P03LogDown_exact : rdn (q11EdgeS003G016082P03LogArgument / pow2z q11EdgeS003G016082P03LogK) = q11EdgeS003G016082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G016082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G016082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G016082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P03LogArgument = N3.frac (1225376978585131489537579249104164784481) (393463620624229274756353083278626562500) := rfl
  have hInt10 : (393463620624229274756353083278626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1573854482496917099025412333114506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1225376978585131489537579249104164784481 : Int) * 1 * (1573854482496917099025412333114506250000 : Int) = (1225376978585131489537579249104164784481 : Int) * 393463620624229274756353083278626562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P03LogArgument / pow2z q11EdgeS003G016082P03LogK) = N3.frac (1225376978585131489537579249104164784481) (1573854482496917099025412333114506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1573854482496917099025412333114506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (856061504635 : Int) * 1573854482496917099025412333114506250000 ≤ (1225376978585131489537579249104164784481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 524493911905499717829955845529064594256 rfl
  have hInt18 : (1225376978585131489537579249104164784481 : Int) * 1099511627776 < ((856061504635 : Int)+1) * 1573854482496917099025412333114506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1049360570591417381195456487585441655743 rfl
  have hBridge19 : (rdn (q11EdgeS003G016082P03LogArgument / pow2z q11EdgeS003G016082P03LogK)) = N3.frac (856061504635) 1099511627776 := root129_rdn_cert (856061504635 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G016082P03LogDown = N3.frac (856061504635) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (856061504635 : Int) * 1099511627776 = (856061504635 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G016082P03LogArgument / pow2z q11EdgeS003G016082P03LogK)) = q11EdgeS003G016082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G016082P03LogUp_exact : rup (q11EdgeS003G016082P03LogArgument / pow2z q11EdgeS003G016082P03LogK) = q11EdgeS003G016082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G016082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G016082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G016082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P03LogArgument = N3.frac (1225376978585131489537579249104164784481) (393463620624229274756353083278626562500) := rfl
  have hInt10 : (393463620624229274756353083278626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1573854482496917099025412333114506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1225376978585131489537579249104164784481 : Int) * 1 * (1573854482496917099025412333114506250000 : Int) = (1225376978585131489537579249104164784481 : Int) * 393463620624229274756353083278626562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P03LogArgument / pow2z q11EdgeS003G016082P03LogK) = N3.frac (1225376978585131489537579249104164784481) (1573854482496917099025412333114506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1573854482496917099025412333114506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((856061504636 : Int)-1) * 1573854482496917099025412333114506250000 < (1225376978585131489537579249104164784481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 524493911905499717829955845529064594255 rfl
  have hInt18 : (1225376978585131489537579249104164784481 : Int) * 1099511627776 ≤ (856061504636 : Int) * 1573854482496917099025412333114506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1049360570591417381195456487585441655744 rfl
  have hBridge19 : (rup (q11EdgeS003G016082P03LogArgument / pow2z q11EdgeS003G016082P03LogK)) = N3.frac (856061504636) 1099511627776 := root129_rup_cert (856061504636 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G016082P03LogUp = N3.frac (214015376159) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (856061504636 : Int) * 274877906944 = (214015376159 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G016082P03LogArgument / pow2z q11EdgeS003G016082P03LogK)) = q11EdgeS003G016082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G016082P03LogY_exact : logCoordinate q11EdgeS003G016082P03LogDown = q11EdgeS003G016082P03LogY := by
  have hBridge1 : q11EdgeS003G016082P03LogDown = N3.frac (856061504635) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((856061504635 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-243450123141 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G016082P03LogDown - (1 : Rat)) = N3.frac (-243450123141) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((856061504635 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1955573132411 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G016082P03LogDown + (1 : Rat)) = N3.frac (1955573132411) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1955573132411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1955573132411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-243450123141 : Int) * 1099511627776 * (1955573132411 : Int) = (-243450123141 : Int) * 1099511627776 * (1955573132411 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G016082P03LogDown - (1 : Rat)) / (q11EdgeS003G016082P03LogDown + (1 : Rat))) = N3.frac (-243450123141) (1955573132411) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G016082P03LogDown = ((q11EdgeS003G016082P03LogDown - (1 : Rat)) / (q11EdgeS003G016082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G016082P03LogDown = N3.frac (-243450123141) (1955573132411) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G016082P03LogY = N3.frac (-243450123141) (1955573132411) := rfl
  have hInt23 : (1955573132411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1955573132411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-243450123141 : Int) * 1955573132411 = (-243450123141 : Int) * 1955573132411 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G016082P03LogDown = q11EdgeS003G016082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G016082P03LogH0 : Rat := ((316562965542954372959343848240504057422493836054141575287297215292234301198969976515453575444472234678860469259728350618542252 : Rat) / 314920801570509470183786288534589583071351436761676935626458892362881926835276349889183172368903487433158271582348767320811385)
def q11EdgeS003G016082P03LogH1 : Rat := ((83122343220055434965357157387993151964856744893113608262106461436631946452964894935104055527906901121 : Rat) / 247044095906516297629505654401249485904762365522329990634818161953548767438545542033188182152476203555)
def q11EdgeS003G016082P03LogH2 : Rat := ((4354861205009578799228271002298884382389754618629284743267166901404957427552 : Rat) / 21533027781343967559834496134809774646133379964123548529474214388074418094985)
def q11EdgeS003G016082P03LogH3 : Rat := ((162838898926198028445815262380388127813477283567431 : Rat) / 1126125966453183688641077640454691737585898037762557)
def q11EdgeS003G016082P03LogH4 : Rat := ((42600340700401788498755060 : Rat) / 378602361344569283328619179)
def q11EdgeS003G016082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G016082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G016082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G016082P03LogP1 : Rat := ((59267962457368063705881 : Rat) / 3824266276207770538672921)
def q11EdgeS003G016082P03LogP2 : Rat := ((3512691373847990248653014267110820855273986161 : Rat) / 14625012551340047904429579746164827760855818672241)
def q11EdgeS003G016082P03LogP3 : Rat := ((208190060469543331886743656901092679408465216177793602887032768312841 : Rat) / 55929942289205110545024665285220193886060727179541684492140816592401085961)
def q11EdgeS003G016082P03LogP4 : Rat := ((12339000687906081191382223634862797071594939552277179859392307432150775760315443726419517921 : Rat) / 213890992126853937341563337143938948835292091361324667216292780912163435011727742020076348183962081)
def q11EdgeS003G016082P03LogP5 : Rat := ((731307429532256332312894382869602546017092325774696792695237137474869759703902422747418894805369571970292752593401 : Rat) / 817976107975349273204639710479453462522990744835524508120672447695797212559159350361514733425723343982229276837269525508601)
def q11EdgeS003G016082P03LogP6 : Rat := ((43343101278312109096673090789020500578452977240590146787812386742351262490132599054049804137951105425595016004882060547306260445645491281 : Rat) / 3128158444473814201413231801303494652654723022604526471055306883735294657833400429865829654441988215160596944858555803968760687204414999772111293521)
theorem q11EdgeS003G016082P03LogH6_exact : hsum (q11EdgeS003G016082P03LogY ^ 2) 6 0 = q11EdgeS003G016082P03LogH6 := by
  have hBridge1 : q11EdgeS003G016082P03LogY = N3.frac (-243450123141) (1955573132411) := rfl
  have hInt2 : (1955573132411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1955573132411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3824266276207770538672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-243450123141 : Int) * (-243450123141 : Int) * (3824266276207770538672921 : Int) = (59267962457368063705881 : Int) * 1955573132411 * 1955573132411 := rfl
  have hBridge6 : (q11EdgeS003G016082P03LogY * q11EdgeS003G016082P03LogY) = N3.frac (59267962457368063705881) (3824266276207770538672921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P03LogY ^ 2) = (q11EdgeS003G016082P03LogY * q11EdgeS003G016082P03LogY) := pow_two q11EdgeS003G016082P03LogY
  have hBridge8 : (q11EdgeS003G016082P03LogY ^ 2) = N3.frac (59267962457368063705881) (3824266276207770538672921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G016082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G016082P03LogH5_exact : hsum (q11EdgeS003G016082P03LogY ^ 2) 5 1 = q11EdgeS003G016082P03LogH5 := by
  have hBridge1 : q11EdgeS003G016082P03LogY = N3.frac (-243450123141) (1955573132411) := rfl
  have hInt2 : (1955573132411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1955573132411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3824266276207770538672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-243450123141 : Int) * (-243450123141 : Int) * (3824266276207770538672921 : Int) = (59267962457368063705881 : Int) * 1955573132411 * 1955573132411 := rfl
  have hBridge6 : (q11EdgeS003G016082P03LogY * q11EdgeS003G016082P03LogY) = N3.frac (59267962457368063705881) (3824266276207770538672921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P03LogY ^ 2) = (q11EdgeS003G016082P03LogY * q11EdgeS003G016082P03LogY) := pow_two q11EdgeS003G016082P03LogY
  have hBridge8 : (q11EdgeS003G016082P03LogY ^ 2) = N3.frac (59267962457368063705881) (3824266276207770538672921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3824266276207770538672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (59267962457368063705881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3824266276207770538672921 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G016082P03LogY ^ 2) * q11EdgeS003G016082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G016082P03LogY ^ 2) * q11EdgeS003G016082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G016082P03LogY ^ 2) * q11EdgeS003G016082P03LogH6)) = q11EdgeS003G016082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082P03LogY ^ 2) 5 0 q11EdgeS003G016082P03LogH6 q11EdgeS003G016082P03LogH5 q11EdgeS003G016082P03LogH6_exact hBridge32
theorem q11EdgeS003G016082P03LogH4_exact : hsum (q11EdgeS003G016082P03LogY ^ 2) 4 2 = q11EdgeS003G016082P03LogH4 := by
  have hBridge1 : q11EdgeS003G016082P03LogY = N3.frac (-243450123141) (1955573132411) := rfl
  have hInt2 : (1955573132411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1955573132411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3824266276207770538672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-243450123141 : Int) * (-243450123141 : Int) * (3824266276207770538672921 : Int) = (59267962457368063705881 : Int) * 1955573132411 * 1955573132411 := rfl
  have hBridge6 : (q11EdgeS003G016082P03LogY * q11EdgeS003G016082P03LogY) = N3.frac (59267962457368063705881) (3824266276207770538672921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P03LogY ^ 2) = (q11EdgeS003G016082P03LogY * q11EdgeS003G016082P03LogY) := pow_two q11EdgeS003G016082P03LogY
  have hBridge8 : (q11EdgeS003G016082P03LogY ^ 2) = N3.frac (59267962457368063705881) (3824266276207770538672921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P03LogH4 = N3.frac (42600340700401788498755060) (378602361344569283328619179) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3824266276207770538672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42066929038285475925402131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (59267962457368063705881 : Int) * (1 : Int) * (42066929038285475925402131 : Int) = (59267962457368063705881 : Int) * 3824266276207770538672921 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G016082P03LogY ^ 2) * q11EdgeS003G016082P03LogH5) = N3.frac (59267962457368063705881) (42066929038285475925402131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42066929038285475925402131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (378602361344569283328619179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42066929038285475925402131 + (59267962457368063705881 : Int) * 9) * (378602361344569283328619179 : Int) = (42600340700401788498755060 : Int) * 9 * 42066929038285475925402131 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G016082P03LogY ^ 2) * q11EdgeS003G016082P03LogH5)) = N3.frac (42600340700401788498755060) (378602361344569283328619179) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (378602361344569283328619179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (378602361344569283328619179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42600340700401788498755060 : Int) * 378602361344569283328619179 = (42600340700401788498755060 : Int) * 378602361344569283328619179 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G016082P03LogY ^ 2) * q11EdgeS003G016082P03LogH5)) = q11EdgeS003G016082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082P03LogY ^ 2) 4 1 q11EdgeS003G016082P03LogH5 q11EdgeS003G016082P03LogH4 q11EdgeS003G016082P03LogH5_exact hBridge32
theorem q11EdgeS003G016082P03LogH3_exact : hsum (q11EdgeS003G016082P03LogY ^ 2) 3 3 = q11EdgeS003G016082P03LogH3 := by
  have hBridge1 : q11EdgeS003G016082P03LogY = N3.frac (-243450123141) (1955573132411) := rfl
  have hInt2 : (1955573132411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1955573132411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3824266276207770538672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-243450123141 : Int) * (-243450123141 : Int) * (3824266276207770538672921 : Int) = (59267962457368063705881 : Int) * 1955573132411 * 1955573132411 := rfl
  have hBridge6 : (q11EdgeS003G016082P03LogY * q11EdgeS003G016082P03LogY) = N3.frac (59267962457368063705881) (3824266276207770538672921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P03LogY ^ 2) = (q11EdgeS003G016082P03LogY * q11EdgeS003G016082P03LogY) := pow_two q11EdgeS003G016082P03LogY
  have hBridge8 : (q11EdgeS003G016082P03LogY ^ 2) = N3.frac (59267962457368063705881) (3824266276207770538672921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P03LogH3 = N3.frac (162838898926198028445815262380388127813477283567431) (1126125966453183688641077640454691737585898037762557) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082P03LogH4 = N3.frac (42600340700401788498755060) (378602361344569283328619179) := rfl
  have hInt19 : (3824266276207770538672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (378602361344569283328619179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (160875138064740526948725377207813105369414005394651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (59267962457368063705881 : Int) * (42600340700401788498755060 : Int) * (160875138064740526948725377207813105369414005394651 : Int) = (280537265922500213869983596082146063437611167540 : Int) * 3824266276207770538672921 * 378602361344569283328619179 := rfl
  have hBridge23 : ((q11EdgeS003G016082P03LogY ^ 2) * q11EdgeS003G016082P03LogH4) = N3.frac (280537265922500213869983596082146063437611167540) (160875138064740526948725377207813105369414005394651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (160875138064740526948725377207813105369414005394651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1126125966453183688641077640454691737585898037762557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 160875138064740526948725377207813105369414005394651 + (280537265922500213869983596082146063437611167540 : Int) * 7) * (1126125966453183688641077640454691737585898037762557 : Int) = (162838898926198028445815262380388127813477283567431 : Int) * 7 * 160875138064740526948725377207813105369414005394651 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G016082P03LogY ^ 2) * q11EdgeS003G016082P03LogH4)) = N3.frac (162838898926198028445815262380388127813477283567431) (1126125966453183688641077640454691737585898037762557) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1126125966453183688641077640454691737585898037762557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1126125966453183688641077640454691737585898037762557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (162838898926198028445815262380388127813477283567431 : Int) * 1126125966453183688641077640454691737585898037762557 = (162838898926198028445815262380388127813477283567431 : Int) * 1126125966453183688641077640454691737585898037762557 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G016082P03LogY ^ 2) * q11EdgeS003G016082P03LogH4)) = q11EdgeS003G016082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082P03LogY ^ 2) 3 2 q11EdgeS003G016082P03LogH4 q11EdgeS003G016082P03LogH3 q11EdgeS003G016082P03LogH4_exact hBridge32
theorem q11EdgeS003G016082P03LogH2_exact : hsum (q11EdgeS003G016082P03LogY ^ 2) 2 4 = q11EdgeS003G016082P03LogH2 := by
  have hBridge1 : q11EdgeS003G016082P03LogY = N3.frac (-243450123141) (1955573132411) := rfl
  have hInt2 : (1955573132411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1955573132411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3824266276207770538672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-243450123141 : Int) * (-243450123141 : Int) * (3824266276207770538672921 : Int) = (59267962457368063705881 : Int) * 1955573132411 * 1955573132411 := rfl
  have hBridge6 : (q11EdgeS003G016082P03LogY * q11EdgeS003G016082P03LogY) = N3.frac (59267962457368063705881) (3824266276207770538672921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P03LogY ^ 2) = (q11EdgeS003G016082P03LogY * q11EdgeS003G016082P03LogY) := pow_two q11EdgeS003G016082P03LogY
  have hBridge8 : (q11EdgeS003G016082P03LogY ^ 2) = N3.frac (59267962457368063705881) (3824266276207770538672921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P03LogH2 = N3.frac (4354861205009578799228271002298884382389754618629284743267166901404957427552) (21533027781343967559834496134809774646133379964123548529474214388074418094985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082P03LogH3 = N3.frac (162838898926198028445815262380388127813477283567431) (1126125966453183688641077640454691737585898037762557) := rfl
  have hInt19 : (3824266276207770538672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1126125966453183688641077640454691737585898037762557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4306605556268793511966899226961954929226675992824709705894842877614883618997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (59267962457368063705881 : Int) * (162838898926198028445815262380388127813477283567431 : Int) * (4306605556268793511966899226961954929226675992824709705894842877614883618997 : Int) = (9651129748157057452274355067385890632615725160915007474464804758014761711 : Int) * 3824266276207770538672921 * 1126125966453183688641077640454691737585898037762557 := rfl
  have hBridge23 : ((q11EdgeS003G016082P03LogY ^ 2) * q11EdgeS003G016082P03LogH3) = N3.frac (9651129748157057452274355067385890632615725160915007474464804758014761711) (4306605556268793511966899226961954929226675992824709705894842877614883618997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4306605556268793511966899226961954929226675992824709705894842877614883618997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21533027781343967559834496134809774646133379964123548529474214388074418094985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4306605556268793511966899226961954929226675992824709705894842877614883618997 + (9651129748157057452274355067385890632615725160915007474464804758014761711 : Int) * 5) * (21533027781343967559834496134809774646133379964123548529474214388074418094985 : Int) = (4354861205009578799228271002298884382389754618629284743267166901404957427552 : Int) * 5 * 4306605556268793511966899226961954929226675992824709705894842877614883618997 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G016082P03LogY ^ 2) * q11EdgeS003G016082P03LogH3)) = N3.frac (4354861205009578799228271002298884382389754618629284743267166901404957427552) (21533027781343967559834496134809774646133379964123548529474214388074418094985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21533027781343967559834496134809774646133379964123548529474214388074418094985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21533027781343967559834496134809774646133379964123548529474214388074418094985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4354861205009578799228271002298884382389754618629284743267166901404957427552 : Int) * 21533027781343967559834496134809774646133379964123548529474214388074418094985 = (4354861205009578799228271002298884382389754618629284743267166901404957427552 : Int) * 21533027781343967559834496134809774646133379964123548529474214388074418094985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G016082P03LogY ^ 2) * q11EdgeS003G016082P03LogH3)) = q11EdgeS003G016082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082P03LogY ^ 2) 2 3 q11EdgeS003G016082P03LogH3 q11EdgeS003G016082P03LogH2 q11EdgeS003G016082P03LogH3_exact hBridge32
theorem q11EdgeS003G016082P03LogH1_exact : hsum (q11EdgeS003G016082P03LogY ^ 2) 1 5 = q11EdgeS003G016082P03LogH1 := by
  have hBridge1 : q11EdgeS003G016082P03LogY = N3.frac (-243450123141) (1955573132411) := rfl
  have hInt2 : (1955573132411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1955573132411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3824266276207770538672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-243450123141 : Int) * (-243450123141 : Int) * (3824266276207770538672921 : Int) = (59267962457368063705881 : Int) * 1955573132411 * 1955573132411 := rfl
  have hBridge6 : (q11EdgeS003G016082P03LogY * q11EdgeS003G016082P03LogY) = N3.frac (59267962457368063705881) (3824266276207770538672921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P03LogY ^ 2) = (q11EdgeS003G016082P03LogY * q11EdgeS003G016082P03LogY) := pow_two q11EdgeS003G016082P03LogY
  have hBridge8 : (q11EdgeS003G016082P03LogY ^ 2) = N3.frac (59267962457368063705881) (3824266276207770538672921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P03LogH1 = N3.frac (83122343220055434965357157387993151964856744893113608262106461436631946452964894935104055527906901121) (247044095906516297629505654401249485904762365522329990634818161953548767438545542033188182152476203555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082P03LogH2 = N3.frac (4354861205009578799228271002298884382389754618629284743267166901404957427552) (21533027781343967559834496134809774646133379964123548529474214388074418094985) := rfl
  have hInt19 : (3824266276207770538672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21533027781343967559834496134809774646133379964123548529474214388074418094985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (82348031968838765876501884800416495301587455174109996878272720651182922479515180677729394050825401185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (59267962457368063705881 : Int) * (4354861205009578799228271002298884382389754618629284743267166901404957427552 : Int) * (82348031968838765876501884800416495301587455174109996878272720651182922479515180677729394050825401185 : Int) = (258103750405556362951757529192218887756429906334537127944580261816341324483238085791553825693833312 : Int) * 3824266276207770538672921 * 21533027781343967559834496134809774646133379964123548529474214388074418094985 := rfl
  have hBridge23 : ((q11EdgeS003G016082P03LogY ^ 2) * q11EdgeS003G016082P03LogH2) = N3.frac (258103750405556362951757529192218887756429906334537127944580261816341324483238085791553825693833312) (82348031968838765876501884800416495301587455174109996878272720651182922479515180677729394050825401185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (82348031968838765876501884800416495301587455174109996878272720651182922479515180677729394050825401185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (247044095906516297629505654401249485904762365522329990634818161953548767438545542033188182152476203555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 82348031968838765876501884800416495301587455174109996878272720651182922479515180677729394050825401185 + (258103750405556362951757529192218887756429906334537127944580261816341324483238085791553825693833312 : Int) * 3) * (247044095906516297629505654401249485904762365522329990634818161953548767438545542033188182152476203555 : Int) = (83122343220055434965357157387993151964856744893113608262106461436631946452964894935104055527906901121 : Int) * 3 * 82348031968838765876501884800416495301587455174109996878272720651182922479515180677729394050825401185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G016082P03LogY ^ 2) * q11EdgeS003G016082P03LogH2)) = N3.frac (83122343220055434965357157387993151964856744893113608262106461436631946452964894935104055527906901121) (247044095906516297629505654401249485904762365522329990634818161953548767438545542033188182152476203555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (247044095906516297629505654401249485904762365522329990634818161953548767438545542033188182152476203555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (247044095906516297629505654401249485904762365522329990634818161953548767438545542033188182152476203555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (83122343220055434965357157387993151964856744893113608262106461436631946452964894935104055527906901121 : Int) * 247044095906516297629505654401249485904762365522329990634818161953548767438545542033188182152476203555 = (83122343220055434965357157387993151964856744893113608262106461436631946452964894935104055527906901121 : Int) * 247044095906516297629505654401249485904762365522329990634818161953548767438545542033188182152476203555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G016082P03LogY ^ 2) * q11EdgeS003G016082P03LogH2)) = q11EdgeS003G016082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082P03LogY ^ 2) 1 4 q11EdgeS003G016082P03LogH2 q11EdgeS003G016082P03LogH1 q11EdgeS003G016082P03LogH2_exact hBridge32
theorem q11EdgeS003G016082P03LogH0_exact : hsum (q11EdgeS003G016082P03LogY ^ 2) 0 6 = q11EdgeS003G016082P03LogH0 := by
  have hBridge1 : q11EdgeS003G016082P03LogY = N3.frac (-243450123141) (1955573132411) := rfl
  have hInt2 : (1955573132411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1955573132411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3824266276207770538672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-243450123141 : Int) * (-243450123141 : Int) * (3824266276207770538672921 : Int) = (59267962457368063705881 : Int) * 1955573132411 * 1955573132411 := rfl
  have hBridge6 : (q11EdgeS003G016082P03LogY * q11EdgeS003G016082P03LogY) = N3.frac (59267962457368063705881) (3824266276207770538672921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P03LogY ^ 2) = (q11EdgeS003G016082P03LogY * q11EdgeS003G016082P03LogY) := pow_two q11EdgeS003G016082P03LogY
  have hBridge8 : (q11EdgeS003G016082P03LogY ^ 2) = N3.frac (59267962457368063705881) (3824266276207770538672921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G016082P03LogH0 = N3.frac (316562965542954372959343848240504057422493836054141575287297215292234301198969976515453575444472234678860469259728350618542252) (314920801570509470183786288534589583071351436761676935626458892362881926835276349889183172368903487433158271582348767320811385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G016082P03LogH1 = N3.frac (83122343220055434965357157387993151964856744893113608262106461436631946452964894935104055527906901121) (247044095906516297629505654401249485904762365522329990634818161953548767438545542033188182152476203555) := rfl
  have hInt19 : (3824266276207770538672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (247044095906516297629505654401249485904762365522329990634818161953548767438545542033188182152476203555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (314920801570509470183786288534589583071351436761676935626458892362881926835276349889183172368903487433158271582348767320811385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (59267962457368063705881 : Int) * (83122343220055434965357157387993151964856744893113608262106461436631946452964894935104055527906901121 : Int) * (314920801570509470183786288534589583071351436761676935626458892362881926835276349889183172368903487433158271582348767320811385 : Int) = (1642163972444902775557559705914474351142399292464639660838322929352374363693626626270403075568747245702197677379583297730867 : Int) * 3824266276207770538672921 * 247044095906516297629505654401249485904762365522329990634818161953548767438545542033188182152476203555 := rfl
  have hBridge23 : ((q11EdgeS003G016082P03LogY ^ 2) * q11EdgeS003G016082P03LogH1) = N3.frac (1642163972444902775557559705914474351142399292464639660838322929352374363693626626270403075568747245702197677379583297730867) (314920801570509470183786288534589583071351436761676935626458892362881926835276349889183172368903487433158271582348767320811385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (314920801570509470183786288534589583071351436761676935626458892362881926835276349889183172368903487433158271582348767320811385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (314920801570509470183786288534589583071351436761676935626458892362881926835276349889183172368903487433158271582348767320811385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 314920801570509470183786288534589583071351436761676935626458892362881926835276349889183172368903487433158271582348767320811385 + (1642163972444902775557559705914474351142399292464639660838322929352374363693626626270403075568747245702197677379583297730867 : Int) * 1) * (314920801570509470183786288534589583071351436761676935626458892362881926835276349889183172368903487433158271582348767320811385 : Int) = (316562965542954372959343848240504057422493836054141575287297215292234301198969976515453575444472234678860469259728350618542252 : Int) * 1 * 314920801570509470183786288534589583071351436761676935626458892362881926835276349889183172368903487433158271582348767320811385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G016082P03LogY ^ 2) * q11EdgeS003G016082P03LogH1)) = N3.frac (316562965542954372959343848240504057422493836054141575287297215292234301198969976515453575444472234678860469259728350618542252) (314920801570509470183786288534589583071351436761676935626458892362881926835276349889183172368903487433158271582348767320811385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (314920801570509470183786288534589583071351436761676935626458892362881926835276349889183172368903487433158271582348767320811385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (314920801570509470183786288534589583071351436761676935626458892362881926835276349889183172368903487433158271582348767320811385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (316562965542954372959343848240504057422493836054141575287297215292234301198969976515453575444472234678860469259728350618542252 : Int) * 314920801570509470183786288534589583071351436761676935626458892362881926835276349889183172368903487433158271582348767320811385 = (316562965542954372959343848240504057422493836054141575287297215292234301198969976515453575444472234678860469259728350618542252 : Int) * 314920801570509470183786288534589583071351436761676935626458892362881926835276349889183172368903487433158271582348767320811385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G016082P03LogY ^ 2) * q11EdgeS003G016082P03LogH1)) = q11EdgeS003G016082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G016082P03LogY ^ 2) 0 5 q11EdgeS003G016082P03LogH1 q11EdgeS003G016082P03LogH0 q11EdgeS003G016082P03LogH1_exact hBridge32
theorem q11EdgeS003G016082P03LogP0_exact : (q11EdgeS003G016082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G016082P03LogP0 := by
  have hBridge1 : q11EdgeS003G016082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G016082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G016082P03LogP1_exact : (q11EdgeS003G016082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G016082P03LogP1 := by
  have hBridge1 : q11EdgeS003G016082P03LogP1 = N3.frac (59267962457368063705881) (3824266276207770538672921) := rfl
  have hBridge2 : q11EdgeS003G016082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G016082P03LogY = N3.frac (-243450123141) (1955573132411) := rfl
  have hInt4 : (1955573132411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1955573132411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3824266276207770538672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-243450123141 : Int) * (-243450123141 : Int) * (3824266276207770538672921 : Int) = (59267962457368063705881 : Int) * 1955573132411 * 1955573132411 := rfl
  have hBridge8 : (q11EdgeS003G016082P03LogY * q11EdgeS003G016082P03LogY) = N3.frac (59267962457368063705881) (3824266276207770538672921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P03LogY ^ 2) = (q11EdgeS003G016082P03LogY * q11EdgeS003G016082P03LogY) := pow_two q11EdgeS003G016082P03LogY
  have hBridge10 : (q11EdgeS003G016082P03LogY ^ 2) = N3.frac (59267962457368063705881) (3824266276207770538672921) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3824266276207770538672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3824266276207770538672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (59267962457368063705881 : Int) * (3824266276207770538672921 : Int) = (59267962457368063705881 : Int) * 1 * 3824266276207770538672921 := rfl
  have hBridge15 : (q11EdgeS003G016082P03LogP0 * (q11EdgeS003G016082P03LogY ^ 2)) = N3.frac (59267962457368063705881) (3824266276207770538672921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3824266276207770538672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3824266276207770538672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59267962457368063705881 : Int) * 3824266276207770538672921 = (59267962457368063705881 : Int) * 3824266276207770538672921 := rfl
  have hBridge19 : (q11EdgeS003G016082P03LogP0 * (q11EdgeS003G016082P03LogY ^ 2)) = q11EdgeS003G016082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P03LogY ^ 2) 0 q11EdgeS003G016082P03LogP0 q11EdgeS003G016082P03LogP1 q11EdgeS003G016082P03LogP0_exact hBridge19
theorem q11EdgeS003G016082P03LogP2_exact : (q11EdgeS003G016082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G016082P03LogP2 := by
  have hBridge1 : q11EdgeS003G016082P03LogP2 = N3.frac (3512691373847990248653014267110820855273986161) (14625012551340047904429579746164827760855818672241) := rfl
  have hBridge2 : q11EdgeS003G016082P03LogP1 = N3.frac (59267962457368063705881) (3824266276207770538672921) := rfl
  have hBridge3 : q11EdgeS003G016082P03LogY = N3.frac (-243450123141) (1955573132411) := rfl
  have hInt4 : (1955573132411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1955573132411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3824266276207770538672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-243450123141 : Int) * (-243450123141 : Int) * (3824266276207770538672921 : Int) = (59267962457368063705881 : Int) * 1955573132411 * 1955573132411 := rfl
  have hBridge8 : (q11EdgeS003G016082P03LogY * q11EdgeS003G016082P03LogY) = N3.frac (59267962457368063705881) (3824266276207770538672921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P03LogY ^ 2) = (q11EdgeS003G016082P03LogY * q11EdgeS003G016082P03LogY) := pow_two q11EdgeS003G016082P03LogY
  have hBridge10 : (q11EdgeS003G016082P03LogY ^ 2) = N3.frac (59267962457368063705881) (3824266276207770538672921) := hBridge9.trans hBridge8
  have hInt11 : (3824266276207770538672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3824266276207770538672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14625012551340047904429579746164827760855818672241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59267962457368063705881 : Int) * (59267962457368063705881 : Int) * (14625012551340047904429579746164827760855818672241 : Int) = (3512691373847990248653014267110820855273986161 : Int) * 3824266276207770538672921 * 3824266276207770538672921 := rfl
  have hBridge15 : (q11EdgeS003G016082P03LogP1 * (q11EdgeS003G016082P03LogY ^ 2)) = N3.frac (3512691373847990248653014267110820855273986161) (14625012551340047904429579746164827760855818672241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14625012551340047904429579746164827760855818672241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14625012551340047904429579746164827760855818672241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3512691373847990248653014267110820855273986161 : Int) * 14625012551340047904429579746164827760855818672241 = (3512691373847990248653014267110820855273986161 : Int) * 14625012551340047904429579746164827760855818672241 := rfl
  have hBridge19 : (q11EdgeS003G016082P03LogP1 * (q11EdgeS003G016082P03LogY ^ 2)) = q11EdgeS003G016082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P03LogY ^ 2) 1 q11EdgeS003G016082P03LogP1 q11EdgeS003G016082P03LogP2 q11EdgeS003G016082P03LogP1_exact hBridge19
theorem q11EdgeS003G016082P03LogP3_exact : (q11EdgeS003G016082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G016082P03LogP3 := by
  have hBridge1 : q11EdgeS003G016082P03LogP3 = N3.frac (208190060469543331886743656901092679408465216177793602887032768312841) (55929942289205110545024665285220193886060727179541684492140816592401085961) := rfl
  have hBridge2 : q11EdgeS003G016082P03LogP2 = N3.frac (3512691373847990248653014267110820855273986161) (14625012551340047904429579746164827760855818672241) := rfl
  have hBridge3 : q11EdgeS003G016082P03LogY = N3.frac (-243450123141) (1955573132411) := rfl
  have hInt4 : (1955573132411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1955573132411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3824266276207770538672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-243450123141 : Int) * (-243450123141 : Int) * (3824266276207770538672921 : Int) = (59267962457368063705881 : Int) * 1955573132411 * 1955573132411 := rfl
  have hBridge8 : (q11EdgeS003G016082P03LogY * q11EdgeS003G016082P03LogY) = N3.frac (59267962457368063705881) (3824266276207770538672921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P03LogY ^ 2) = (q11EdgeS003G016082P03LogY * q11EdgeS003G016082P03LogY) := pow_two q11EdgeS003G016082P03LogY
  have hBridge10 : (q11EdgeS003G016082P03LogY ^ 2) = N3.frac (59267962457368063705881) (3824266276207770538672921) := hBridge9.trans hBridge8
  have hInt11 : (14625012551340047904429579746164827760855818672241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3824266276207770538672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (55929942289205110545024665285220193886060727179541684492140816592401085961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3512691373847990248653014267110820855273986161 : Int) * (59267962457368063705881 : Int) * (55929942289205110545024665285220193886060727179541684492140816592401085961 : Int) = (208190060469543331886743656901092679408465216177793602887032768312841 : Int) * 14625012551340047904429579746164827760855818672241 * 3824266276207770538672921 := rfl
  have hBridge15 : (q11EdgeS003G016082P03LogP2 * (q11EdgeS003G016082P03LogY ^ 2)) = N3.frac (208190060469543331886743656901092679408465216177793602887032768312841) (55929942289205110545024665285220193886060727179541684492140816592401085961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (55929942289205110545024665285220193886060727179541684492140816592401085961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (55929942289205110545024665285220193886060727179541684492140816592401085961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (208190060469543331886743656901092679408465216177793602887032768312841 : Int) * 55929942289205110545024665285220193886060727179541684492140816592401085961 = (208190060469543331886743656901092679408465216177793602887032768312841 : Int) * 55929942289205110545024665285220193886060727179541684492140816592401085961 := rfl
  have hBridge19 : (q11EdgeS003G016082P03LogP2 * (q11EdgeS003G016082P03LogY ^ 2)) = q11EdgeS003G016082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P03LogY ^ 2) 2 q11EdgeS003G016082P03LogP2 q11EdgeS003G016082P03LogP3 q11EdgeS003G016082P03LogP2_exact hBridge19
theorem q11EdgeS003G016082P03LogP4_exact : (q11EdgeS003G016082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G016082P03LogP4 := by
  have hBridge1 : q11EdgeS003G016082P03LogP4 = N3.frac (12339000687906081191382223634862797071594939552277179859392307432150775760315443726419517921) (213890992126853937341563337143938948835292091361324667216292780912163435011727742020076348183962081) := rfl
  have hBridge2 : q11EdgeS003G016082P03LogP3 = N3.frac (208190060469543331886743656901092679408465216177793602887032768312841) (55929942289205110545024665285220193886060727179541684492140816592401085961) := rfl
  have hBridge3 : q11EdgeS003G016082P03LogY = N3.frac (-243450123141) (1955573132411) := rfl
  have hInt4 : (1955573132411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1955573132411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3824266276207770538672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-243450123141 : Int) * (-243450123141 : Int) * (3824266276207770538672921 : Int) = (59267962457368063705881 : Int) * 1955573132411 * 1955573132411 := rfl
  have hBridge8 : (q11EdgeS003G016082P03LogY * q11EdgeS003G016082P03LogY) = N3.frac (59267962457368063705881) (3824266276207770538672921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P03LogY ^ 2) = (q11EdgeS003G016082P03LogY * q11EdgeS003G016082P03LogY) := pow_two q11EdgeS003G016082P03LogY
  have hBridge10 : (q11EdgeS003G016082P03LogY ^ 2) = N3.frac (59267962457368063705881) (3824266276207770538672921) := hBridge9.trans hBridge8
  have hInt11 : (55929942289205110545024665285220193886060727179541684492140816592401085961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3824266276207770538672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (213890992126853937341563337143938948835292091361324667216292780912163435011727742020076348183962081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (208190060469543331886743656901092679408465216177793602887032768312841 : Int) * (59267962457368063705881 : Int) * (213890992126853937341563337143938948835292091361324667216292780912163435011727742020076348183962081 : Int) = (12339000687906081191382223634862797071594939552277179859392307432150775760315443726419517921 : Int) * 55929942289205110545024665285220193886060727179541684492140816592401085961 * 3824266276207770538672921 := rfl
  have hBridge15 : (q11EdgeS003G016082P03LogP3 * (q11EdgeS003G016082P03LogY ^ 2)) = N3.frac (12339000687906081191382223634862797071594939552277179859392307432150775760315443726419517921) (213890992126853937341563337143938948835292091361324667216292780912163435011727742020076348183962081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (213890992126853937341563337143938948835292091361324667216292780912163435011727742020076348183962081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (213890992126853937341563337143938948835292091361324667216292780912163435011727742020076348183962081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12339000687906081191382223634862797071594939552277179859392307432150775760315443726419517921 : Int) * 213890992126853937341563337143938948835292091361324667216292780912163435011727742020076348183962081 = (12339000687906081191382223634862797071594939552277179859392307432150775760315443726419517921 : Int) * 213890992126853937341563337143938948835292091361324667216292780912163435011727742020076348183962081 := rfl
  have hBridge19 : (q11EdgeS003G016082P03LogP3 * (q11EdgeS003G016082P03LogY ^ 2)) = q11EdgeS003G016082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P03LogY ^ 2) 3 q11EdgeS003G016082P03LogP3 q11EdgeS003G016082P03LogP4 q11EdgeS003G016082P03LogP3_exact hBridge19
theorem q11EdgeS003G016082P03LogP5_exact : (q11EdgeS003G016082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G016082P03LogP5 := by
  have hBridge1 : q11EdgeS003G016082P03LogP5 = N3.frac (731307429532256332312894382869602546017092325774696792695237137474869759703902422747418894805369571970292752593401) (817976107975349273204639710479453462522990744835524508120672447695797212559159350361514733425723343982229276837269525508601) := rfl
  have hBridge2 : q11EdgeS003G016082P03LogP4 = N3.frac (12339000687906081191382223634862797071594939552277179859392307432150775760315443726419517921) (213890992126853937341563337143938948835292091361324667216292780912163435011727742020076348183962081) := rfl
  have hBridge3 : q11EdgeS003G016082P03LogY = N3.frac (-243450123141) (1955573132411) := rfl
  have hInt4 : (1955573132411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1955573132411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3824266276207770538672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-243450123141 : Int) * (-243450123141 : Int) * (3824266276207770538672921 : Int) = (59267962457368063705881 : Int) * 1955573132411 * 1955573132411 := rfl
  have hBridge8 : (q11EdgeS003G016082P03LogY * q11EdgeS003G016082P03LogY) = N3.frac (59267962457368063705881) (3824266276207770538672921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P03LogY ^ 2) = (q11EdgeS003G016082P03LogY * q11EdgeS003G016082P03LogY) := pow_two q11EdgeS003G016082P03LogY
  have hBridge10 : (q11EdgeS003G016082P03LogY ^ 2) = N3.frac (59267962457368063705881) (3824266276207770538672921) := hBridge9.trans hBridge8
  have hInt11 : (213890992126853937341563337143938948835292091361324667216292780912163435011727742020076348183962081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3824266276207770538672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (817976107975349273204639710479453462522990744835524508120672447695797212559159350361514733425723343982229276837269525508601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12339000687906081191382223634862797071594939552277179859392307432150775760315443726419517921 : Int) * (59267962457368063705881 : Int) * (817976107975349273204639710479453462522990744835524508120672447695797212559159350361514733425723343982229276837269525508601 : Int) = (731307429532256332312894382869602546017092325774696792695237137474869759703902422747418894805369571970292752593401 : Int) * 213890992126853937341563337143938948835292091361324667216292780912163435011727742020076348183962081 * 3824266276207770538672921 := rfl
  have hBridge15 : (q11EdgeS003G016082P03LogP4 * (q11EdgeS003G016082P03LogY ^ 2)) = N3.frac (731307429532256332312894382869602546017092325774696792695237137474869759703902422747418894805369571970292752593401) (817976107975349273204639710479453462522990744835524508120672447695797212559159350361514733425723343982229276837269525508601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (817976107975349273204639710479453462522990744835524508120672447695797212559159350361514733425723343982229276837269525508601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (817976107975349273204639710479453462522990744835524508120672447695797212559159350361514733425723343982229276837269525508601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (731307429532256332312894382869602546017092325774696792695237137474869759703902422747418894805369571970292752593401 : Int) * 817976107975349273204639710479453462522990744835524508120672447695797212559159350361514733425723343982229276837269525508601 = (731307429532256332312894382869602546017092325774696792695237137474869759703902422747418894805369571970292752593401 : Int) * 817976107975349273204639710479453462522990744835524508120672447695797212559159350361514733425723343982229276837269525508601 := rfl
  have hBridge19 : (q11EdgeS003G016082P03LogP4 * (q11EdgeS003G016082P03LogY ^ 2)) = q11EdgeS003G016082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P03LogY ^ 2) 4 q11EdgeS003G016082P03LogP4 q11EdgeS003G016082P03LogP5 q11EdgeS003G016082P03LogP4_exact hBridge19
theorem q11EdgeS003G016082P03LogP6_exact : (q11EdgeS003G016082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G016082P03LogP6 := by
  have hBridge1 : q11EdgeS003G016082P03LogP6 = N3.frac (43343101278312109096673090789020500578452977240590146787812386742351262490132599054049804137951105425595016004882060547306260445645491281) (3128158444473814201413231801303494652654723022604526471055306883735294657833400429865829654441988215160596944858555803968760687204414999772111293521) := rfl
  have hBridge2 : q11EdgeS003G016082P03LogP5 = N3.frac (731307429532256332312894382869602546017092325774696792695237137474869759703902422747418894805369571970292752593401) (817976107975349273204639710479453462522990744835524508120672447695797212559159350361514733425723343982229276837269525508601) := rfl
  have hBridge3 : q11EdgeS003G016082P03LogY = N3.frac (-243450123141) (1955573132411) := rfl
  have hInt4 : (1955573132411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1955573132411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3824266276207770538672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-243450123141 : Int) * (-243450123141 : Int) * (3824266276207770538672921 : Int) = (59267962457368063705881 : Int) * 1955573132411 * 1955573132411 := rfl
  have hBridge8 : (q11EdgeS003G016082P03LogY * q11EdgeS003G016082P03LogY) = N3.frac (59267962457368063705881) (3824266276207770538672921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P03LogY ^ 2) = (q11EdgeS003G016082P03LogY * q11EdgeS003G016082P03LogY) := pow_two q11EdgeS003G016082P03LogY
  have hBridge10 : (q11EdgeS003G016082P03LogY ^ 2) = N3.frac (59267962457368063705881) (3824266276207770538672921) := hBridge9.trans hBridge8
  have hInt11 : (817976107975349273204639710479453462522990744835524508120672447695797212559159350361514733425723343982229276837269525508601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3824266276207770538672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3128158444473814201413231801303494652654723022604526471055306883735294657833400429865829654441988215160596944858555803968760687204414999772111293521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (731307429532256332312894382869602546017092325774696792695237137474869759703902422747418894805369571970292752593401 : Int) * (59267962457368063705881 : Int) * (3128158444473814201413231801303494652654723022604526471055306883735294657833400429865829654441988215160596944858555803968760687204414999772111293521 : Int) = (43343101278312109096673090789020500578452977240590146787812386742351262490132599054049804137951105425595016004882060547306260445645491281 : Int) * 817976107975349273204639710479453462522990744835524508120672447695797212559159350361514733425723343982229276837269525508601 * 3824266276207770538672921 := rfl
  have hBridge15 : (q11EdgeS003G016082P03LogP5 * (q11EdgeS003G016082P03LogY ^ 2)) = N3.frac (43343101278312109096673090789020500578452977240590146787812386742351262490132599054049804137951105425595016004882060547306260445645491281) (3128158444473814201413231801303494652654723022604526471055306883735294657833400429865829654441988215160596944858555803968760687204414999772111293521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3128158444473814201413231801303494652654723022604526471055306883735294657833400429865829654441988215160596944858555803968760687204414999772111293521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3128158444473814201413231801303494652654723022604526471055306883735294657833400429865829654441988215160596944858555803968760687204414999772111293521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43343101278312109096673090789020500578452977240590146787812386742351262490132599054049804137951105425595016004882060547306260445645491281 : Int) * 3128158444473814201413231801303494652654723022604526471055306883735294657833400429865829654441988215160596944858555803968760687204414999772111293521 = (43343101278312109096673090789020500578452977240590146787812386742351262490132599054049804137951105425595016004882060547306260445645491281 : Int) * 3128158444473814201413231801303494652654723022604526471055306883735294657833400429865829654441988215160596944858555803968760687204414999772111293521 := rfl
  have hBridge19 : (q11EdgeS003G016082P03LogP5 * (q11EdgeS003G016082P03LogY ^ 2)) = q11EdgeS003G016082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P03LogY ^ 2) 5 q11EdgeS003G016082P03LogP5 q11EdgeS003G016082P03LogP6 q11EdgeS003G016082P03LogP5_exact hBridge19
def q11EdgeS003G016082P03LogPositive : QI := ⟨((39033185069 : Rat) / 34359738368), ((624530961109 : Rat) / 549755813888)⟩
theorem q11EdgeS003G016082P03LogPositive_exact : logPos q11EdgeS003G016082P03LogArgument q11EdgeS003G016082P03LogK = q11EdgeS003G016082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G016082P03LogArgument q11EdgeS003G016082P03LogK q11EdgeS003G016082P03LogDown q11EdgeS003G016082P03LogUp q11EdgeS003G016082P03LogY q11EdgeS003G016082P03LogH0 q11EdgeS003G016082P03LogP6 q11EdgeS003G016082P03LogPositive
    q11EdgeS003G016082P03LogDown_exact q11EdgeS003G016082P03LogUp_exact q11EdgeS003G016082P03LogY_exact q11EdgeS003G016082P03LogH0_exact q11EdgeS003G016082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082P03LogDown = N3.frac (856061504635) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G016082P03LogUp = N3.frac (214015376159) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G016082P03LogY = N3.frac (-243450123141) (1955573132411) := rfl
  have hBridge7 : q11EdgeS003G016082P03LogH0 = N3.frac (316562965542954372959343848240504057422493836054141575287297215292234301198969976515453575444472234678860469259728350618542252) (314920801570509470183786288534589583071351436761676935626458892362881926835276349889183172368903487433158271582348767320811385) := rfl
  have hBridge8 : q11EdgeS003G016082P03LogP6 = N3.frac (43343101278312109096673090789020500578452977240590146787812386742351262490132599054049804137951105425595016004882060547306260445645491281) (3128158444473814201413231801303494652654723022604526471055306883735294657833400429865829654441988215160596944858555803968760687204414999772111293521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (856061504635 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 856061504634 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G016082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1955573132411 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1955573132410 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-243450123141 : Int) * 1 < (0 : Int) * 1955573132411 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 243450123140 rfl
  have hBridge16 : q11EdgeS003G016082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G016082P03LogY) = N3.frac (243450123141) (1955573132411) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-243450123141) (1955573132411))
  have hInt18 : (1955573132411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (314920801570509470183786288534589583071351436761676935626458892362881926835276349889183172368903487433158271582348767320811385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (615850658388624172888446960133779205889133227303057943084245818749806494968600691567616369115606736169003295145028424446243712314561299235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-243450123141 : Int) * (316562965542954372959343848240504057422493836054141575287297215292234301198969976515453575444472234678860469259728350618542252 : Int) * (615850658388624172888446960133779205889133227303057943084245818749806494968600691567616369115606736169003295145028424446243712314561299235 : Int) = (-77067292943312382021896700440711528963416259450694232046740229515960828927913324725049051031425499340324031830837912070292934767311453532 : Int) * 1955573132411 * 314920801570509470183786288534589583071351436761676935626458892362881926835276349889183172368903487433158271582348767320811385 := rfl
  have hBridge22 : (q11EdgeS003G016082P03LogY * q11EdgeS003G016082P03LogH0) = N3.frac (-77067292943312382021896700440711528963416259450694232046740229515960828927913324725049051031425499340324031830837912070292934767311453532) (615850658388624172888446960133779205889133227303057943084245818749806494968600691567616369115606736169003295145028424446243712314561299235) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (615850658388624172888446960133779205889133227303057943084245818749806494968600691567616369115606736169003295145028424446243712314561299235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (615850658388624172888446960133779205889133227303057943084245818749806494968600691567616369115606736169003295145028424446243712314561299235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-77067292943312382021896700440711528963416259450694232046740229515960828927913324725049051031425499340324031830837912070292934767311453532 : Int) * (615850658388624172888446960133779205889133227303057943084245818749806494968600691567616369115606736169003295145028424446243712314561299235 : Int) = (-154134585886624764043793400881423057926832518901388464093480459031921657855826649450098102062850998680648063661675824140585869534622907064 : Int) * 1 * 615850658388624172888446960133779205889133227303057943084245818749806494968600691567616369115606736169003295145028424446243712314561299235 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G016082P03LogY * q11EdgeS003G016082P03LogH0)) = N3.frac (-154134585886624764043793400881423057926832518901388464093480459031921657855826649450098102062850998680648063661675824140585869534622907064) (615850658388624172888446960133779205889133227303057943084245818749806494968600691567616369115606736169003295145028424446243712314561299235) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1955573132411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3128158444473814201413231801303494652654723022604526471055306883735294657833400429865829654441988215160596944858555803968760687204414999772111293521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6117342607937578050522490176697914990772985118148331790668994207451121162177337317212394413790452594204355606877682614900833802665970807773141533429771019409131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (243450123141 : Int) * (43343101278312109096673090789020500578452977240590146787812386742351262490132599054049804137951105425595016004882060547306260445645491281 : Int) * (6117342607937578050522490176697914990772985118148331790668994207451121162177337317212394413790452594204355606877682614900833802665970807773141533429771019409131 : Int) = (10551883343517917472216490226008113716597839040499741619004191150430530693099595537126804932131127967298179859584403497423526961332612389590891833621 : Int) * 1955573132411 * 3128158444473814201413231801303494652654723022604526471055306883735294657833400429865829654441988215160596944858555803968760687204414999772111293521 := rfl
  have hBridge32 : ((-q11EdgeS003G016082P03LogY) * q11EdgeS003G016082P03LogP6) = N3.frac (10551883343517917472216490226008113716597839040499741619004191150430530693099595537126804932131127967298179859584403497423526961332612389590891833621) (6117342607937578050522490176697914990772985118148331790668994207451121162177337317212394413790452594204355606877682614900833802665970807773141533429771019409131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1955573132411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1955573132411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3824266276207770538672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-243450123141 : Int) * (-243450123141 : Int) * (3824266276207770538672921 : Int) = (59267962457368063705881 : Int) * 1955573132411 * 1955573132411 := rfl
  have hBridge37 : (q11EdgeS003G016082P03LogY * q11EdgeS003G016082P03LogY) = N3.frac (59267962457368063705881) (3824266276207770538672921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G016082P03LogY ^ 2) = (q11EdgeS003G016082P03LogY * q11EdgeS003G016082P03LogY) := pow_two q11EdgeS003G016082P03LogY
  have hBridge39 : (q11EdgeS003G016082P03LogY ^ 2) = N3.frac (59267962457368063705881) (3824266276207770538672921) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3824266276207770538672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3824266276207770538672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3824266276207770538672921 - (59267962457368063705881 : Int) * 1) * (3824266276207770538672921 : Int) = (3764998313750402474967040 : Int) * 1 * 3824266276207770538672921 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G016082P03LogY ^ 2)) = N3.frac (3764998313750402474967040) (3824266276207770538672921) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6117342607937578050522490176697914990772985118148331790668994207451121162177337317212394413790452594204355606877682614900833802665970807773141533429771019409131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3824266276207770538672921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6022536858065571863846565702788276388413707275909063590130602464564269165525776750992800881341118280749427816972246237176649353488343548725064351382523808317440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3764998313750402474967040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (10551883343517917472216490226008113716597839040499741619004191150430530693099595537126804932131127967298179859584403497423526961332612389590891833621 : Int) * 3824266276207770538672921 * (6022536858065571863846565702788276388413707275909063590130602464564269165525776750992800881341118280749427816972246237176649353488343548725064351382523808317440 : Int) = (10551883343517917472216490226008113716597839040499741619004191150430530693099595537126804932131127967298179859584403497423526961332612389590891833621 : Int) * 6117342607937578050522490176697914990772985118148331790668994207451121162177337317212394413790452594204355606877682614900833802665970807773141533429771019409131 * (3764998313750402474967040 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G016082P03LogY) * q11EdgeS003G016082P03LogP6) / ((1 : Rat) - (q11EdgeS003G016082P03LogY ^ 2))) = N3.frac (10551883343517917472216490226008113716597839040499741619004191150430530693099595537126804932131127967298179859584403497423526961332612389590891833621) (6022536858065571863846565702788276388413707275909063590130602464564269165525776750992800881341118280749427816972246237176649353488343548725064351382523808317440) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6022536858065571863846565702788276388413707275909063590130602464564269165525776750992800881341118280749427816972246237176649353488343548725064351382523808317440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3011268429032785931923282851394138194206853637954531795065301232282134582762888375496400440670559140374713908486123118588324676744171774362532175691261904158720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (10551883343517917472216490226008113716597839040499741619004191150430530693099595537126804932131127967298179859584403497423526961332612389590891833621 : Int) * (3011268429032785931923282851394138194206853637954531795065301232282134582762888375496400440670559140374713908486123118588324676744171774362532175691261904158720 : Int) = (10551883343517917472216490226008113716597839040499741619004191150430530693099595537126804932131127967298179859584403497423526961332612389590891833621 : Int) * 1 * 6022536858065571863846565702788276388413707275909063590130602464564269165525776750992800881341118280749427816972246237176649353488343548725064351382523808317440 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G016082P03LogY) * q11EdgeS003G016082P03LogP6) / ((1 : Rat) - (q11EdgeS003G016082P03LogY ^ 2)))) = N3.frac (10551883343517917472216490226008113716597839040499741619004191150430530693099595537126804932131127967298179859584403497423526961332612389590891833621) (3011268429032785931923282851394138194206853637954531795065301232282134582762888375496400440670559140374713908486123118588324676744171774362532175691261904158720) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G016082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G016082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G016082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G016082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((214015376159 : Int) * 1099511627776 - (856061504635 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G016082P03LogUp - q11EdgeS003G016082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (856061504635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (856061504635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (856061504635 : Int) = (1 : Int) * 1099511627776 * (856061504635 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G016082P03LogUp - q11EdgeS003G016082P03LogDown) / q11EdgeS003G016082P03LogDown) = N3.frac (1) (856061504635) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (615850658388624172888446960133779205889133227303057943084245818749806494968600691567616369115606736169003295145028424446243712314561299235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3011268429032785931923282851394138194206853637954531795065301232282134582762888375496400440670559140374713908486123118588324676744171774362532175691261904158720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (231867669035524516758092779557348640953927730122498948220028194885724362872742404913222833931633053808852970953431480131301000109301226625914977528227166620221440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-154134585886624764043793400881423057926832518901388464093480459031921657855826649450098102062850998680648063661675824140585869534622907064 : Int) * 3011268429032785931923282851394138194206853637954531795065301232282134582762888375496400440670559140374713908486123118588324676744171774362532175691261904158720 - (10551883343517917472216490226008113716597839040499741619004191150430530693099595537126804932131127967298179859584403497423526961332612389590891833621 : Int) * 615850658388624172888446960133779205889133227303057943084245818749806494968600691567616369115606736169003295145028424446243712314561299235) * (231867669035524516758092779557348640953927730122498948220028194885724362872742404913222833931633053808852970953431480131301000109301226625914977528227166620221440 : Int) = (-58031645596188377079075702527662764779505557235636030383561758816949048620635104116517179359010642821563691548993415179323540522698100523247631196464439909505873 : Int) * 615850658388624172888446960133779205889133227303057943084245818749806494968600691567616369115606736169003295145028424446243712314561299235 * 3011268429032785931923282851394138194206853637954531795065301232282134582762888375496400440670559140374713908486123118588324676744171774362532175691261904158720 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G016082P03LogY * q11EdgeS003G016082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G016082P03LogY) * q11EdgeS003G016082P03LogP6) / ((1 : Rat) - (q11EdgeS003G016082P03LogY ^ 2))))) = N3.frac (-58031645596188377079075702527662764779505557235636030383561758816949048620635104116517179359010642821563691548993415179323540522698100523247631196464439909505873) (231867669035524516758092779557348640953927730122498948220028194885724362872742404913222833931633053808852970953431480131301000109301226625914977528227166620221440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G016082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (231867669035524516758092779557348640953927730122498948220028194885724362872742404913222833931633053808852970953431480131301000109301226625914977528227166620221440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (22112624076416446376618650394186843963043950092553992101672000397274433409952393046686442750132851963887497992842815411691761027269480383483407738516537344000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-58031645596188377079075702527662764779505557235636030383561758816949048620635104116517179359010642821563691548993415179323540522698100523247631196464439909505873 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 231867669035524516758092779557348640953927730122498948220028194885724362872742404913222833931633053808852970953431480131301000109301226625914977528227166620221440) * (22112624076416446376618650394186843963043950092553992101672000397274433409952393046686442750132851963887497992842815411691761027269480383483407738516537344000000000000000000000 : Int) = (25120277072312577009981580079213359747376994036766946068724980978274629412454881686918810899026051218439240840072445179167642848133547408606394225678903959316529898865567846271 : Int) * 231867669035524516758092779557348640953927730122498948220028194885724362872742404913222833931633053808852970953431480131301000109301226625914977528227166620221440 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G016082P03LogY * q11EdgeS003G016082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G016082P03LogY) * q11EdgeS003G016082P03LogP6) / ((1 : Rat) - (q11EdgeS003G016082P03LogY ^ 2))))) + ((q11EdgeS003G016082P03LogK : Rat) * L2.lo)) = N3.frac (25120277072312577009981580079213359747376994036766946068724980978274629412454881686918810899026051218439240840072445179167642848133547408606394225678903959316529898865567846271) (22112624076416446376618650394186843963043950092553992101672000397274433409952393046686442750132851963887497992842815411691761027269480383483407738516537344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (615850658388624172888446960133779205889133227303057943084245818749806494968600691567616369115606736169003295145028424446243712314561299235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3011268429032785931923282851394138194206853637954531795065301232282134582762888375496400440670559140374713908486123118588324676744171774362532175691261904158720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (231867669035524516758092779557348640953927730122498948220028194885724362872742404913222833931633053808852970953431480131301000109301226625914977528227166620221440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-154134585886624764043793400881423057926832518901388464093480459031921657855826649450098102062850998680648063661675824140585869534622907064 : Int) * 3011268429032785931923282851394138194206853637954531795065301232282134582762888375496400440670559140374713908486123118588324676744171774362532175691261904158720 + (10551883343517917472216490226008113716597839040499741619004191150430530693099595537126804932131127967298179859584403497423526961332612389590891833621 : Int) * 615850658388624172888446960133779205889133227303057943084245818749806494968600691567616369115606736169003295145028424446243712314561299235) * (231867669035524516758092779557348640953927730122498948220028194885724362872742404913222833931633053808852970953431480131301000109301226625914977528227166620221440 : Int) = (-58031645594563387044173943236941425284700307723279963171324798607622403183468802389779841646293114862015497842029495480947542384094877371202408888467442567128239 : Int) * 615850658388624172888446960133779205889133227303057943084245818749806494968600691567616369115606736169003295145028424446243712314561299235 * 3011268429032785931923282851394138194206853637954531795065301232282134582762888375496400440670559140374713908486123118588324676744171774362532175691261904158720 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G016082P03LogY * q11EdgeS003G016082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G016082P03LogY) * q11EdgeS003G016082P03LogP6) / ((1 : Rat) - (q11EdgeS003G016082P03LogY ^ 2))))) = N3.frac (-58031645594563387044173943236941425284700307723279963171324798607622403183468802389779841646293114862015497842029495480947542384094877371202408888467442567128239) (231867669035524516758092779557348640953927730122498948220028194885724362872742404913222833931633053808852970953431480131301000109301226625914977528227166620221440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (231867669035524516758092779557348640953927730122498948220028194885724362872742404913222833931633053808852970953431480131301000109301226625914977528227166620221440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (856061504635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (46373533807104903351618555911469728190785546024499789644005638977144872574548480982644566786326610761770594190686296026260200021860245325182995505645433324044288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-58031645594563387044173943236941425284700307723279963171324798607622403183468802389779841646293114862015497842029495480947542384094877371202408888467442567128239 : Int) * 856061504635 + (1 : Int) * 231867669035524516758092779557348640953927730122498948220028194885724362872742404913222833931633053808852970953431480131301000109301226625914977528227166620221440) * (46373533807104903351618555911469728190785546024499789644005638977144872574548480982644566786326610761770594190686296026260200021860245325182995505645433324044288 : Int) = (-11606329118858506612045044849505590819755955100384813312653622645887440198127766749910532865227065437109131279125014985207075039942441229797618709639951851541539 : Int) * 231867669035524516758092779557348640953927730122498948220028194885724362872742404913222833931633053808852970953431480131301000109301226625914977528227166620221440 * 856061504635 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G016082P03LogY * q11EdgeS003G016082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G016082P03LogY) * q11EdgeS003G016082P03LogP6) / ((1 : Rat) - (q11EdgeS003G016082P03LogY ^ 2))))) + ((q11EdgeS003G016082P03LogUp - q11EdgeS003G016082P03LogDown) / q11EdgeS003G016082P03LogDown)) = N3.frac (-11606329118858506612045044849505590819755955100384813312653622645887440198127766749910532865227065437109131279125014985207075039942441229797618709639951851541539) (46373533807104903351618555911469728190785546024499789644005638977144872574548480982644566786326610761770594190686296026260200021860245325182995505645433324044288) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G016082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (46373533807104903351618555911469728190785546024499789644005638977144872574548480982644566786326610761770594190686296026260200021860245325182995505645433324044288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (22112624076416446376618650394186843963043950092553992101672000397274433409952393046686442750132851963887497992842815411691761027269480383483407738516537344000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-11606329118858506612045044849505590819755955100384813312653622645887440198127766749910532865227065437109131279125014985207075039942441229797618709639951851541539 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 46373533807104903351618555911469728190785546024499789644005638977144872574548480982644566786326610761770594190686296026260200021860245325182995505645433324044288) * (22112624076416446376618650394186843963043950092553992101672000397274433409952393046686442750132851963887497992842815411691761027269480383483407738516537344000000000000000000000 : Int) = (25120277072493378784894816088640035516633773449306109763316646346140844691694185920158553536528797842989533887141194259911992448438413945178100964006243427800455523241526702209 : Int) * 46373533807104903351618555911469728190785546024499789644005638977144872574548480982644566786326610761770594190686296026260200021860245325182995505645433324044288 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G016082P03LogY * q11EdgeS003G016082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G016082P03LogY) * q11EdgeS003G016082P03LogP6) / ((1 : Rat) - (q11EdgeS003G016082P03LogY ^ 2))))) + ((q11EdgeS003G016082P03LogUp - q11EdgeS003G016082P03LogDown) / q11EdgeS003G016082P03LogDown)) + ((q11EdgeS003G016082P03LogK : Rat) * L2.hi)) = N3.frac (25120277072493378784894816088640035516633773449306109763316646346140844691694185920158553536528797842989533887141194259911992448438413945178100964006243427800455523241526702209) (22112624076416446376618650394186843963043950092553992101672000397274433409952393046686442750132851963887497992842815411691761027269480383483407738516537344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (22112624076416446376618650394186843963043950092553992101672000397274433409952393046686442750132851963887497992842815411691761027269480383483407738516537344000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1249061922208 : Int) * 22112624076416446376618650394186843963043950092553992101672000397274433409952393046686442750132851963887497992842815411691761027269480383483407738516537344000000000000000000000 ≤ (25120277072312577009981580079213359747376994036766946068724980978274629412454881686918810899026051218439240840072445179167642848133547408606394225678903959316529898865567846271 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10906017438353943926619967859718042308761181837729213345231238122201315077892911007777626833251799021763044180901046822523601262948862012490417718834133973453158451993741623296 rfl
  have hInt115 : (25120277072312577009981580079213359747376994036766946068724980978274629412454881686918810899026051218439240840072445179167642848133547408606394225678903959316529898865567846271 : Int) * 1099511627776 < ((1249061922208 : Int)+1) * 22112624076416446376618650394186843963043950092553992101672000397274433409952393046686442750132851963887497992842815411691761027269480383483407738516537344000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11206606638062502449998682534468801654282768254824778756440762275073118332059482038908815916881052942124453811941768589168159764320618370992990019682403370546841548006258376703 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G016082P03LogY * q11EdgeS003G016082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G016082P03LogY) * q11EdgeS003G016082P03LogP6) / ((1 : Rat) - (q11EdgeS003G016082P03LogY ^ 2))))) + ((q11EdgeS003G016082P03LogK : Rat) * L2.lo))) = N3.frac (1249061922208) 1099511627776 := root129_rdn_cert (1249061922208 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (22112624076416446376618650394186843963043950092553992101672000397274433409952393046686442750132851963887497992842815411691761027269480383483407738516537344000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1249061922218 : Int)-1) * 22112624076416446376618650394186843963043950092553992101672000397274433409952393046686442750132851963887497992842815411691761027269480383483407738516537344000000000000000000000 < (25120277072493378784894816088640035516633773449306109763316646346140844691694185920158553536528797842989533887141194259911992448438413945178100964006243427800455523241526702209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10686054590248012429434869884134956245666530194947400695451440019581190915438367003556086912238363507150849394639194862916543497912248965940454588277012025580824345186804957183 rfl
  have hInt119 : (25120277072493378784894816088640035516633773449306109763316646346140844691694185920158553536528797842989533887141194259911992448438413945178100964006243427800455523241526702209 : Int) * 1099511627776 ≤ (1249061922218 : Int) * 22112624076416446376618650394186843963043950092553992101672000397274433409952393046686442750132851963887497992842815411691761027269480383483407738516537344000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11426569486168433947183780510051887717377419897606591406220560377693242494514026043130355837894488456736648598203620548775217529357231417542953150239525318419175654813195042816 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G016082P03LogY * q11EdgeS003G016082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G016082P03LogY) * q11EdgeS003G016082P03LogP6) / ((1 : Rat) - (q11EdgeS003G016082P03LogY ^ 2))))) + ((q11EdgeS003G016082P03LogUp - q11EdgeS003G016082P03LogDown) / q11EdgeS003G016082P03LogDown)) + ((q11EdgeS003G016082P03LogK : Rat) * L2.hi))) = N3.frac (1249061922218) 1099511627776 := root129_rup_cert (1249061922218 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G016082P03LogPositive.lo = N3.frac (39033185069) (34359738368) := rfl
  have hBridge122 : q11EdgeS003G016082P03LogPositive.hi = N3.frac (624530961109) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1249061922208 : Int) * 34359738368 = (39033185069 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G016082P03LogY * q11EdgeS003G016082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G016082P03LogY) * q11EdgeS003G016082P03LogP6) / ((1 : Rat) - (q11EdgeS003G016082P03LogY ^ 2))))) + ((q11EdgeS003G016082P03LogK : Rat) * L2.lo))) = q11EdgeS003G016082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1249061922218 : Int) * 549755813888 = (624530961109 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G016082P03LogY * q11EdgeS003G016082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G016082P03LogY) * q11EdgeS003G016082P03LogP6) / ((1 : Rat) - (q11EdgeS003G016082P03LogY ^ 2))))) + ((q11EdgeS003G016082P03LogUp - q11EdgeS003G016082P03LogDown) / q11EdgeS003G016082P03LogDown)) + ((q11EdgeS003G016082P03LogK : Rat) * L2.hi))) = q11EdgeS003G016082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G016082P03LogValue : QI := ⟨((39033185069 : Rat) / 34359738368), ((624530961109 : Rat) / 549755813888)⟩
theorem q11EdgeS003G016082P03LogValue_exact : logI q11EdgeS003G016082P03LogArgument = q11EdgeS003G016082P03LogValue := by
  refine q11LogI082_exact q11EdgeS003G016082P03LogArgument q11EdgeS003G016082P03LogK q11EdgeS003G016082P03LogPositive q11EdgeS003G016082P03LogValue q11EdgeS003G016082P03LogK_exact q11EdgeS003G016082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082P03LogArgument = N3.frac (1225376978585131489537579249104164784481) (393463620624229274756353083278626562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (393463620624229274756353083278626562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393463620624229274756353083278626562499 rfl
  have hInt7 : (0 : Int) * 393463620624229274756353083278626562500 < (1225376978585131489537579249104164784481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1225376978585131489537579249104164784480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G016082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G016082P03LogPositive.lo = N3.frac (39033185069) (34359738368) := rfl
  have hBridge10 : q11EdgeS003G016082P03LogPositive.hi = N3.frac (624530961109) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G016082P03LogValue.lo = N3.frac (39033185069) (34359738368) := rfl
  have hBridge12 : q11EdgeS003G016082P03LogValue.hi = N3.frac (624530961109) (549755813888) := rfl
  have hInt13 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (39033185069 : Int) * 34359738368 = (39033185069 : Int) * 34359738368 := rfl
  have hBridge16 : q11EdgeS003G016082P03LogPositive.lo = q11EdgeS003G016082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (624530961109 : Int) * 549755813888 = (624530961109 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G016082P03LogPositive.hi = q11EdgeS003G016082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G016082P03AtanMagnitude : Rat := ((34556790551728714191 : Rat) / 5586161951562500000)
def q11EdgeS003G016082P03AtanReduced : Rat := ((5586161951562500000 : Rat) / 34556790551728714191)
def q11EdgeS003G016082P03AtanRatio : Rat := ((-12212142745478714191 : Rat) / 143813324158477356764)
def q11EdgeS003G016082P03AtanDown : Rat := ((-23341705345 : Rat) / 274877906944)
def q11EdgeS003G016082P03AtanUp : Rat := ((-93366821379 : Rat) / 1099511627776)
def q11EdgeS003G016082P03AtanIndex : Nat := 1
theorem q11EdgeS003G016082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G016082P03AtanArgument = q11EdgeS003G016082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G016082P03AtanArgument = N3.frac (34556790551728714191) (5586161951562500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5586161951562500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5586161951562499999 rfl
  have hInt5 : (0 : Int) * 5586161951562500000 ≤ (34556790551728714191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34556790551728714191 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G016082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G016082P03AtanMagnitude = N3.frac (34556790551728714191) (5586161951562500000) := rfl
  have hInt8 : (5586161951562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5586161951562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34556790551728714191 : Int) * 5586161951562500000 = (34556790551728714191 : Int) * 5586161951562500000 := rfl
  have hBridge11 : q11EdgeS003G016082P03AtanArgument = q11EdgeS003G016082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G016082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G016082P03AtanMagnitude = q11EdgeS003G016082P03AtanReduced := by
  have hBridge1 : q11EdgeS003G016082P03AtanMagnitude = N3.frac (34556790551728714191) (5586161951562500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5586161951562500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5586161951562499999 rfl
  have hInt5 : (1 : Int) * 5586161951562500000 < (34556790551728714191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28970628600166214190 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G016082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5586161951562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34556790551728714191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34556790551728714191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5586161951562500000 * (34556790551728714191 : Int) = (5586161951562500000 : Int) * 1 * (34556790551728714191 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G016082P03AtanMagnitude) = N3.frac (5586161951562500000) (34556790551728714191) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G016082P03AtanReduced = N3.frac (5586161951562500000) (34556790551728714191) := rfl
  have hInt14 : (34556790551728714191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34556790551728714191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5586161951562500000 : Int) * 34556790551728714191 = (5586161951562500000 : Int) * 34556790551728714191 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G016082P03AtanMagnitude) = q11EdgeS003G016082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G016082P03AtanIndex_exact : atIdx q11EdgeS003G016082P03AtanReduced = q11EdgeS003G016082P03AtanIndex := by
  have hBridge1 : q11EdgeS003G016082P03AtanReduced = N3.frac (5586161951562500000) (34556790551728714191) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (34556790551728714191 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34556790551728714190 rfl
  have hInt12 : (1 : Int) * 34556790551728714191 ≤ (5586161951562500000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10132505060771285809 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G016082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (34556790551728714191 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34556790551728714190 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (5586161951562500000 : Int) * 8 < (3 : Int) * 34556790551728714191 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58981076042686142572 rfl
  have hBridge25 : q11EdgeS003G016082P03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G016082P03AtanIndex]
theorem q11EdgeS003G016082P03AtanRatio_exact : (q11EdgeS003G016082P03AtanReduced - (q11EdgeS003G016082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G016082P03AtanReduced * ((q11EdgeS003G016082P03AtanIndex : Rat) / 4)) = q11EdgeS003G016082P03AtanRatio := by
  have hBridge1 : q11EdgeS003G016082P03AtanReduced = N3.frac (5586161951562500000) (34556790551728714191) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G016082P03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G016082P03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G016082P03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G016082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34556790551728714191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (138227162206914856764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5586161951562500000 : Int) * 4 - (1 : Int) * 34556790551728714191) * (138227162206914856764 : Int) = (-12212142745478714191 : Int) * 34556790551728714191 * 4 := rfl
  have hBridge16 : (q11EdgeS003G016082P03AtanReduced - ((q11EdgeS003G016082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-12212142745478714191) (138227162206914856764) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34556790551728714191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34556790551728714191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5586161951562500000 : Int) * (1 : Int) * (34556790551728714191 : Int) = (1396540487890625000 : Int) * 34556790551728714191 * 4 := rfl
  have hBridge22 : (q11EdgeS003G016082P03AtanReduced * ((q11EdgeS003G016082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (1396540487890625000) (34556790551728714191) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (34556790551728714191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34556790551728714191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 34556790551728714191 + (1396540487890625000 : Int) * 1) * (34556790551728714191 : Int) = (35953331039619339191 : Int) * 1 * 34556790551728714191 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G016082P03AtanReduced * ((q11EdgeS003G016082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (35953331039619339191) (34556790551728714191) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (138227162206914856764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (34556790551728714191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (143813324158477356764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35953331039619339191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-12212142745478714191 : Int) * 34556790551728714191 * (143813324158477356764 : Int) = (-12212142745478714191 : Int) * 138227162206914856764 * (35953331039619339191 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G016082P03AtanReduced - ((q11EdgeS003G016082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G016082P03AtanReduced * ((q11EdgeS003G016082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-12212142745478714191) (143813324158477356764) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G016082P03AtanRatio = N3.frac (-12212142745478714191) (143813324158477356764) := rfl
  have hInt35 : (143813324158477356764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (143813324158477356764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-12212142745478714191 : Int) * 143813324158477356764 = (-12212142745478714191 : Int) * 143813324158477356764 := rfl
  have hBridge38 : ((q11EdgeS003G016082P03AtanReduced - ((q11EdgeS003G016082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G016082P03AtanReduced * ((q11EdgeS003G016082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G016082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G016082P03AtanDown_exact : rdn q11EdgeS003G016082P03AtanRatio = q11EdgeS003G016082P03AtanDown := by
  have hBridge1 : q11EdgeS003G016082P03AtanRatio = N3.frac (-12212142745478714191) (143813324158477356764) := rfl
  have hInt2 : 0 < (143813324158477356764 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-93366821380 : Int) * 143813324158477356764 ≤ (-12212142745478714191 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54423477253041845104 rfl
  have hInt4 : (-12212142745478714191 : Int) * 1099511627776 < ((-93366821380 : Int)+1) * 143813324158477356764 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89389846905435511659 rfl
  have hBridge5 : (rdn q11EdgeS003G016082P03AtanRatio) = N3.frac (-93366821380) 1099511627776 := root129_rdn_cert (-93366821380 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G016082P03AtanDown = N3.frac (-23341705345) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-93366821380 : Int) * 274877906944 = (-23341705345 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G016082P03AtanRatio) = q11EdgeS003G016082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G016082P03AtanUp_exact : rup q11EdgeS003G016082P03AtanRatio = q11EdgeS003G016082P03AtanUp := by
  have hBridge1 : q11EdgeS003G016082P03AtanRatio = N3.frac (-12212142745478714191) (143813324158477356764) := rfl
  have hInt2 : 0 < (143813324158477356764 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-93366821379 : Int)-1) * 143813324158477356764 < (-12212142745478714191 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54423477253041845103 rfl
  have hInt4 : (-12212142745478714191 : Int) * 1099511627776 ≤ (-93366821379 : Int) * 143813324158477356764 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89389846905435511660 rfl
  have hBridge5 : (rup q11EdgeS003G016082P03AtanRatio) = N3.frac (-93366821379) 1099511627776 := root129_rup_cert (-93366821379 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G016082P03AtanUp = N3.frac (-93366821379) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-93366821379 : Int) * 1099511627776 = (-93366821379 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G016082P03AtanRatio) = q11EdgeS003G016082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G016082P03AtanH0 : Rat := ((243216435454610204949648220991852863274535377204401568635784307641655201155537456897001076159923899540733903487140599 : Rat) / (99 * 2 ^ 380))
def q11EdgeS003G016082P03AtanH1 : Rat := ((1070925440520641746362010808206787174285806139393171731327022913416659192041440396554366772233 : Rat) / (99 * 2 ^ 304))
def q11EdgeS003G016082P03AtanH2 : Rat := ((42485827939181785594190441890164185956807695207503839550774151313656019 : Rat) / (495 * 2 ^ 228))
def q11EdgeS003G016082P03AtanH3 : Rat := ((562038960570896901380330142143753807073193647679 : Rat) / (693 * 2 ^ 152))
def q11EdgeS003G016082P03AtanH4 : Rat := ((826232984109342343489271 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G016082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G016082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G016082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G016082P03AtanP1 : Rat := ((544835208412801569025 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G016082P03AtanP2 : Rat := ((296845404326220921615329599789501839450625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G016082P03AtanP3 : Rat := ((161731827732458924345964317881459587199095546653341644016890625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G016082P03AtanP4 : Rat := ((88117194069597578646729784984900995883343741125662545232394077594670453601812890625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G016082P03AtanP5 : Rat := ((48009349795660479208297686437754702378476747966627869169587753968867724767795636665389948834470712890625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G016082P03AtanP6 : Rat := ((26157184101681769610351254269601537084138077841468373107712593939379120999122955190908051780359998220005933411660293212890625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G016082P03AtanH6_exact : hsum (-q11EdgeS003G016082P03AtanDown ^ 2) 6 0 = q11EdgeS003G016082P03AtanH6 := by
  have hBridge1 : q11EdgeS003G016082P03AtanDown = N3.frac (-23341705345) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23341705345 : Int) * (-23341705345 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (544835208412801569025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G016082P03AtanDown * q11EdgeS003G016082P03AtanDown) = N3.frac (544835208412801569025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P03AtanDown ^ 2) = (q11EdgeS003G016082P03AtanDown * q11EdgeS003G016082P03AtanDown) := pow_two q11EdgeS003G016082P03AtanDown
  have hBridge8 : (q11EdgeS003G016082P03AtanDown ^ 2) = N3.frac (544835208412801569025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P03AtanDown ^ 2)) = N3.frac (-544835208412801569025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (544835208412801569025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G016082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G016082P03AtanH5_exact : hsum (-q11EdgeS003G016082P03AtanDown ^ 2) 5 1 = q11EdgeS003G016082P03AtanH5 := by
  have hBridge1 : q11EdgeS003G016082P03AtanDown = N3.frac (-23341705345) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23341705345 : Int) * (-23341705345 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (544835208412801569025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G016082P03AtanDown * q11EdgeS003G016082P03AtanDown) = N3.frac (544835208412801569025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P03AtanDown ^ 2) = (q11EdgeS003G016082P03AtanDown * q11EdgeS003G016082P03AtanDown) := pow_two q11EdgeS003G016082P03AtanDown
  have hBridge8 : (q11EdgeS003G016082P03AtanDown ^ 2) = N3.frac (544835208412801569025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P03AtanDown ^ 2)) = N3.frac (-544835208412801569025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (544835208412801569025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-544835208412801569025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G016082P03AtanDown ^ 2)) * q11EdgeS003G016082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G016082P03AtanDown ^ 2)) * q11EdgeS003G016082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G016082P03AtanDown ^ 2)) * q11EdgeS003G016082P03AtanH6)) = q11EdgeS003G016082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082P03AtanDown ^ 2) 5 0 q11EdgeS003G016082P03AtanH6 q11EdgeS003G016082P03AtanH5 q11EdgeS003G016082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c399c227b67e2c63 : q11EdgeS003G016082P03AtanH4 = N3.frac (826232984109342343489271) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G016082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P03AtanH4_exact : hsum (-q11EdgeS003G016082P03AtanDown ^ 2) 4 2 = q11EdgeS003G016082P03AtanH4 := by
  have hBridge1 : q11EdgeS003G016082P03AtanDown = N3.frac (-23341705345) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23341705345 : Int) * (-23341705345 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (544835208412801569025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G016082P03AtanDown * q11EdgeS003G016082P03AtanDown) = N3.frac (544835208412801569025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P03AtanDown ^ 2) = (q11EdgeS003G016082P03AtanDown * q11EdgeS003G016082P03AtanDown) := pow_two q11EdgeS003G016082P03AtanDown
  have hBridge8 : (q11EdgeS003G016082P03AtanDown ^ 2) = N3.frac (544835208412801569025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P03AtanDown ^ 2)) = N3.frac (-544835208412801569025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (544835208412801569025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P03AtanH4 = N3.frac (826232984109342343489271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c399c227b67e2c63
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-544835208412801569025 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-544835208412801569025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G016082P03AtanDown ^ 2)) * q11EdgeS003G016082P03AtanH5) = N3.frac (-544835208412801569025) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-544835208412801569025 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (826232984109342343489271 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G016082P03AtanDown ^ 2)) * q11EdgeS003G016082P03AtanH5)) = N3.frac (826232984109342343489271) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (826232984109342343489271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (826232984109342343489271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G016082P03AtanDown ^ 2)) * q11EdgeS003G016082P03AtanH5)) = q11EdgeS003G016082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082P03AtanDown ^ 2) 4 1 q11EdgeS003G016082P03AtanH5 q11EdgeS003G016082P03AtanH4 q11EdgeS003G016082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_93433a7bb3d9887d : q11EdgeS003G016082P03AtanH3 = N3.frac (562038960570896901380330142143753807073193647679) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G016082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P03AtanH3_exact : hsum (-q11EdgeS003G016082P03AtanDown ^ 2) 3 3 = q11EdgeS003G016082P03AtanH3 := by
  have hBridge1 : q11EdgeS003G016082P03AtanDown = N3.frac (-23341705345) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23341705345 : Int) * (-23341705345 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (544835208412801569025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G016082P03AtanDown * q11EdgeS003G016082P03AtanDown) = N3.frac (544835208412801569025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P03AtanDown ^ 2) = (q11EdgeS003G016082P03AtanDown * q11EdgeS003G016082P03AtanDown) := pow_two q11EdgeS003G016082P03AtanDown
  have hBridge8 : (q11EdgeS003G016082P03AtanDown ^ 2) = N3.frac (544835208412801569025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P03AtanDown ^ 2)) = N3.frac (-544835208412801569025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (544835208412801569025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P03AtanH3 = N3.frac (562038960570896901380330142143753807073193647679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_93433a7bb3d9887d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082P03AtanH4 = N3.frac (826232984109342343489271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c399c227b67e2c63
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-544835208412801569025 : Int) * (826232984109342343489271 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-450160820094744502678728822606609562053430775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082P03AtanDown ^ 2)) * q11EdgeS003G016082P03AtanH4) = N3.frac (-450160820094744502678728822606609562053430775) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-450160820094744502678728822606609562053430775 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (562038960570896901380330142143753807073193647679 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G016082P03AtanDown ^ 2)) * q11EdgeS003G016082P03AtanH4)) = N3.frac (562038960570896901380330142143753807073193647679) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (562038960570896901380330142143753807073193647679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (562038960570896901380330142143753807073193647679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G016082P03AtanDown ^ 2)) * q11EdgeS003G016082P03AtanH4)) = q11EdgeS003G016082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082P03AtanDown ^ 2) 3 2 q11EdgeS003G016082P03AtanH4 q11EdgeS003G016082P03AtanH3 q11EdgeS003G016082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_670608ecc5ed0279 : q11EdgeS003G016082P03AtanH2 = N3.frac (42485827939181785594190441890164185956807695207503839550774151313656019) (((495 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G016082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P03AtanH2_exact : hsum (-q11EdgeS003G016082P03AtanDown ^ 2) 2 4 = q11EdgeS003G016082P03AtanH2 := by
  have hBridge1 : q11EdgeS003G016082P03AtanDown = N3.frac (-23341705345) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23341705345 : Int) * (-23341705345 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (544835208412801569025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G016082P03AtanDown * q11EdgeS003G016082P03AtanDown) = N3.frac (544835208412801569025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P03AtanDown ^ 2) = (q11EdgeS003G016082P03AtanDown * q11EdgeS003G016082P03AtanDown) := pow_two q11EdgeS003G016082P03AtanDown
  have hBridge8 : (q11EdgeS003G016082P03AtanDown ^ 2) = N3.frac (544835208412801569025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P03AtanDown ^ 2)) = N3.frac (-544835208412801569025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (544835208412801569025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P03AtanH2 = N3.frac (42485827939181785594190441890164185956807695207503839550774151313656019) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_670608ecc5ed0279
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082P03AtanH3 = N3.frac (562038960570896901380330142143753807073193647679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_93433a7bb3d9887d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-544835208412801569025 : Int) * (562038960570896901380330142143753807073193647679 : Int) * (((99 * 2 ^ 228 : Nat) : Int) : Int) = (-43745516316965568112422001534981806046708311560085451858793464220425 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082P03AtanDown ^ 2)) * q11EdgeS003G016082P03AtanH3) = N3.frac (-43745516316965568112422001534981806046708311560085451858793464220425) (((99 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 228 : Nat) : Int) + (-43745516316965568112422001534981806046708311560085451858793464220425 : Int) * 5) * (((495 * 2 ^ 228 : Nat) : Int) : Int) = (42485827939181785594190441890164185956807695207503839550774151313656019 : Int) * 5 * ((99 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G016082P03AtanDown ^ 2)) * q11EdgeS003G016082P03AtanH3)) = N3.frac (42485827939181785594190441890164185956807695207503839550774151313656019) (((495 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (42485827939181785594190441890164185956807695207503839550774151313656019 : Int) * ((495 * 2 ^ 228 : Nat) : Int) = (42485827939181785594190441890164185956807695207503839550774151313656019 : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G016082P03AtanDown ^ 2)) * q11EdgeS003G016082P03AtanH3)) = q11EdgeS003G016082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082P03AtanDown ^ 2) 2 3 q11EdgeS003G016082P03AtanH3 q11EdgeS003G016082P03AtanH2 q11EdgeS003G016082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8ac747e43e27725c : q11EdgeS003G016082P03AtanH1 = N3.frac (1070925440520641746362010808206787174285806139393171731327022913416659192041440396554366772233) (((99 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G016082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P03AtanH1_exact : hsum (-q11EdgeS003G016082P03AtanDown ^ 2) 1 5 = q11EdgeS003G016082P03AtanH1 := by
  have hBridge1 : q11EdgeS003G016082P03AtanDown = N3.frac (-23341705345) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23341705345 : Int) * (-23341705345 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (544835208412801569025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G016082P03AtanDown * q11EdgeS003G016082P03AtanDown) = N3.frac (544835208412801569025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P03AtanDown ^ 2) = (q11EdgeS003G016082P03AtanDown * q11EdgeS003G016082P03AtanDown) := pow_two q11EdgeS003G016082P03AtanDown
  have hBridge8 : (q11EdgeS003G016082P03AtanDown ^ 2) = N3.frac (544835208412801569025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P03AtanDown ^ 2)) = N3.frac (-544835208412801569025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (544835208412801569025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P03AtanH1 = N3.frac (1070925440520641746362010808206787174285806139393171731327022913416659192041440396554366772233) (((99 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_8ac747e43e27725c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082P03AtanH2 = N3.frac (42485827939181785594190441890164185956807695207503839550774151313656019) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_670608ecc5ed0279
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-544835208412801569025 : Int) * (42485827939181785594190441890164185956807695207503839550774151313656019 : Int) * (((99 * 2 ^ 304 : Nat) : Int) : Int) = (-4629554983966907187728515273364494749369172462442609008859243842454134233601384310467042295 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082P03AtanDown ^ 2)) * q11EdgeS003G016082P03AtanH2) = N3.frac (-4629554983966907187728515273364494749369172462442609008859243842454134233601384310467042295) (((99 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 304 : Nat) : Int) + (-4629554983966907187728515273364494749369172462442609008859243842454134233601384310467042295 : Int) * 3) * (((99 * 2 ^ 304 : Nat) : Int) : Int) = (1070925440520641746362010808206787174285806139393171731327022913416659192041440396554366772233 : Int) * 3 * ((99 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G016082P03AtanDown ^ 2)) * q11EdgeS003G016082P03AtanH2)) = N3.frac (1070925440520641746362010808206787174285806139393171731327022913416659192041440396554366772233) (((99 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (1070925440520641746362010808206787174285806139393171731327022913416659192041440396554366772233 : Int) * ((99 * 2 ^ 304 : Nat) : Int) = (1070925440520641746362010808206787174285806139393171731327022913416659192041440396554366772233 : Int) * ((99 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G016082P03AtanDown ^ 2)) * q11EdgeS003G016082P03AtanH2)) = q11EdgeS003G016082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082P03AtanDown ^ 2) 1 4 q11EdgeS003G016082P03AtanH2 q11EdgeS003G016082P03AtanH1 q11EdgeS003G016082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f01f2869448970d5 : q11EdgeS003G016082P03AtanH0 = N3.frac (243216435454610204949648220991852863274535377204401568635784307641655201155537456897001076159923899540733903487140599) (((99 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G016082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P03AtanH0_exact : hsum (-q11EdgeS003G016082P03AtanDown ^ 2) 0 6 = q11EdgeS003G016082P03AtanH0 := by
  have hBridge1 : q11EdgeS003G016082P03AtanDown = N3.frac (-23341705345) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23341705345 : Int) * (-23341705345 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (544835208412801569025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G016082P03AtanDown * q11EdgeS003G016082P03AtanDown) = N3.frac (544835208412801569025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G016082P03AtanDown ^ 2) = (q11EdgeS003G016082P03AtanDown * q11EdgeS003G016082P03AtanDown) := pow_two q11EdgeS003G016082P03AtanDown
  have hBridge8 : (q11EdgeS003G016082P03AtanDown ^ 2) = N3.frac (544835208412801569025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G016082P03AtanDown ^ 2)) = N3.frac (-544835208412801569025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (544835208412801569025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G016082P03AtanH0 = N3.frac (243216435454610204949648220991852863274535377204401568635784307641655201155537456897001076159923899540733903487140599) (((99 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f01f2869448970d5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G016082P03AtanH1 = N3.frac (1070925440520641746362010808206787174285806139393171731327022913416659192041440396554366772233) (((99 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_8ac747e43e27725c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-544835208412801569025 : Int) * (1070925440520641746362010808206787174285806139393171731327022913416659192041440396554366772233 : Int) * (((99 * 2 ^ 380 : Nat) : Int) : Int) = (-583477885580635176328339627785747144395509531603382622145757797115202305601533761124696292176515986757107202882825 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G016082P03AtanDown ^ 2)) * q11EdgeS003G016082P03AtanH1) = N3.frac (-583477885580635176328339627785747144395509531603382622145757797115202305601533761124696292176515986757107202882825) (((99 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 380 : Nat) : Int) + (-583477885580635176328339627785747144395509531603382622145757797115202305601533761124696292176515986757107202882825 : Int) * 1) * (((99 * 2 ^ 380 : Nat) : Int) : Int) = (243216435454610204949648220991852863274535377204401568635784307641655201155537456897001076159923899540733903487140599 : Int) * 1 * ((99 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G016082P03AtanDown ^ 2)) * q11EdgeS003G016082P03AtanH1)) = N3.frac (243216435454610204949648220991852863274535377204401568635784307641655201155537456897001076159923899540733903487140599) (((99 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (243216435454610204949648220991852863274535377204401568635784307641655201155537456897001076159923899540733903487140599 : Int) * ((99 * 2 ^ 380 : Nat) : Int) = (243216435454610204949648220991852863274535377204401568635784307641655201155537456897001076159923899540733903487140599 : Int) * ((99 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G016082P03AtanDown ^ 2)) * q11EdgeS003G016082P03AtanH1)) = q11EdgeS003G016082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G016082P03AtanDown ^ 2) 0 5 q11EdgeS003G016082P03AtanH1 q11EdgeS003G016082P03AtanH0 q11EdgeS003G016082P03AtanH1_exact hBridge33
theorem q11EdgeS003G016082P03AtanP0_exact : (q11EdgeS003G016082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G016082P03AtanP0 := by
  have hBridge1 : q11EdgeS003G016082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G016082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d9a82340d6e15802 : q11EdgeS003G016082P03AtanP1 = N3.frac (544835208412801569025) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G016082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P03AtanP1_exact : (q11EdgeS003G016082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G016082P03AtanP1 := by
  have hBridge1 : q11EdgeS003G016082P03AtanP1 = N3.frac (544835208412801569025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d9a82340d6e15802
  have hBridge2 : q11EdgeS003G016082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G016082P03AtanDown = N3.frac (-23341705345) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23341705345 : Int) * (-23341705345 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (544835208412801569025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G016082P03AtanDown * q11EdgeS003G016082P03AtanDown) = N3.frac (544835208412801569025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P03AtanDown ^ 2) = (q11EdgeS003G016082P03AtanDown * q11EdgeS003G016082P03AtanDown) := pow_two q11EdgeS003G016082P03AtanDown
  have hBridge10 : (q11EdgeS003G016082P03AtanDown ^ 2) = N3.frac (544835208412801569025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (544835208412801569025 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (544835208412801569025 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P03AtanP0 * (q11EdgeS003G016082P03AtanDown ^ 2)) = N3.frac (544835208412801569025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (544835208412801569025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (544835208412801569025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082P03AtanP0 * (q11EdgeS003G016082P03AtanDown ^ 2)) = q11EdgeS003G016082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P03AtanDown ^ 2) 0 q11EdgeS003G016082P03AtanP0 q11EdgeS003G016082P03AtanP1 q11EdgeS003G016082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1e0049031c6cc41f : q11EdgeS003G016082P03AtanP2 = N3.frac (296845404326220921615329599789501839450625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G016082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P03AtanP2_exact : (q11EdgeS003G016082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G016082P03AtanP2 := by
  have hBridge1 : q11EdgeS003G016082P03AtanP2 = N3.frac (296845404326220921615329599789501839450625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1e0049031c6cc41f
  have hBridge2 : q11EdgeS003G016082P03AtanP1 = N3.frac (544835208412801569025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d9a82340d6e15802
  have hBridge3 : q11EdgeS003G016082P03AtanDown = N3.frac (-23341705345) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23341705345 : Int) * (-23341705345 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (544835208412801569025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G016082P03AtanDown * q11EdgeS003G016082P03AtanDown) = N3.frac (544835208412801569025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P03AtanDown ^ 2) = (q11EdgeS003G016082P03AtanDown * q11EdgeS003G016082P03AtanDown) := pow_two q11EdgeS003G016082P03AtanDown
  have hBridge10 : (q11EdgeS003G016082P03AtanDown ^ 2) = N3.frac (544835208412801569025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (544835208412801569025 : Int) * (544835208412801569025 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (296845404326220921615329599789501839450625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P03AtanP1 * (q11EdgeS003G016082P03AtanDown ^ 2)) = N3.frac (296845404326220921615329599789501839450625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (296845404326220921615329599789501839450625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (296845404326220921615329599789501839450625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082P03AtanP1 * (q11EdgeS003G016082P03AtanDown ^ 2)) = q11EdgeS003G016082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P03AtanDown ^ 2) 1 q11EdgeS003G016082P03AtanP1 q11EdgeS003G016082P03AtanP2 q11EdgeS003G016082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_663fe254dfb41e1f : q11EdgeS003G016082P03AtanP3 = N3.frac (161731827732458924345964317881459587199095546653341644016890625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G016082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P03AtanP3_exact : (q11EdgeS003G016082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G016082P03AtanP3 := by
  have hBridge1 : q11EdgeS003G016082P03AtanP3 = N3.frac (161731827732458924345964317881459587199095546653341644016890625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_663fe254dfb41e1f
  have hBridge2 : q11EdgeS003G016082P03AtanP2 = N3.frac (296845404326220921615329599789501839450625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1e0049031c6cc41f
  have hBridge3 : q11EdgeS003G016082P03AtanDown = N3.frac (-23341705345) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23341705345 : Int) * (-23341705345 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (544835208412801569025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G016082P03AtanDown * q11EdgeS003G016082P03AtanDown) = N3.frac (544835208412801569025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P03AtanDown ^ 2) = (q11EdgeS003G016082P03AtanDown * q11EdgeS003G016082P03AtanDown) := pow_two q11EdgeS003G016082P03AtanDown
  have hBridge10 : (q11EdgeS003G016082P03AtanDown ^ 2) = N3.frac (544835208412801569025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (296845404326220921615329599789501839450625 : Int) * (544835208412801569025 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (161731827732458924345964317881459587199095546653341644016890625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P03AtanP2 * (q11EdgeS003G016082P03AtanDown ^ 2)) = N3.frac (161731827732458924345964317881459587199095546653341644016890625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (161731827732458924345964317881459587199095546653341644016890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (161731827732458924345964317881459587199095546653341644016890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082P03AtanP2 * (q11EdgeS003G016082P03AtanDown ^ 2)) = q11EdgeS003G016082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P03AtanDown ^ 2) 2 q11EdgeS003G016082P03AtanP2 q11EdgeS003G016082P03AtanP3 q11EdgeS003G016082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_63fd4e571979e501 : q11EdgeS003G016082P03AtanP4 = N3.frac (88117194069597578646729784984900995883343741125662545232394077594670453601812890625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G016082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P03AtanP4_exact : (q11EdgeS003G016082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G016082P03AtanP4 := by
  have hBridge1 : q11EdgeS003G016082P03AtanP4 = N3.frac (88117194069597578646729784984900995883343741125662545232394077594670453601812890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_63fd4e571979e501
  have hBridge2 : q11EdgeS003G016082P03AtanP3 = N3.frac (161731827732458924345964317881459587199095546653341644016890625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_663fe254dfb41e1f
  have hBridge3 : q11EdgeS003G016082P03AtanDown = N3.frac (-23341705345) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23341705345 : Int) * (-23341705345 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (544835208412801569025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G016082P03AtanDown * q11EdgeS003G016082P03AtanDown) = N3.frac (544835208412801569025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P03AtanDown ^ 2) = (q11EdgeS003G016082P03AtanDown * q11EdgeS003G016082P03AtanDown) := pow_two q11EdgeS003G016082P03AtanDown
  have hBridge10 : (q11EdgeS003G016082P03AtanDown ^ 2) = N3.frac (544835208412801569025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (161731827732458924345964317881459587199095546653341644016890625 : Int) * (544835208412801569025 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (88117194069597578646729784984900995883343741125662545232394077594670453601812890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P03AtanP3 * (q11EdgeS003G016082P03AtanDown ^ 2)) = N3.frac (88117194069597578646729784984900995883343741125662545232394077594670453601812890625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (88117194069597578646729784984900995883343741125662545232394077594670453601812890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (88117194069597578646729784984900995883343741125662545232394077594670453601812890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082P03AtanP3 * (q11EdgeS003G016082P03AtanDown ^ 2)) = q11EdgeS003G016082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P03AtanDown ^ 2) 3 q11EdgeS003G016082P03AtanP3 q11EdgeS003G016082P03AtanP4 q11EdgeS003G016082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e8af5bf96e877145 : q11EdgeS003G016082P03AtanP5 = N3.frac (48009349795660479208297686437754702378476747966627869169587753968867724767795636665389948834470712890625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G016082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P03AtanP5_exact : (q11EdgeS003G016082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G016082P03AtanP5 := by
  have hBridge1 : q11EdgeS003G016082P03AtanP5 = N3.frac (48009349795660479208297686437754702378476747966627869169587753968867724767795636665389948834470712890625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e8af5bf96e877145
  have hBridge2 : q11EdgeS003G016082P03AtanP4 = N3.frac (88117194069597578646729784984900995883343741125662545232394077594670453601812890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_63fd4e571979e501
  have hBridge3 : q11EdgeS003G016082P03AtanDown = N3.frac (-23341705345) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23341705345 : Int) * (-23341705345 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (544835208412801569025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G016082P03AtanDown * q11EdgeS003G016082P03AtanDown) = N3.frac (544835208412801569025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P03AtanDown ^ 2) = (q11EdgeS003G016082P03AtanDown * q11EdgeS003G016082P03AtanDown) := pow_two q11EdgeS003G016082P03AtanDown
  have hBridge10 : (q11EdgeS003G016082P03AtanDown ^ 2) = N3.frac (544835208412801569025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (88117194069597578646729784984900995883343741125662545232394077594670453601812890625 : Int) * (544835208412801569025 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (48009349795660479208297686437754702378476747966627869169587753968867724767795636665389948834470712890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P03AtanP4 * (q11EdgeS003G016082P03AtanDown ^ 2)) = N3.frac (48009349795660479208297686437754702378476747966627869169587753968867724767795636665389948834470712890625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48009349795660479208297686437754702378476747966627869169587753968867724767795636665389948834470712890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (48009349795660479208297686437754702378476747966627869169587753968867724767795636665389948834470712890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082P03AtanP4 * (q11EdgeS003G016082P03AtanDown ^ 2)) = q11EdgeS003G016082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P03AtanDown ^ 2) 4 q11EdgeS003G016082P03AtanP4 q11EdgeS003G016082P03AtanP5 q11EdgeS003G016082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d88cd7798dae072e : q11EdgeS003G016082P03AtanP6 = N3.frac (26157184101681769610351254269601537084138077841468373107712593939379120999122955190908051780359998220005933411660293212890625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G016082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P03AtanP6_exact : (q11EdgeS003G016082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G016082P03AtanP6 := by
  have hBridge1 : q11EdgeS003G016082P03AtanP6 = N3.frac (26157184101681769610351254269601537084138077841468373107712593939379120999122955190908051780359998220005933411660293212890625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_d88cd7798dae072e
  have hBridge2 : q11EdgeS003G016082P03AtanP5 = N3.frac (48009349795660479208297686437754702378476747966627869169587753968867724767795636665389948834470712890625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e8af5bf96e877145
  have hBridge3 : q11EdgeS003G016082P03AtanDown = N3.frac (-23341705345) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23341705345 : Int) * (-23341705345 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (544835208412801569025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G016082P03AtanDown * q11EdgeS003G016082P03AtanDown) = N3.frac (544835208412801569025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G016082P03AtanDown ^ 2) = (q11EdgeS003G016082P03AtanDown * q11EdgeS003G016082P03AtanDown) := pow_two q11EdgeS003G016082P03AtanDown
  have hBridge10 : (q11EdgeS003G016082P03AtanDown ^ 2) = N3.frac (544835208412801569025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48009349795660479208297686437754702378476747966627869169587753968867724767795636665389948834470712890625 : Int) * (544835208412801569025 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (26157184101681769610351254269601537084138077841468373107712593939379120999122955190908051780359998220005933411660293212890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G016082P03AtanP5 * (q11EdgeS003G016082P03AtanDown ^ 2)) = N3.frac (26157184101681769610351254269601537084138077841468373107712593939379120999122955190908051780359998220005933411660293212890625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26157184101681769610351254269601537084138077841468373107712593939379120999122955190908051780359998220005933411660293212890625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (26157184101681769610351254269601537084138077841468373107712593939379120999122955190908051780359998220005933411660293212890625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G016082P03AtanP5 * (q11EdgeS003G016082P03AtanDown ^ 2)) = q11EdgeS003G016082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G016082P03AtanDown ^ 2) 5 q11EdgeS003G016082P03AtanP5 q11EdgeS003G016082P03AtanP6 q11EdgeS003G016082P03AtanP5_exact hBridge19
def q11EdgeS003G016082P03AtanSeries : QI := ⟨((-5576330739378350937240763864456823566288766562774318240658936128116702500153311716212038743603586453413374116000257295611710055947450406168546195282915 : Rat) / (1287 * 2 ^ 494)), ((-5576330739318361795647759953967786669981703187259380454847561608906767799062894452522262270710403369782589095816326139841639483703441532029356810953757 : Rat) / (1287 * 2 ^ 494))⟩
def q11EdgeS003G016082P03AtanShifted : QI := ⟨((5030439071978307973563233111316271398011417304553473035157205084681234106020069049148737042089876251626149710228561599960279040910585945401231572244314914024308901313 : Rat) / (613689422607421875 * 2 ^ 494)), ((5030439072006913025426262395316839717399643026215146957321448588013004627704929463844664115576840281121864154965835585627737954747667940766894786387048882831464299071 : Rat) / (613689422607421875 * 2 ^ 494))⟩
def q11EdgeS003G016082P03AtanPositive : QI := ⟨((44274039816974124731742593927161979297220782023387682085793976365755540663941750458260507623839382954278107589873485905090535683781198689615097613259963351208108262849 : Rat) / (613689422607421875 * 2 ^ 494)), ((44274039817002729783762564241797574257303856012031535892157377908525194696218631771668850846852168794441588985963990912901849959350829525748981200242511539671091608127 : Rat) / (613689422607421875 * 2 ^ 494))⟩
def q11EdgeS003G016082P03AtanValue : QI := ⟨((775447653657 : Rat) / 549755813888), ((387723826829 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_86c5e1468ea0c0cb : q11EdgeS003G016082P03AtanSeries.lo = N3.frac (-5576330739378350937240763864456823566288766562774318240658936128116702500153311716212038743603586453413374116000257295611710055947450406168546195282915) (((1287 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G016082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2d6ba57e29e9042a : q11EdgeS003G016082P03AtanSeries.hi = N3.frac (-5576330739318361795647759953967786669981703187259380454847561608906767799062894452522262270710403369782589095816326139841639483703441532029356810953757) (((1287 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G016082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P03AtanSeries_exact : atser q11EdgeS003G016082P03AtanRatio = q11EdgeS003G016082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G016082P03AtanRatio q11EdgeS003G016082P03AtanDown q11EdgeS003G016082P03AtanUp q11EdgeS003G016082P03AtanH0 q11EdgeS003G016082P03AtanP6 q11EdgeS003G016082P03AtanSeries
    q11EdgeS003G016082P03AtanDown_exact q11EdgeS003G016082P03AtanUp_exact q11EdgeS003G016082P03AtanH0_exact q11EdgeS003G016082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082P03AtanDown = N3.frac (-23341705345) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G016082P03AtanUp = N3.frac (-93366821379) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G016082P03AtanH0 = N3.frac (243216435454610204949648220991852863274535377204401568635784307641655201155537456897001076159923899540733903487140599) (((99 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f01f2869448970d5
  have hBridge7 : q11EdgeS003G016082P03AtanP6 = N3.frac (26157184101681769610351254269601537084138077841468373107712593939379120999122955190908051780359998220005933411660293212890625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_d88cd7798dae072e
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-23341705345 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23341705344 rfl
  have hBridge11 : q11EdgeS003G016082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (-23341705345 : Int) * (243216435454610204949648220991852863274535377204401568635784307641655201155537456897001076159923899540733903487140599 : Int) * (((99 * 2 ^ 418 : Nat) : Int) : Int) = (-5677086371442722525764749335795273180148776616483571252152270931946347553459258834000437133872847760703191600248503858444801655 : Int) * 274877906944 * ((99 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G016082P03AtanDown * q11EdgeS003G016082P03AtanH0) = N3.frac (-5677086371442722525764749335795273180148776616483571252152270931946347553459258834000437133872847760703191600248503858444801655) (((99 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G016082P03AtanDown) = N3.frac (23341705345) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-23341705345) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (23341705345 : Int) * (26157184101681769610351254269601537084138077841468373107712593939379120999122955190908051780359998220005933411660293212890625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (610553283956374385202994439112212269177041486270228387216749314678620234606630023491813967645165736476102981846665151411596324462890625 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G016082P03AtanDown) * q11EdgeS003G016082P03AtanP6) = N3.frac (610553283956374385202994439112212269177041486270228387216749314678620234606630023491813967645165736476102981846665151411596324462890625) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (610553283956374385202994439112212269177041486270228387216749314678620234606630023491813967645165736476102981846665151411596324462890625 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (610553283956374385202994439112212269177041486270228387216749314678620234606630023491813967645165736476102981846665151411596324462890625 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G016082P03AtanDown) * q11EdgeS003G016082P03AtanP6) / (13 : Rat)) = N3.frac (610553283956374385202994439112212269177041486270228387216749314678620234606630023491813967645165736476102981846665151411596324462890625) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((99 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt33 : ((-5677086371442722525764749335795273180148776616483571252152270931946347553459258834000437133872847760703191600248503858444801655 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (610553283956374385202994439112212269177041486270228387216749314678620234606630023491813967645165736476102981846665151411596324462890625 : Int) * ((99 * 2 ^ 418 : Nat) : Int)) * (((1287 * 2 ^ 494 : Nat) : Int) : Int) = (-5576330739378350937240763864456823566288766562774318240658936128116702500153311716212038743603586453413374116000257295611710055947450406168546195282915 : Int) * ((99 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G016082P03AtanDown * q11EdgeS003G016082P03AtanH0) - (((-q11EdgeS003G016082P03AtanDown) * q11EdgeS003G016082P03AtanP6) / (13 : Rat))) = N3.frac (-5576330739378350937240763864456823566288766562774318240658936128116702500153311716212038743603586453413374116000257295611710055947450406168546195282915) (((1287 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((99 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt38 : ((-5677086371442722525764749335795273180148776616483571252152270931946347553459258834000437133872847760703191600248503858444801655 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (610553283956374385202994439112212269177041486270228387216749314678620234606630023491813967645165736476102981846665151411596324462890625 : Int) * ((99 * 2 ^ 418 : Nat) : Int)) * (((1287 * 2 ^ 494 : Nat) : Int) : Int) = (-5576330739378230047690540502328553373389822344745021186444654622896033583789005349405586630858935074247780373184435027221304416247470910096302542939165 : Int) * ((99 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G016082P03AtanDown * q11EdgeS003G016082P03AtanH0) + (((-q11EdgeS003G016082P03AtanDown) * q11EdgeS003G016082P03AtanP6) / (13 : Rat))) = N3.frac (-5576330739378230047690540502328553373389822344745021186444654622896033583789005349405586630858935074247780373184435027221304416247470910096302542939165) (((1287 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-93366821379 : Int) * 274877906944 - (-23341705345 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS003G016082P03AtanUp - q11EdgeS003G016082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt48 : ((-5576330739378230047690540502328553373389822344745021186444654622896033583789005349405586630858935074247780373184435027221304416247470910096302542939165 : Int) * 1099511627776 + (1 : Int) * ((1287 * 2 ^ 494 : Nat) : Int)) * (((1287 * 2 ^ 494 : Nat) : Int) : Int) = (-5576330739318361795647759953967786669981703187259380454847561608906767799062894452522262270710403369782589095816326139841639483703441532029356810953757 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G016082P03AtanDown * q11EdgeS003G016082P03AtanH0) + (((-q11EdgeS003G016082P03AtanDown) * q11EdgeS003G016082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G016082P03AtanUp - q11EdgeS003G016082P03AtanDown)) = N3.frac (-5576330739318361795647759953967786669981703187259380454847561608906767799062894452522262270710403369782589095816326139841639483703441532029356810953757) (((1287 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G016082P03AtanSeries.lo = N3.frac (-5576330739378350937240763864456823566288766562774318240658936128116702500153311716212038743603586453413374116000257295611710055947450406168546195282915) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_86c5e1468ea0c0cb
  have hBridge53 : q11EdgeS003G016082P03AtanSeries.hi = N3.frac (-5576330739318361795647759953967786669981703187259380454847561608906767799062894452522262270710403369782589095816326139841639483703441532029356810953757) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2d6ba57e29e9042a
  have hInt54 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt55 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt56 : (-5576330739378350937240763864456823566288766562774318240658936128116702500153311716212038743603586453413374116000257295611710055947450406168546195282915 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) = (-5576330739378350937240763864456823566288766562774318240658936128116702500153311716212038743603586453413374116000257295611710055947450406168546195282915 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G016082P03AtanDown * q11EdgeS003G016082P03AtanH0) - (((-q11EdgeS003G016082P03AtanDown) * q11EdgeS003G016082P03AtanP6) / (13 : Rat))) = q11EdgeS003G016082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt59 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt60 : (-5576330739318361795647759953967786669981703187259380454847561608906767799062894452522262270710403369782589095816326139841639483703441532029356810953757 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) = (-5576330739318361795647759953967786669981703187259380454847561608906767799062894452522262270710403369782589095816326139841639483703441532029356810953757 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G016082P03AtanDown * q11EdgeS003G016082P03AtanH0) + (((-q11EdgeS003G016082P03AtanDown) * q11EdgeS003G016082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G016082P03AtanUp - q11EdgeS003G016082P03AtanDown)) = q11EdgeS003G016082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_79932afee2881d5b : q11EdgeS003G016082P03AtanShifted.lo = N3.frac (5030439071978307973563233111316271398011417304553473035157205084681234106020069049148737042089876251626149710228561599960279040910585945401231572244314914024308901313) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G016082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_87b019741a915e1f : q11EdgeS003G016082P03AtanShifted.hi = N3.frac (5030439072006913025426262395316839717399643026215146957321448588013004627704929463844664115576840281121864154965835585627737954747667940766894786387048882831464299071) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G016082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P03AtanShifted_exact : atanS q11EdgeS003G016082P03AtanReduced = q11EdgeS003G016082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G016082P03AtanReduced q11EdgeS003G016082P03AtanRatio q11EdgeS003G016082P03AtanIndex q11EdgeS003G016082P03AtanSeries q11EdgeS003G016082P03AtanShifted
    q11EdgeS003G016082P03AtanIndex_exact q11EdgeS003G016082P03AtanRatio_exact q11EdgeS003G016082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G016082P03AtanSeries.lo = N3.frac (-5576330739378350937240763864456823566288766562774318240658936128116702500153311716212038743603586453413374116000257295611710055947450406168546195282915) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_86c5e1468ea0c0cb
  have hBridge9 : q11EdgeS003G016082P03AtanSeries.hi = N3.frac (-5576330739318361795647759953967786669981703187259380454847561608906767799062894452522262270710403369782589095816326139841639483703441532029356810953757) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2d6ba57e29e9042a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt12 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) + (-5576330739378350937240763864456823566288766562774318240658936128116702500153311716212038743603586453413374116000257295611710055947450406168546195282915 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (5030439071978307973563233111316271398011417304553473035157205084681234106020069049148737042089876251626149710228561599960279040910585945401231572244314914024308901313 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G016082P03AtanSeries.lo) = N3.frac (5030439071978307973563233111316271398011417304553473035157205084681234106020069049148737042089876251626149710228561599960279040910585945401231572244314914024308901313) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt17 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) + (-5576330739318361795647759953967786669981703187259380454847561608906767799062894452522262270710403369782589095816326139841639483703441532029356810953757 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (5030439072006913025426262395316839717399643026215146957321448588013004627704929463844664115576840281121864154965835585627737954747667940766894786387048882831464299071 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G016082P03AtanSeries.hi) = N3.frac (5030439072006913025426262395316839717399643026215146957321448588013004627704929463844664115576840281121864154965835585627737954747667940766894786387048882831464299071) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G016082P03AtanShifted.lo = N3.frac (5030439071978307973563233111316271398011417304553473035157205084681234106020069049148737042089876251626149710228561599960279040910585945401231572244314914024308901313) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_79932afee2881d5b
  have hBridge21 : q11EdgeS003G016082P03AtanShifted.hi = N3.frac (5030439072006913025426262395316839717399643026215146957321448588013004627704929463844664115576840281121864154965835585627737954747667940766894786387048882831464299071) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_87b019741a915e1f
  have hInt22 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (5030439071978307973563233111316271398011417304553473035157205084681234106020069049148737042089876251626149710228561599960279040910585945401231572244314914024308901313 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (5030439071978307973563233111316271398011417304553473035157205084681234106020069049148737042089876251626149710228561599960279040910585945401231572244314914024308901313 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G016082P03AtanSeries.lo) = q11EdgeS003G016082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (5030439072006913025426262395316839717399643026215146957321448588013004627704929463844664115576840281121864154965835585627737954747667940766894786387048882831464299071 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (5030439072006913025426262395316839717399643026215146957321448588013004627704929463844664115576840281121864154965835585627737954747667940766894786387048882831464299071 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G016082P03AtanSeries.hi) = q11EdgeS003G016082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G016082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_8d4f3214bb78ff22 : q11EdgeS003G016082P03AtanPositive.lo = N3.frac (44274039816974124731742593927161979297220782023387682085793976365755540663941750458260507623839382954278107589873485905090535683781198689615097613259963351208108262849) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G016082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bb01e4171f10f646 : q11EdgeS003G016082P03AtanPositive.hi = N3.frac (44274039817002729783762564241797574257303856012031535892157377908525194696218631771668850846852168794441588985963990912901849959350829525748981200242511539671091608127) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G016082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G016082P03AtanPositive_exact : atanP q11EdgeS003G016082P03AtanMagnitude = q11EdgeS003G016082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G016082P03AtanMagnitude q11EdgeS003G016082P03AtanReduced q11EdgeS003G016082P03AtanShifted q11EdgeS003G016082P03AtanPositive
    q11EdgeS003G016082P03AtanReduced_exact q11EdgeS003G016082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082P03AtanMagnitude = N3.frac (34556790551728714191) (5586161951562500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5586161951562500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5586161951562499999 rfl
  have hInt7 : (1 : Int) * 5586161951562500000 < (34556790551728714191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28970628600166214190 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G016082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G016082P03AtanShifted.lo = N3.frac (5030439071978307973563233111316271398011417304553473035157205084681234106020069049148737042089876251626149710228561599960279040910585945401231572244314914024308901313) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_79932afee2881d5b
  have hBridge24 : q11EdgeS003G016082P03AtanShifted.hi = N3.frac (5030439072006913025426262395316839717399643026215146957321448588013004627704929463844664115576840281121864154965835585627737954747667940766894786387048882831464299071) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_87b019741a915e1f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) - (5030439072006913025426262395316839717399643026215146957321448588013004627704929463844664115576840281121864154965835585627737954747667940766894786387048882831464299071 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (44274039816974124731742593927161979297220782023387682085793976365755540663941750458260507623839382954278107589873485905090535683781198689615097613259963351208108262849 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G016082P03AtanShifted.hi) = N3.frac (44274039816974124731742593927161979297220782023387682085793976365755540663941750458260507623839382954278107589873485905090535683781198689615097613259963351208108262849) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) - (5030439071978307973563233111316271398011417304553473035157205084681234106020069049148737042089876251626149710228561599960279040910585945401231572244314914024308901313 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (44274039817002729783762564241797574257303856012031535892157377908525194696218631771668850846852168794441588985963990912901849959350829525748981200242511539671091608127 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G016082P03AtanShifted.lo) = N3.frac (44274039817002729783762564241797574257303856012031535892157377908525194696218631771668850846852168794441588985963990912901849959350829525748981200242511539671091608127) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G016082P03AtanPositive.lo = N3.frac (44274039816974124731742593927161979297220782023387682085793976365755540663941750458260507623839382954278107589873485905090535683781198689615097613259963351208108262849) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8d4f3214bb78ff22
  have hBridge46 : q11EdgeS003G016082P03AtanPositive.hi = N3.frac (44274039817002729783762564241797574257303856012031535892157377908525194696218631771668850846852168794441588985963990912901849959350829525748981200242511539671091608127) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bb01e4171f10f646
  have hInt47 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (44274039816974124731742593927161979297220782023387682085793976365755540663941750458260507623839382954278107589873485905090535683781198689615097613259963351208108262849 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (44274039816974124731742593927161979297220782023387682085793976365755540663941750458260507623839382954278107589873485905090535683781198689615097613259963351208108262849 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G016082P03AtanShifted.hi) = q11EdgeS003G016082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (44274039817002729783762564241797574257303856012031535892157377908525194696218631771668850846852168794441588985963990912901849959350829525748981200242511539671091608127 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (44274039817002729783762564241797574257303856012031535892157377908525194696218631771668850846852168794441588985963990912901849959350829525748981200242511539671091608127 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G016082P03AtanShifted.lo) = q11EdgeS003G016082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G016082P03AtanValue_exact : atanI q11EdgeS003G016082P03AtanArgument = q11EdgeS003G016082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G016082P03AtanArgument q11EdgeS003G016082P03AtanMagnitude q11EdgeS003G016082P03AtanPositive q11EdgeS003G016082P03AtanValue
    q11EdgeS003G016082P03AtanMagnitude_exact q11EdgeS003G016082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082P03AtanArgument = N3.frac (34556790551728714191) (5586161951562500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5586161951562500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5586161951562499999 rfl
  have hInt7 : (0 : Int) * 5586161951562500000 ≤ (34556790551728714191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34556790551728714191 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G016082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G016082P03AtanPositive.lo = N3.frac (44274039816974124731742593927161979297220782023387682085793976365755540663941750458260507623839382954278107589873485905090535683781198689615097613259963351208108262849) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8d4f3214bb78ff22
  have hBridge10 : q11EdgeS003G016082P03AtanPositive.hi = N3.frac (44274039817002729783762564241797574257303856012031535892157377908525194696218631771668850846852168794441588985963990912901849959350829525748981200242511539671091608127) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bb01e4171f10f646
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1550895307314 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) ≤ (44274039816974124731742593927161979297220782023387682085793976365755540663941750458260507623839382954278107589873485905090535683781198689615097613259963351208108262849 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3550900068406482300802063768806484576653437389844682306925034240355348010734768323275003907169788949062725460770138270212356284697367632541993880931092214739657293824 rfl
  have hInt13 : (44274039816974124731742593927161979297220782023387682085793976365755540663941750458260507623839382954278107589873485905090535683781198689615097613259963351208108262849 : Int) * 1099511627776 < ((1550895307314 : Int)+1) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 27837306058598845838167589627629492263178170497732019811479145502127881894429593810278386363476415479708346885739629883431718283265476298623595623068907785260342706175 rfl
  have hBridge14 : (rdn q11EdgeS003G016082P03AtanPositive.lo) = N3.frac (1550895307314) 1099511627776 := root129_rdn_cert (1550895307314 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1550895307316 : Int)-1) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) < (44274039817002729783762564241797574257303856012031535892157377908525194696218631771668850846852168794441588985963990912901849959350829525748981200242511539671091608127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3614281250495871666014301203532933176470466874665117471492842942987934543934677903807955615156772286855816870758124318039311985704785093047647178225933702531280535551 rfl
  have hInt17 : (44274039817002729783762564241797574257303856012031535892157377908525194696218631771668850846852168794441588985963990912901849959350829525748981200242511539671091608127 : Int) * 1099511627776 ≤ (1550895307316 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 27773924876509456472955352192903043663361141012911584646911336799495295361229684229745434655489432141915255475751643835604762582258058838117942325774066297468719464448 rfl
  have hBridge18 : (rup q11EdgeS003G016082P03AtanPositive.hi) = N3.frac (1550895307316) 1099511627776 := root129_rup_cert (1550895307316 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G016082P03AtanValue.lo = N3.frac (775447653657) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G016082P03AtanValue.hi = N3.frac (387723826829) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1550895307314 : Int) * 549755813888 = (775447653657 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G016082P03AtanPositive.lo) = q11EdgeS003G016082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1550895307316 : Int) * 274877906944 = (387723826829 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G016082P03AtanPositive.hi) = q11EdgeS003G016082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G016082P03 : EV := ⟨⟨((-195359127749 : Rat) / 549755813888), ((-390718255487 : Rat) / 1099511627776)⟩, ⟨((39033185069 : Rat) / 68719476736), ((624530961109 : Rat) / 1099511627776)⟩, ⟨((775447653657 : Rat) / 549755813888), ((387723826829 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G016082P03AtU_exact : edge q11EdgeS003G016082P03U q11EdgeS003G016082Y = q11EdgeS003G016082P03 := by
  refine q11Edge082_exact q11EdgeS003G016082P03U q11EdgeS003G016082Y q11EdgeS003G016082P03LogArgument q11EdgeS003G016082P03AtanArgument q11EdgeS003G016082P03LogValue q11EdgeS003G016082P03AtanValue q11EdgeS003G016082P03
    q11EdgeS003G016082P03LogArgument_exact q11EdgeS003G016082P03AtanArgument_exact q11EdgeS003G016082P03LogValue_exact q11EdgeS003G016082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G016082P03U = N3.frac (34556790551728714191) (19835917438430451250) := rfl
  have hBridge5 : q11EdgeS003G016082Y = N3.frac (4468929561250000) (15868733950744361) := rfl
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
  have hInt17 : 0 < (19835917438430451250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19835917438430451249 rfl
  have hInt18 : (0 : Int) * 19835917438430451250 ≤ (34556790551728714191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34556790551728714191 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G016082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15868733950744361 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15868733950744360 rfl
  have hInt22 : (0 : Int) * 15868733950744361 ≤ (4468929561250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4468929561250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G016082P03LogValue.lo = N3.frac (39033185069) (34359738368) := rfl
  have hBridge25 : q11EdgeS003G016082P03LogValue.hi = N3.frac (624530961109) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (39033185069 : Int) * (68719476736 : Int) = (39033185069 : Int) * 2 * 34359738368 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P03LogValue.lo) = N3.frac (39033185069) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (624530961109 : Int) * (1099511627776 : Int) = (624530961109 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P03LogValue.hi) = N3.frac (624530961109) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G016082P03AtanValue.lo = N3.frac (775447653657) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G016082P03AtanValue.hi = N3.frac (387723826829) (274877906944) := rfl
  have hInt38 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((39033185069 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-29686291667 : Int) * 68719476736 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P03LogValue.lo) - (1 : Rat)) = N3.frac (-29686291667) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19835917438430451250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1363113866947438107028357120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34556790551728714191 : Int) * (-29686291667 : Int) * (1363113866947438107028357120000 : Int) = (-1025862963394048460532907946397 : Int) * 19835917438430451250 * 68719476736 := rfl
  have hBridge47 : (q11EdgeS003G016082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P03LogValue.lo) - (1 : Rat))) = N3.frac (-1025862963394048460532907946397) (1363113866947438107028357120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (545245546778975242811342848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4468929561250000 : Int) * (775447653657 : Int) * (545245546778975242811342848 : Int) = (216588808914357435499453125 : Int) * 15868733950744361 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G016082Y * q11EdgeS003G016082P03AtanValue.lo) = N3.frac (216588808914357435499453125) (545245546778975242811342848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1363113866947438107028357120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (545245546778975242811342848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1363113866947438107028357120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1025862963394048460532907946397 : Int) * 545245546778975242811342848 + (216588808914357435499453125 : Int) * 1363113866947438107028357120000) * (1363113866947438107028357120000 : Int) = (-484390941108154871784275133897 : Int) * 1363113866947438107028357120000 * 545245546778975242811342848 := rfl
  have hBridge57 : ((q11EdgeS003G016082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082P03AtanValue.lo)) = N3.frac (-484390941108154871784275133897) (1363113866947438107028357120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((624530961109 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-474980666667 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P03LogValue.hi) - (1 : Rat)) = N3.frac (-474980666667) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19835917438430451250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (21809821871159009712453713920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34556790551728714191 : Int) * (-474980666667 : Int) * (21809821871159009712453713920000 : Int) = (-16413807414131991415767883571397 : Int) * 19835917438430451250 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G016082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P03LogValue.hi) - (1 : Rat))) = N3.frac (-16413807414131991415767883571397) (21809821871159009712453713920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15868733950744361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (272622773389487621405671424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4468929561250000 : Int) * (387723826829 : Int) * (272622773389487621405671424 : Int) = (108294404457318371798515625 : Int) * 15868733950744361 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G016082Y * q11EdgeS003G016082P03AtanValue.hi) = N3.frac (108294404457318371798515625) (272622773389487621405671424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (21809821871159009712453713920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (272622773389487621405671424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (21809821871159009712453713920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-16413807414131991415767883571397 : Int) * 272622773389487621405671424 + (108294404457318371798515625 : Int) * 21809821871159009712453713920000) * (21809821871159009712453713920000 : Int) = (-7750255057546521671886633571397 : Int) * 21809821871159009712453713920000 * 272622773389487621405671424 := rfl
  have hBridge77 : ((q11EdgeS003G016082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082P03AtanValue.hi)) = N3.frac (-7750255057546521671886633571397) (21809821871159009712453713920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1363113866947438107028357120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-390718255498 : Int) * 1363113866947438107028357120000 ≤ (-484390941108154871784275133897 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1059983295014180752016621436928 rfl
  have hInt80 : (-484390941108154871784275133897 : Int) * 1099511627776 < ((-390718255498 : Int)+1) * 1363113866947438107028357120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303130571933257355011735683071 rfl
  have hBridge81 : (rdn ((q11EdgeS003G016082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082P03AtanValue.lo))) = N3.frac (-390718255498) 1099511627776 := root129_rdn_cert (-390718255498 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (21809821871159009712453713920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-390718255487 : Int)-1) * 21809821871159009712453713920000 < (-7750255057546521671886633571397 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1123579200630155745458208636927 rfl
  have hInt84 : (-7750255057546521671886633571397 : Int) * 1099511627776 ≤ (-390718255487 : Int) * 21809821871159009712453713920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20686242670528853966995505283072 rfl
  have hBridge85 : (rup ((q11EdgeS003G016082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082P03AtanValue.hi))) = N3.frac (-390718255487) 1099511627776 := root129_rup_cert (-390718255487 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G016082P03.g.lo = N3.frac (-195359127749) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-390718255498 : Int) * 549755813888 = (-195359127749 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G016082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082P03AtanValue.lo))) = q11EdgeS003G016082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G016082P03.g.hi = N3.frac (-390718255487) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-390718255487 : Int) * 1099511627776 = (-390718255487 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G016082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G016082Y * q11EdgeS003G016082P03AtanValue.hi))) = q11EdgeS003G016082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G016082P03.l.lo = N3.frac (39033185069) (68719476736) := rfl
  have hInt97 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (39033185069 : Int) * 68719476736 = (39033185069 : Int) * 68719476736 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P03LogValue.lo) = q11EdgeS003G016082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G016082P03.l.hi = N3.frac (624530961109) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (624530961109 : Int) * 1099511627776 = (624530961109 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G016082P03LogValue.hi) = q11EdgeS003G016082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G016082P03.a.lo = N3.frac (775447653657) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (775447653657 : Int) * 549755813888 = (775447653657 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G016082P03AtanValue.lo = q11EdgeS003G016082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G016082P03.a.hi = N3.frac (387723826829) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (387723826829 : Int) * 274877906944 = (387723826829 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G016082P03AtanValue.hi = q11EdgeS003G016082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G016082P03_exact : edge (q11EdgeS003G016082X - pinnedEdge 3) q11EdgeS003G016082Y = q11EdgeS003G016082P03 := by
  rw [q11EdgeS003G016082P03U_exact]
  exact q11EdgeS003G016082P03AtU_exact

end Li2Lean.P0.Q11Data
end
