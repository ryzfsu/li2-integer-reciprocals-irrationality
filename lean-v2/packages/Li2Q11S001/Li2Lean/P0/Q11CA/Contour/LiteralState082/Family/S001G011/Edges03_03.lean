/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G011.Coordinates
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
def q11EdgeS001G011082P03U : Rat := ((2225236543375239675351 : Rat) / 1251952343427193401250)
def q11EdgeS001G011082P03LogArgument : Rat := ((4964475529180766069458714167143523876973201 : Rat) / 1567384670212841208400647459571543501562500)
def q11EdgeS001G011082P03AtanArgument : Rat := ((2225236543375239675351 : Rat) / 113127605862500000000)
theorem q11EdgeS001G011082P03U_exact : q11EdgeS001G011082X - pinnedEdge 3 = q11EdgeS001G011082P03U := by
  have hBridge1 : q11EdgeS001G011082X = N3.frac (12030827032068942204529) (5007809373708773605000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251952343427193401250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030827032068942204529 : Int) * 32 - (20 : Int) * 5007809373708773605000) * (1251952343427193401250 : Int) = (2225236543375239675351 : Int) * 5007809373708773605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G011082X - pinnedEdge 3) = N3.frac (2225236543375239675351) (1251952343427193401250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G011082P03U = N3.frac (2225236543375239675351) (1251952343427193401250) := rfl
  have hInt9 : (1251952343427193401250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1251952343427193401250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2225236543375239675351 : Int) * 1251952343427193401250 = (2225236543375239675351 : Int) * 1251952343427193401250 := rfl
  have hBridge12 : (q11EdgeS001G011082X - pinnedEdge 3) = q11EdgeS001G011082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G011082P03LogArgument_exact : q11EdgeS001G011082P03U ^ 2 + q11EdgeS001G011082Y ^ 2 = q11EdgeS001G011082P03LogArgument := by
  have hBridge1 : q11EdgeS001G011082P03U = N3.frac (2225236543375239675351) (1251952343427193401250) := rfl
  have hInt2 : (1251952343427193401250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251952343427193401250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1567384670212841208400647459571543501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2225236543375239675351 : Int) * (2225236543375239675351 : Int) * (1567384670212841208400647459571543501562500 : Int) = (4951677673972584925089807917143523876973201 : Int) * 1251952343427193401250 * 1251952343427193401250 := rfl
  have hBridge6 : (q11EdgeS001G011082P03U * q11EdgeS001G011082P03U) = N3.frac (4951677673972584925089807917143523876973201) (1567384670212841208400647459571543501562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P03U ^ 2) = (q11EdgeS001G011082P03U * q11EdgeS001G011082P03U) := pow_two q11EdgeS001G011082P03U
  have hBridge8 : (q11EdgeS001G011082P03U ^ 2) = N3.frac (4951677673972584925089807917143523876973201) (1567384670212841208400647459571543501562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082Y = N3.frac (90502084690000000) (1001561874741754721) := rfl
  have hInt10 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1003126188936218373376414374125787841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (90502084690000000 : Int) * (90502084690000000 : Int) * (1003126188936218373376414374125787841 : Int) = (8190627333235932396100000000000000 : Int) * 1001561874741754721 * 1001561874741754721 := rfl
  have hBridge14 : (q11EdgeS001G011082Y * q11EdgeS001G011082Y) = N3.frac (8190627333235932396100000000000000) (1003126188936218373376414374125787841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G011082Y ^ 2) = (q11EdgeS001G011082Y * q11EdgeS001G011082Y) := pow_two q11EdgeS001G011082Y
  have hBridge16 : (q11EdgeS001G011082Y ^ 2) = N3.frac (8190627333235932396100000000000000) (1003126188936218373376414374125787841) := hBridge15.trans hBridge14
  have hInt17 : (1567384670212841208400647459571543501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1003126188936218373376414374125787841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1567384670212841208400647459571543501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4951677673972584925089807917143523876973201 : Int) * 1003126188936218373376414374125787841 + (8190627333235932396100000000000000 : Int) * 1567384670212841208400647459571543501562500) * (1567384670212841208400647459571543501562500 : Int) = (4964475529180766069458714167143523876973201 : Int) * 1567384670212841208400647459571543501562500 * 1003126188936218373376414374125787841 := rfl
  have hBridge21 : ((q11EdgeS001G011082P03U ^ 2) + (q11EdgeS001G011082Y ^ 2)) = N3.frac (4964475529180766069458714167143523876973201) (1567384670212841208400647459571543501562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G011082P03LogArgument = N3.frac (4964475529180766069458714167143523876973201) (1567384670212841208400647459571543501562500) := rfl
  have hInt23 : (1567384670212841208400647459571543501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1567384670212841208400647459571543501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4964475529180766069458714167143523876973201 : Int) * 1567384670212841208400647459571543501562500 = (4964475529180766069458714167143523876973201 : Int) * 1567384670212841208400647459571543501562500 := rfl
  have hBridge26 : ((q11EdgeS001G011082P03U ^ 2) + (q11EdgeS001G011082Y ^ 2)) = q11EdgeS001G011082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G011082P03AtanArgument_exact : q11EdgeS001G011082P03U / q11EdgeS001G011082Y = q11EdgeS001G011082P03AtanArgument := by
  have hBridge1 : q11EdgeS001G011082P03U = N3.frac (2225236543375239675351) (1251952343427193401250) := rfl
  have hBridge2 : q11EdgeS001G011082Y = N3.frac (90502084690000000) (1001561874741754721) := rfl
  have hInt3 : (1251952343427193401250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (113127605862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (90502084690000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2225236543375239675351 : Int) * 1001561874741754721 * (113127605862500000000 : Int) = (2225236543375239675351 : Int) * 1251952343427193401250 * (90502084690000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G011082P03U / q11EdgeS001G011082Y) = N3.frac (2225236543375239675351) (113127605862500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G011082P03AtanArgument = N3.frac (2225236543375239675351) (113127605862500000000) := rfl
  have hInt10 : (113127605862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (113127605862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2225236543375239675351 : Int) * 113127605862500000000 = (2225236543375239675351 : Int) * 113127605862500000000 := rfl
  have hBridge13 : (q11EdgeS001G011082P03U / q11EdgeS001G011082Y) = q11EdgeS001G011082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G011082P03LogK : Int := 2
def q11EdgeS001G011082P03LogDown : Rat := ((870637992363 : Rat) / 1099511627776)
def q11EdgeS001G011082P03LogUp : Rat := ((217659498091 : Rat) / 274877906944)
def q11EdgeS001G011082P03LogY : Rat := ((-228873635413 : Rat) / 1970149620139)
theorem q11EdgeS001G011082P03LogK_exact : logRed q11EdgeS001G011082P03LogArgument = q11EdgeS001G011082P03LogK := by
  have hBridge1 : q11EdgeS001G011082P03LogArgument = N3.frac (4964475529180766069458714167143523876973201) (1567384670212841208400647459571543501562500) := rfl
  have hInt2 : (1567384670212841208400647459571543501562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-450556254882166165487288439652625551733199 : Int) * 4964475529180766069458714167143523876973201 + (1427075015081081289158114614856290359738640 : Int) * 1567384670212841208400647459571543501562500 = 1 := rfl
  have hBridge4 : q11EdgeS001G011082P03LogArgument.num = (4964475529180766069458714167143523876973201 : Int) ∧ q11EdgeS001G011082P03LogArgument.den = (1567384670212841208400647459571543501562500 : Nat) := N3.canonical hInt2 (-450556254882166165487288439652625551733199) (1427075015081081289158114614856290359738640) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4964475529180766069458714167143523876973201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4964475529180766069458714167143523876973201 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4964475529180766069458714167143523876973201 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1567384670212841208400647459571543501562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1567384670212841208400647459571543501562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1567384670212841208400647459571543501562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1567384670212841208400647459571543501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3134769340425682416801294919143087003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4964475529180766069458714167143523876973201 : Int) * 1 * (3134769340425682416801294919143087003125000 : Int) = (4964475529180766069458714167143523876973201 : Int) * 1567384670212841208400647459571543501562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G011082P03LogArgument / pow2z (1 : Int)) = N3.frac (4964475529180766069458714167143523876973201) (3134769340425682416801294919143087003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3134769340425682416801294919143087003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3134769340425682416801294919143087003124999 rfl
  have hInt41 : (4 : Int) * 3134769340425682416801294919143087003125000 < (4964475529180766069458714167143523876973201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2354349225839568541170962824858223618419602 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G011082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G011082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G011082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4964475529180766069458714167143523876973201 : Int) - (Nat.log2 1567384670212841208400647459571543501562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G011082P03LogArgument (1) he hBridge42
theorem q11EdgeS001G011082P03LogDown_exact : rdn (q11EdgeS001G011082P03LogArgument / pow2z q11EdgeS001G011082P03LogK) = q11EdgeS001G011082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G011082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G011082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G011082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P03LogArgument = N3.frac (4964475529180766069458714167143523876973201) (1567384670212841208400647459571543501562500) := rfl
  have hInt10 : (1567384670212841208400647459571543501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6269538680851364833602589838286174006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4964475529180766069458714167143523876973201 : Int) * 1 * (6269538680851364833602589838286174006250000 : Int) = (4964475529180766069458714167143523876973201 : Int) * 1567384670212841208400647459571543501562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P03LogArgument / pow2z q11EdgeS001G011082P03LogK) = N3.frac (4964475529180766069458714167143523876973201) (6269538680851364833602589838286174006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6269538680851364833602589838286174006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (870637992363 : Int) * 6269538680851364833602589838286174006250000 ≤ (4964475529180766069458714167143523876973201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5059418445001915741068704725549981170480976 rfl
  have hInt18 : (4964475529180766069458714167143523876973201 : Int) * 1099511627776 < ((870637992363 : Int)+1) * 6269538680851364833602589838286174006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1210120235849449092533885112736192835769023 rfl
  have hBridge19 : (rdn (q11EdgeS001G011082P03LogArgument / pow2z q11EdgeS001G011082P03LogK)) = N3.frac (870637992363) 1099511627776 := root129_rdn_cert (870637992363 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G011082P03LogDown = N3.frac (870637992363) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (870637992363 : Int) * 1099511627776 = (870637992363 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G011082P03LogArgument / pow2z q11EdgeS001G011082P03LogK)) = q11EdgeS001G011082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G011082P03LogUp_exact : rup (q11EdgeS001G011082P03LogArgument / pow2z q11EdgeS001G011082P03LogK) = q11EdgeS001G011082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G011082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G011082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G011082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P03LogArgument = N3.frac (4964475529180766069458714167143523876973201) (1567384670212841208400647459571543501562500) := rfl
  have hInt10 : (1567384670212841208400647459571543501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6269538680851364833602589838286174006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4964475529180766069458714167143523876973201 : Int) * 1 * (6269538680851364833602589838286174006250000 : Int) = (4964475529180766069458714167143523876973201 : Int) * 1567384670212841208400647459571543501562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P03LogArgument / pow2z q11EdgeS001G011082P03LogK) = N3.frac (4964475529180766069458714167143523876973201) (6269538680851364833602589838286174006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6269538680851364833602589838286174006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((870637992364 : Int)-1) * 6269538680851364833602589838286174006250000 < (4964475529180766069458714167143523876973201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5059418445001915741068704725549981170480975 rfl
  have hInt18 : (4964475529180766069458714167143523876973201 : Int) * 1099511627776 ≤ (870637992364 : Int) * 6269538680851364833602589838286174006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1210120235849449092533885112736192835769024 rfl
  have hBridge19 : (rup (q11EdgeS001G011082P03LogArgument / pow2z q11EdgeS001G011082P03LogK)) = N3.frac (870637992364) 1099511627776 := root129_rup_cert (870637992364 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G011082P03LogUp = N3.frac (217659498091) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (870637992364 : Int) * 274877906944 = (217659498091 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G011082P03LogArgument / pow2z q11EdgeS001G011082P03LogK)) = q11EdgeS001G011082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G011082P03LogY_exact : logCoordinate q11EdgeS001G011082P03LogDown = q11EdgeS001G011082P03LogY := by
  have hBridge1 : q11EdgeS001G011082P03LogDown = N3.frac (870637992363) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((870637992363 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-228873635413 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G011082P03LogDown - (1 : Rat)) = N3.frac (-228873635413) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((870637992363 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1970149620139 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G011082P03LogDown + (1 : Rat)) = N3.frac (1970149620139) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1970149620139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1970149620139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-228873635413 : Int) * 1099511627776 * (1970149620139 : Int) = (-228873635413 : Int) * 1099511627776 * (1970149620139 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G011082P03LogDown - (1 : Rat)) / (q11EdgeS001G011082P03LogDown + (1 : Rat))) = N3.frac (-228873635413) (1970149620139) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G011082P03LogDown = ((q11EdgeS001G011082P03LogDown - (1 : Rat)) / (q11EdgeS001G011082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G011082P03LogDown = N3.frac (-228873635413) (1970149620139) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G011082P03LogY = N3.frac (-228873635413) (1970149620139) := rfl
  have hInt23 : (1970149620139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1970149620139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-228873635413 : Int) * 1970149620139 = (-228873635413 : Int) * 1970149620139 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G011082P03LogDown = q11EdgeS001G011082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G011082P03LogH0 : Rat := ((3066624103338779913950809822376916891725777160218410382508394818591625387901742658285421141799106340099645997099684386947106188 : Rat) / 3052778762166212788302035994193638648568280575616165938080392314904335927905222161931729110500815042444234445152097866935082465)
def q11EdgeS001G011082P03LogH1 : Rat := ((264309106167575974568987005429541251922379360084690456379657900239263150365558577601553708058227742467 : Rat) / 786496715224046707750003726913808697926879737145109597829034123458810061263160544461947214431849554665)
def q11EdgeS001G011082P03LogH2 : Rat := ((40920311112164355557788880429147465254994263820682457121884562413658926884448 : Rat) / 202627550585840957899194923557751986837477474928915590049939704440914176802865)
def q11EdgeS001G011082P03LogH3 : Rat := ((1507358999693870832776417693229657370638315287750975 : Rat) / 10440710930298418797141310317446295729105754467781413)
def q11EdgeS001G011082P03LogH4 : Rat := ((43167833051956771567297652 : Rat) / 384267463047650753443552779)
def q11EdgeS001G011082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G011082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G011082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G011082P03LogP1 : Rat := ((52383140987162847680569 : Rat) / 3881489525733845994379321)
def q11EdgeS001G011082P03LogP2 : Rat := ((2743993459680980280190330254130272703060163761 : Rat) / 15065960938381556705831616619691624428724032421041)
def q11EdgeS001G011082P03LogP3 : Rat := ((143738996266321543029982386353510837088905367877831973843940157660009 : Rat) / 58478369577443277892985547924315147716443715708200747489160087861735693161)
def q11EdgeS001G011082P03LogP4 : Rat := ((7529500106771995550564241126774652761703111416555507136965652228988052188539851644137665121 : Rat) / 226983178996838876695527771115096305318002810142888772822232070262282845963394096525814491899523681)
def q11EdgeS001G011082P03LogP5 : Rat := ((394418865655895158016775187669633351020989890856180138231333128411990328396907943507843903193406594378086100733849 : Rat) / 881032831794000804704772292696576810553616327739153228883230105311496660290107406040903062193597414846820907691803136200601)
def q11EdgeS001G011082P03LogP6 : Rat := ((20660899047649598487528096506146257390434883328469441533001397483639283195618321758859915596000261223415959834074517046714847598437880081 : Rat) / 3419719708436043495831841950166302572440768507764516666960562074953687997484791030747823379875623831494960538545159013266965551868534881669142171921)
theorem q11EdgeS001G011082P03LogH6_exact : hsum (q11EdgeS001G011082P03LogY ^ 2) 6 0 = q11EdgeS001G011082P03LogH6 := by
  have hBridge1 : q11EdgeS001G011082P03LogY = N3.frac (-228873635413) (1970149620139) := rfl
  have hInt2 : (1970149620139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1970149620139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3881489525733845994379321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-228873635413 : Int) * (-228873635413 : Int) * (3881489525733845994379321 : Int) = (52383140987162847680569 : Int) * 1970149620139 * 1970149620139 := rfl
  have hBridge6 : (q11EdgeS001G011082P03LogY * q11EdgeS001G011082P03LogY) = N3.frac (52383140987162847680569) (3881489525733845994379321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P03LogY ^ 2) = (q11EdgeS001G011082P03LogY * q11EdgeS001G011082P03LogY) := pow_two q11EdgeS001G011082P03LogY
  have hBridge8 : (q11EdgeS001G011082P03LogY ^ 2) = N3.frac (52383140987162847680569) (3881489525733845994379321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G011082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G011082P03LogH5_exact : hsum (q11EdgeS001G011082P03LogY ^ 2) 5 1 = q11EdgeS001G011082P03LogH5 := by
  have hBridge1 : q11EdgeS001G011082P03LogY = N3.frac (-228873635413) (1970149620139) := rfl
  have hInt2 : (1970149620139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1970149620139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3881489525733845994379321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-228873635413 : Int) * (-228873635413 : Int) * (3881489525733845994379321 : Int) = (52383140987162847680569 : Int) * 1970149620139 * 1970149620139 := rfl
  have hBridge6 : (q11EdgeS001G011082P03LogY * q11EdgeS001G011082P03LogY) = N3.frac (52383140987162847680569) (3881489525733845994379321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P03LogY ^ 2) = (q11EdgeS001G011082P03LogY * q11EdgeS001G011082P03LogY) := pow_two q11EdgeS001G011082P03LogY
  have hBridge8 : (q11EdgeS001G011082P03LogY ^ 2) = N3.frac (52383140987162847680569) (3881489525733845994379321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3881489525733845994379321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52383140987162847680569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3881489525733845994379321 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G011082P03LogY ^ 2) * q11EdgeS001G011082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G011082P03LogY ^ 2) * q11EdgeS001G011082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G011082P03LogY ^ 2) * q11EdgeS001G011082P03LogH6)) = q11EdgeS001G011082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082P03LogY ^ 2) 5 0 q11EdgeS001G011082P03LogH6 q11EdgeS001G011082P03LogH5 q11EdgeS001G011082P03LogH6_exact hBridge32
theorem q11EdgeS001G011082P03LogH4_exact : hsum (q11EdgeS001G011082P03LogY ^ 2) 4 2 = q11EdgeS001G011082P03LogH4 := by
  have hBridge1 : q11EdgeS001G011082P03LogY = N3.frac (-228873635413) (1970149620139) := rfl
  have hInt2 : (1970149620139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1970149620139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3881489525733845994379321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-228873635413 : Int) * (-228873635413 : Int) * (3881489525733845994379321 : Int) = (52383140987162847680569 : Int) * 1970149620139 * 1970149620139 := rfl
  have hBridge6 : (q11EdgeS001G011082P03LogY * q11EdgeS001G011082P03LogY) = N3.frac (52383140987162847680569) (3881489525733845994379321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P03LogY ^ 2) = (q11EdgeS001G011082P03LogY * q11EdgeS001G011082P03LogY) := pow_two q11EdgeS001G011082P03LogY
  have hBridge8 : (q11EdgeS001G011082P03LogY ^ 2) = N3.frac (52383140987162847680569) (3881489525733845994379321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P03LogH4 = N3.frac (43167833051956771567297652) (384267463047650753443552779) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3881489525733845994379321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42696384783072305938172531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52383140987162847680569 : Int) * (1 : Int) * (42696384783072305938172531 : Int) = (52383140987162847680569 : Int) * 3881489525733845994379321 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G011082P03LogY ^ 2) * q11EdgeS001G011082P03LogH5) = N3.frac (52383140987162847680569) (42696384783072305938172531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42696384783072305938172531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (384267463047650753443552779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42696384783072305938172531 + (52383140987162847680569 : Int) * 9) * (384267463047650753443552779 : Int) = (43167833051956771567297652 : Int) * 9 * 42696384783072305938172531 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G011082P03LogY ^ 2) * q11EdgeS001G011082P03LogH5)) = N3.frac (43167833051956771567297652) (384267463047650753443552779) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (384267463047650753443552779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (384267463047650753443552779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43167833051956771567297652 : Int) * 384267463047650753443552779 = (43167833051956771567297652 : Int) * 384267463047650753443552779 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G011082P03LogY ^ 2) * q11EdgeS001G011082P03LogH5)) = q11EdgeS001G011082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082P03LogY ^ 2) 4 1 q11EdgeS001G011082P03LogH5 q11EdgeS001G011082P03LogH4 q11EdgeS001G011082P03LogH5_exact hBridge32
theorem q11EdgeS001G011082P03LogH3_exact : hsum (q11EdgeS001G011082P03LogY ^ 2) 3 3 = q11EdgeS001G011082P03LogH3 := by
  have hBridge1 : q11EdgeS001G011082P03LogY = N3.frac (-228873635413) (1970149620139) := rfl
  have hInt2 : (1970149620139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1970149620139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3881489525733845994379321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-228873635413 : Int) * (-228873635413 : Int) * (3881489525733845994379321 : Int) = (52383140987162847680569 : Int) * 1970149620139 * 1970149620139 := rfl
  have hBridge6 : (q11EdgeS001G011082P03LogY * q11EdgeS001G011082P03LogY) = N3.frac (52383140987162847680569) (3881489525733845994379321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P03LogY ^ 2) = (q11EdgeS001G011082P03LogY * q11EdgeS001G011082P03LogY) := pow_two q11EdgeS001G011082P03LogY
  have hBridge8 : (q11EdgeS001G011082P03LogY ^ 2) = N3.frac (52383140987162847680569) (3881489525733845994379321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P03LogH3 = N3.frac (1507358999693870832776417693229657370638315287750975) (10440710930298418797141310317446295729105754467781413) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082P03LogH4 = N3.frac (43167833051956771567297652) (384267463047650753443552779) := rfl
  have hInt19 : (3881489525733845994379321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (384267463047650753443552779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1491530132899774113877330045349470818443679209683059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52383140987162847680569 : Int) * (43167833051956771567297652 : Int) * (1491530132899774113877330045349470818443679209683059 : Int) = (2261266684870959842726806840026650313519439723988 : Int) * 3881489525733845994379321 * 384267463047650753443552779 := rfl
  have hBridge23 : ((q11EdgeS001G011082P03LogY ^ 2) * q11EdgeS001G011082P03LogH4) = N3.frac (2261266684870959842726806840026650313519439723988) (1491530132899774113877330045349470818443679209683059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1491530132899774113877330045349470818443679209683059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10440710930298418797141310317446295729105754467781413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1491530132899774113877330045349470818443679209683059 + (2261266684870959842726806840026650313519439723988 : Int) * 7) * (10440710930298418797141310317446295729105754467781413 : Int) = (1507358999693870832776417693229657370638315287750975 : Int) * 7 * 1491530132899774113877330045349470818443679209683059 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G011082P03LogY ^ 2) * q11EdgeS001G011082P03LogH4)) = N3.frac (1507358999693870832776417693229657370638315287750975) (10440710930298418797141310317446295729105754467781413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10440710930298418797141310317446295729105754467781413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10440710930298418797141310317446295729105754467781413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1507358999693870832776417693229657370638315287750975 : Int) * 10440710930298418797141310317446295729105754467781413 = (1507358999693870832776417693229657370638315287750975 : Int) * 10440710930298418797141310317446295729105754467781413 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G011082P03LogY ^ 2) * q11EdgeS001G011082P03LogH4)) = q11EdgeS001G011082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082P03LogY ^ 2) 3 2 q11EdgeS001G011082P03LogH4 q11EdgeS001G011082P03LogH3 q11EdgeS001G011082P03LogH4_exact hBridge32
theorem q11EdgeS001G011082P03LogH2_exact : hsum (q11EdgeS001G011082P03LogY ^ 2) 2 4 = q11EdgeS001G011082P03LogH2 := by
  have hBridge1 : q11EdgeS001G011082P03LogY = N3.frac (-228873635413) (1970149620139) := rfl
  have hInt2 : (1970149620139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1970149620139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3881489525733845994379321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-228873635413 : Int) * (-228873635413 : Int) * (3881489525733845994379321 : Int) = (52383140987162847680569 : Int) * 1970149620139 * 1970149620139 := rfl
  have hBridge6 : (q11EdgeS001G011082P03LogY * q11EdgeS001G011082P03LogY) = N3.frac (52383140987162847680569) (3881489525733845994379321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P03LogY ^ 2) = (q11EdgeS001G011082P03LogY * q11EdgeS001G011082P03LogY) := pow_two q11EdgeS001G011082P03LogY
  have hBridge8 : (q11EdgeS001G011082P03LogY ^ 2) = N3.frac (52383140987162847680569) (3881489525733845994379321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P03LogH2 = N3.frac (40920311112164355557788880429147465254994263820682457121884562413658926884448) (202627550585840957899194923557751986837477474928915590049939704440914176802865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082P03LogH3 = N3.frac (1507358999693870832776417693229657370638315287750975) (10440710930298418797141310317446295729105754467781413) := rfl
  have hInt19 : (3881489525733845994379321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10440710930298418797141310317446295729105754467781413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40525510117168191579838984711550397367495494985783118009987940888182835360573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52383140987162847680569 : Int) * (1507358999693870832776417693229657370638315287750975 : Int) * (40525510117168191579838984711550397367495494985783118009987940888182835360573 : Int) = (78960198999232795589979143519413577499753766979867822379324305095218304775 : Int) * 3881489525733845994379321 * 10440710930298418797141310317446295729105754467781413 := rfl
  have hBridge23 : ((q11EdgeS001G011082P03LogY ^ 2) * q11EdgeS001G011082P03LogH3) = N3.frac (78960198999232795589979143519413577499753766979867822379324305095218304775) (40525510117168191579838984711550397367495494985783118009987940888182835360573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40525510117168191579838984711550397367495494985783118009987940888182835360573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (202627550585840957899194923557751986837477474928915590049939704440914176802865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40525510117168191579838984711550397367495494985783118009987940888182835360573 + (78960198999232795589979143519413577499753766979867822379324305095218304775 : Int) * 5) * (202627550585840957899194923557751986837477474928915590049939704440914176802865 : Int) = (40920311112164355557788880429147465254994263820682457121884562413658926884448 : Int) * 5 * 40525510117168191579838984711550397367495494985783118009987940888182835360573 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G011082P03LogY ^ 2) * q11EdgeS001G011082P03LogH3)) = N3.frac (40920311112164355557788880429147465254994263820682457121884562413658926884448) (202627550585840957899194923557751986837477474928915590049939704440914176802865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (202627550585840957899194923557751986837477474928915590049939704440914176802865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (202627550585840957899194923557751986837477474928915590049939704440914176802865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40920311112164355557788880429147465254994263820682457121884562413658926884448 : Int) * 202627550585840957899194923557751986837477474928915590049939704440914176802865 = (40920311112164355557788880429147465254994263820682457121884562413658926884448 : Int) * 202627550585840957899194923557751986837477474928915590049939704440914176802865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G011082P03LogY ^ 2) * q11EdgeS001G011082P03LogH3)) = q11EdgeS001G011082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082P03LogY ^ 2) 2 3 q11EdgeS001G011082P03LogH3 q11EdgeS001G011082P03LogH2 q11EdgeS001G011082P03LogH3_exact hBridge32
theorem q11EdgeS001G011082P03LogH1_exact : hsum (q11EdgeS001G011082P03LogY ^ 2) 1 5 = q11EdgeS001G011082P03LogH1 := by
  have hBridge1 : q11EdgeS001G011082P03LogY = N3.frac (-228873635413) (1970149620139) := rfl
  have hInt2 : (1970149620139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1970149620139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3881489525733845994379321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-228873635413 : Int) * (-228873635413 : Int) * (3881489525733845994379321 : Int) = (52383140987162847680569 : Int) * 1970149620139 * 1970149620139 := rfl
  have hBridge6 : (q11EdgeS001G011082P03LogY * q11EdgeS001G011082P03LogY) = N3.frac (52383140987162847680569) (3881489525733845994379321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P03LogY ^ 2) = (q11EdgeS001G011082P03LogY * q11EdgeS001G011082P03LogY) := pow_two q11EdgeS001G011082P03LogY
  have hBridge8 : (q11EdgeS001G011082P03LogY ^ 2) = N3.frac (52383140987162847680569) (3881489525733845994379321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P03LogH1 = N3.frac (264309106167575974568987005429541251922379360084690456379657900239263150365558577601553708058227742467) (786496715224046707750003726913808697926879737145109597829034123458810061263160544461947214431849554665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082P03LogH2 = N3.frac (40920311112164355557788880429147465254994263820682457121884562413658926884448) (202627550585840957899194923557751986837477474928915590049939704440914176802865) := rfl
  have hInt19 : (3881489525733845994379321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (202627550585840957899194923557751986837477474928915590049939704440914176802865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (786496715224046707750003726913808697926879737145109597829034123458810061263160544461947214431849554665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52383140987162847680569 : Int) * (40920311112164355557788880429147465254994263820682457121884562413658926884448 : Int) * (786496715224046707750003726913808697926879737145109597829034123458810061263160544461947214431849554665 : Int) = (2143534426227071985652429791605019280086114369653923769979859086326463277838396114237969914277890912 : Int) * 3881489525733845994379321 * 202627550585840957899194923557751986837477474928915590049939704440914176802865 := rfl
  have hBridge23 : ((q11EdgeS001G011082P03LogY ^ 2) * q11EdgeS001G011082P03LogH2) = N3.frac (2143534426227071985652429791605019280086114369653923769979859086326463277838396114237969914277890912) (786496715224046707750003726913808697926879737145109597829034123458810061263160544461947214431849554665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (786496715224046707750003726913808697926879737145109597829034123458810061263160544461947214431849554665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (786496715224046707750003726913808697926879737145109597829034123458810061263160544461947214431849554665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 786496715224046707750003726913808697926879737145109597829034123458810061263160544461947214431849554665 + (2143534426227071985652429791605019280086114369653923769979859086326463277838396114237969914277890912 : Int) * 3) * (786496715224046707750003726913808697926879737145109597829034123458810061263160544461947214431849554665 : Int) = (264309106167575974568987005429541251922379360084690456379657900239263150365558577601553708058227742467 : Int) * 3 * 786496715224046707750003726913808697926879737145109597829034123458810061263160544461947214431849554665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G011082P03LogY ^ 2) * q11EdgeS001G011082P03LogH2)) = N3.frac (264309106167575974568987005429541251922379360084690456379657900239263150365558577601553708058227742467) (786496715224046707750003726913808697926879737145109597829034123458810061263160544461947214431849554665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (786496715224046707750003726913808697926879737145109597829034123458810061263160544461947214431849554665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (786496715224046707750003726913808697926879737145109597829034123458810061263160544461947214431849554665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (264309106167575974568987005429541251922379360084690456379657900239263150365558577601553708058227742467 : Int) * 786496715224046707750003726913808697926879737145109597829034123458810061263160544461947214431849554665 = (264309106167575974568987005429541251922379360084690456379657900239263150365558577601553708058227742467 : Int) * 786496715224046707750003726913808697926879737145109597829034123458810061263160544461947214431849554665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G011082P03LogY ^ 2) * q11EdgeS001G011082P03LogH2)) = q11EdgeS001G011082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082P03LogY ^ 2) 1 4 q11EdgeS001G011082P03LogH2 q11EdgeS001G011082P03LogH1 q11EdgeS001G011082P03LogH2_exact hBridge32
theorem q11EdgeS001G011082P03LogH0_exact : hsum (q11EdgeS001G011082P03LogY ^ 2) 0 6 = q11EdgeS001G011082P03LogH0 := by
  have hBridge1 : q11EdgeS001G011082P03LogY = N3.frac (-228873635413) (1970149620139) := rfl
  have hInt2 : (1970149620139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1970149620139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3881489525733845994379321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-228873635413 : Int) * (-228873635413 : Int) * (3881489525733845994379321 : Int) = (52383140987162847680569 : Int) * 1970149620139 * 1970149620139 := rfl
  have hBridge6 : (q11EdgeS001G011082P03LogY * q11EdgeS001G011082P03LogY) = N3.frac (52383140987162847680569) (3881489525733845994379321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P03LogY ^ 2) = (q11EdgeS001G011082P03LogY * q11EdgeS001G011082P03LogY) := pow_two q11EdgeS001G011082P03LogY
  have hBridge8 : (q11EdgeS001G011082P03LogY ^ 2) = N3.frac (52383140987162847680569) (3881489525733845994379321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P03LogH0 = N3.frac (3066624103338779913950809822376916891725777160218410382508394818591625387901742658285421141799106340099645997099684386947106188) (3052778762166212788302035994193638648568280575616165938080392314904335927905222161931729110500815042444234445152097866935082465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082P03LogH1 = N3.frac (264309106167575974568987005429541251922379360084690456379657900239263150365558577601553708058227742467) (786496715224046707750003726913808697926879737145109597829034123458810061263160544461947214431849554665) := rfl
  have hInt19 : (3881489525733845994379321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (786496715224046707750003726913808697926879737145109597829034123458810061263160544461947214431849554665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3052778762166212788302035994193638648568280575616165938080392314904335927905222161931729110500815042444234445152097866935082465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52383140987162847680569 : Int) * (264309106167575974568987005429541251922379360084690456379657900239263150365558577601553708058227742467 : Int) * (3052778762166212788302035994193638648568280575616165938080392314904335927905222161931729110500815042444234445152097866935082465 : Int) = (13845341172567125648773828183278243157496584602244444428002503687289459996520496353692031298291297655411551947586520012023723 : Int) * 3881489525733845994379321 * 786496715224046707750003726913808697926879737145109597829034123458810061263160544461947214431849554665 := rfl
  have hBridge23 : ((q11EdgeS001G011082P03LogY ^ 2) * q11EdgeS001G011082P03LogH1) = N3.frac (13845341172567125648773828183278243157496584602244444428002503687289459996520496353692031298291297655411551947586520012023723) (3052778762166212788302035994193638648568280575616165938080392314904335927905222161931729110500815042444234445152097866935082465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3052778762166212788302035994193638648568280575616165938080392314904335927905222161931729110500815042444234445152097866935082465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3052778762166212788302035994193638648568280575616165938080392314904335927905222161931729110500815042444234445152097866935082465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3052778762166212788302035994193638648568280575616165938080392314904335927905222161931729110500815042444234445152097866935082465 + (13845341172567125648773828183278243157496584602244444428002503687289459996520496353692031298291297655411551947586520012023723 : Int) * 1) * (3052778762166212788302035994193638648568280575616165938080392314904335927905222161931729110500815042444234445152097866935082465 : Int) = (3066624103338779913950809822376916891725777160218410382508394818591625387901742658285421141799106340099645997099684386947106188 : Int) * 1 * 3052778762166212788302035994193638648568280575616165938080392314904335927905222161931729110500815042444234445152097866935082465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G011082P03LogY ^ 2) * q11EdgeS001G011082P03LogH1)) = N3.frac (3066624103338779913950809822376916891725777160218410382508394818591625387901742658285421141799106340099645997099684386947106188) (3052778762166212788302035994193638648568280575616165938080392314904335927905222161931729110500815042444234445152097866935082465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3052778762166212788302035994193638648568280575616165938080392314904335927905222161931729110500815042444234445152097866935082465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3052778762166212788302035994193638648568280575616165938080392314904335927905222161931729110500815042444234445152097866935082465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3066624103338779913950809822376916891725777160218410382508394818591625387901742658285421141799106340099645997099684386947106188 : Int) * 3052778762166212788302035994193638648568280575616165938080392314904335927905222161931729110500815042444234445152097866935082465 = (3066624103338779913950809822376916891725777160218410382508394818591625387901742658285421141799106340099645997099684386947106188 : Int) * 3052778762166212788302035994193638648568280575616165938080392314904335927905222161931729110500815042444234445152097866935082465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G011082P03LogY ^ 2) * q11EdgeS001G011082P03LogH1)) = q11EdgeS001G011082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082P03LogY ^ 2) 0 5 q11EdgeS001G011082P03LogH1 q11EdgeS001G011082P03LogH0 q11EdgeS001G011082P03LogH1_exact hBridge32
theorem q11EdgeS001G011082P03LogP0_exact : (q11EdgeS001G011082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G011082P03LogP0 := by
  have hBridge1 : q11EdgeS001G011082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G011082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G011082P03LogP1_exact : (q11EdgeS001G011082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G011082P03LogP1 := by
  have hBridge1 : q11EdgeS001G011082P03LogP1 = N3.frac (52383140987162847680569) (3881489525733845994379321) := rfl
  have hBridge2 : q11EdgeS001G011082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G011082P03LogY = N3.frac (-228873635413) (1970149620139) := rfl
  have hInt4 : (1970149620139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1970149620139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3881489525733845994379321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-228873635413 : Int) * (-228873635413 : Int) * (3881489525733845994379321 : Int) = (52383140987162847680569 : Int) * 1970149620139 * 1970149620139 := rfl
  have hBridge8 : (q11EdgeS001G011082P03LogY * q11EdgeS001G011082P03LogY) = N3.frac (52383140987162847680569) (3881489525733845994379321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P03LogY ^ 2) = (q11EdgeS001G011082P03LogY * q11EdgeS001G011082P03LogY) := pow_two q11EdgeS001G011082P03LogY
  have hBridge10 : (q11EdgeS001G011082P03LogY ^ 2) = N3.frac (52383140987162847680569) (3881489525733845994379321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3881489525733845994379321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3881489525733845994379321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (52383140987162847680569 : Int) * (3881489525733845994379321 : Int) = (52383140987162847680569 : Int) * 1 * 3881489525733845994379321 := rfl
  have hBridge15 : (q11EdgeS001G011082P03LogP0 * (q11EdgeS001G011082P03LogY ^ 2)) = N3.frac (52383140987162847680569) (3881489525733845994379321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3881489525733845994379321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3881489525733845994379321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (52383140987162847680569 : Int) * 3881489525733845994379321 = (52383140987162847680569 : Int) * 3881489525733845994379321 := rfl
  have hBridge19 : (q11EdgeS001G011082P03LogP0 * (q11EdgeS001G011082P03LogY ^ 2)) = q11EdgeS001G011082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P03LogY ^ 2) 0 q11EdgeS001G011082P03LogP0 q11EdgeS001G011082P03LogP1 q11EdgeS001G011082P03LogP0_exact hBridge19
theorem q11EdgeS001G011082P03LogP2_exact : (q11EdgeS001G011082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G011082P03LogP2 := by
  have hBridge1 : q11EdgeS001G011082P03LogP2 = N3.frac (2743993459680980280190330254130272703060163761) (15065960938381556705831616619691624428724032421041) := rfl
  have hBridge2 : q11EdgeS001G011082P03LogP1 = N3.frac (52383140987162847680569) (3881489525733845994379321) := rfl
  have hBridge3 : q11EdgeS001G011082P03LogY = N3.frac (-228873635413) (1970149620139) := rfl
  have hInt4 : (1970149620139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1970149620139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3881489525733845994379321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-228873635413 : Int) * (-228873635413 : Int) * (3881489525733845994379321 : Int) = (52383140987162847680569 : Int) * 1970149620139 * 1970149620139 := rfl
  have hBridge8 : (q11EdgeS001G011082P03LogY * q11EdgeS001G011082P03LogY) = N3.frac (52383140987162847680569) (3881489525733845994379321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P03LogY ^ 2) = (q11EdgeS001G011082P03LogY * q11EdgeS001G011082P03LogY) := pow_two q11EdgeS001G011082P03LogY
  have hBridge10 : (q11EdgeS001G011082P03LogY ^ 2) = N3.frac (52383140987162847680569) (3881489525733845994379321) := hBridge9.trans hBridge8
  have hInt11 : (3881489525733845994379321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3881489525733845994379321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15065960938381556705831616619691624428724032421041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (52383140987162847680569 : Int) * (52383140987162847680569 : Int) * (15065960938381556705831616619691624428724032421041 : Int) = (2743993459680980280190330254130272703060163761 : Int) * 3881489525733845994379321 * 3881489525733845994379321 := rfl
  have hBridge15 : (q11EdgeS001G011082P03LogP1 * (q11EdgeS001G011082P03LogY ^ 2)) = N3.frac (2743993459680980280190330254130272703060163761) (15065960938381556705831616619691624428724032421041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15065960938381556705831616619691624428724032421041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15065960938381556705831616619691624428724032421041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2743993459680980280190330254130272703060163761 : Int) * 15065960938381556705831616619691624428724032421041 = (2743993459680980280190330254130272703060163761 : Int) * 15065960938381556705831616619691624428724032421041 := rfl
  have hBridge19 : (q11EdgeS001G011082P03LogP1 * (q11EdgeS001G011082P03LogY ^ 2)) = q11EdgeS001G011082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P03LogY ^ 2) 1 q11EdgeS001G011082P03LogP1 q11EdgeS001G011082P03LogP2 q11EdgeS001G011082P03LogP1_exact hBridge19
theorem q11EdgeS001G011082P03LogP3_exact : (q11EdgeS001G011082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G011082P03LogP3 := by
  have hBridge1 : q11EdgeS001G011082P03LogP3 = N3.frac (143738996266321543029982386353510837088905367877831973843940157660009) (58478369577443277892985547924315147716443715708200747489160087861735693161) := rfl
  have hBridge2 : q11EdgeS001G011082P03LogP2 = N3.frac (2743993459680980280190330254130272703060163761) (15065960938381556705831616619691624428724032421041) := rfl
  have hBridge3 : q11EdgeS001G011082P03LogY = N3.frac (-228873635413) (1970149620139) := rfl
  have hInt4 : (1970149620139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1970149620139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3881489525733845994379321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-228873635413 : Int) * (-228873635413 : Int) * (3881489525733845994379321 : Int) = (52383140987162847680569 : Int) * 1970149620139 * 1970149620139 := rfl
  have hBridge8 : (q11EdgeS001G011082P03LogY * q11EdgeS001G011082P03LogY) = N3.frac (52383140987162847680569) (3881489525733845994379321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P03LogY ^ 2) = (q11EdgeS001G011082P03LogY * q11EdgeS001G011082P03LogY) := pow_two q11EdgeS001G011082P03LogY
  have hBridge10 : (q11EdgeS001G011082P03LogY ^ 2) = N3.frac (52383140987162847680569) (3881489525733845994379321) := hBridge9.trans hBridge8
  have hInt11 : (15065960938381556705831616619691624428724032421041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3881489525733845994379321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58478369577443277892985547924315147716443715708200747489160087861735693161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2743993459680980280190330254130272703060163761 : Int) * (52383140987162847680569 : Int) * (58478369577443277892985547924315147716443715708200747489160087861735693161 : Int) = (143738996266321543029982386353510837088905367877831973843940157660009 : Int) * 15065960938381556705831616619691624428724032421041 * 3881489525733845994379321 := rfl
  have hBridge15 : (q11EdgeS001G011082P03LogP2 * (q11EdgeS001G011082P03LogY ^ 2)) = N3.frac (143738996266321543029982386353510837088905367877831973843940157660009) (58478369577443277892985547924315147716443715708200747489160087861735693161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58478369577443277892985547924315147716443715708200747489160087861735693161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58478369577443277892985547924315147716443715708200747489160087861735693161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (143738996266321543029982386353510837088905367877831973843940157660009 : Int) * 58478369577443277892985547924315147716443715708200747489160087861735693161 = (143738996266321543029982386353510837088905367877831973843940157660009 : Int) * 58478369577443277892985547924315147716443715708200747489160087861735693161 := rfl
  have hBridge19 : (q11EdgeS001G011082P03LogP2 * (q11EdgeS001G011082P03LogY ^ 2)) = q11EdgeS001G011082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P03LogY ^ 2) 2 q11EdgeS001G011082P03LogP2 q11EdgeS001G011082P03LogP3 q11EdgeS001G011082P03LogP2_exact hBridge19
theorem q11EdgeS001G011082P03LogP4_exact : (q11EdgeS001G011082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G011082P03LogP4 := by
  have hBridge1 : q11EdgeS001G011082P03LogP4 = N3.frac (7529500106771995550564241126774652761703111416555507136965652228988052188539851644137665121) (226983178996838876695527771115096305318002810142888772822232070262282845963394096525814491899523681) := rfl
  have hBridge2 : q11EdgeS001G011082P03LogP3 = N3.frac (143738996266321543029982386353510837088905367877831973843940157660009) (58478369577443277892985547924315147716443715708200747489160087861735693161) := rfl
  have hBridge3 : q11EdgeS001G011082P03LogY = N3.frac (-228873635413) (1970149620139) := rfl
  have hInt4 : (1970149620139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1970149620139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3881489525733845994379321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-228873635413 : Int) * (-228873635413 : Int) * (3881489525733845994379321 : Int) = (52383140987162847680569 : Int) * 1970149620139 * 1970149620139 := rfl
  have hBridge8 : (q11EdgeS001G011082P03LogY * q11EdgeS001G011082P03LogY) = N3.frac (52383140987162847680569) (3881489525733845994379321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P03LogY ^ 2) = (q11EdgeS001G011082P03LogY * q11EdgeS001G011082P03LogY) := pow_two q11EdgeS001G011082P03LogY
  have hBridge10 : (q11EdgeS001G011082P03LogY ^ 2) = N3.frac (52383140987162847680569) (3881489525733845994379321) := hBridge9.trans hBridge8
  have hInt11 : (58478369577443277892985547924315147716443715708200747489160087861735693161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3881489525733845994379321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (226983178996838876695527771115096305318002810142888772822232070262282845963394096525814491899523681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (143738996266321543029982386353510837088905367877831973843940157660009 : Int) * (52383140987162847680569 : Int) * (226983178996838876695527771115096305318002810142888772822232070262282845963394096525814491899523681 : Int) = (7529500106771995550564241126774652761703111416555507136965652228988052188539851644137665121 : Int) * 58478369577443277892985547924315147716443715708200747489160087861735693161 * 3881489525733845994379321 := rfl
  have hBridge15 : (q11EdgeS001G011082P03LogP3 * (q11EdgeS001G011082P03LogY ^ 2)) = N3.frac (7529500106771995550564241126774652761703111416555507136965652228988052188539851644137665121) (226983178996838876695527771115096305318002810142888772822232070262282845963394096525814491899523681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (226983178996838876695527771115096305318002810142888772822232070262282845963394096525814491899523681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (226983178996838876695527771115096305318002810142888772822232070262282845963394096525814491899523681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7529500106771995550564241126774652761703111416555507136965652228988052188539851644137665121 : Int) * 226983178996838876695527771115096305318002810142888772822232070262282845963394096525814491899523681 = (7529500106771995550564241126774652761703111416555507136965652228988052188539851644137665121 : Int) * 226983178996838876695527771115096305318002810142888772822232070262282845963394096525814491899523681 := rfl
  have hBridge19 : (q11EdgeS001G011082P03LogP3 * (q11EdgeS001G011082P03LogY ^ 2)) = q11EdgeS001G011082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P03LogY ^ 2) 3 q11EdgeS001G011082P03LogP3 q11EdgeS001G011082P03LogP4 q11EdgeS001G011082P03LogP3_exact hBridge19
theorem q11EdgeS001G011082P03LogP5_exact : (q11EdgeS001G011082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G011082P03LogP5 := by
  have hBridge1 : q11EdgeS001G011082P03LogP5 = N3.frac (394418865655895158016775187669633351020989890856180138231333128411990328396907943507843903193406594378086100733849) (881032831794000804704772292696576810553616327739153228883230105311496660290107406040903062193597414846820907691803136200601) := rfl
  have hBridge2 : q11EdgeS001G011082P03LogP4 = N3.frac (7529500106771995550564241126774652761703111416555507136965652228988052188539851644137665121) (226983178996838876695527771115096305318002810142888772822232070262282845963394096525814491899523681) := rfl
  have hBridge3 : q11EdgeS001G011082P03LogY = N3.frac (-228873635413) (1970149620139) := rfl
  have hInt4 : (1970149620139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1970149620139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3881489525733845994379321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-228873635413 : Int) * (-228873635413 : Int) * (3881489525733845994379321 : Int) = (52383140987162847680569 : Int) * 1970149620139 * 1970149620139 := rfl
  have hBridge8 : (q11EdgeS001G011082P03LogY * q11EdgeS001G011082P03LogY) = N3.frac (52383140987162847680569) (3881489525733845994379321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P03LogY ^ 2) = (q11EdgeS001G011082P03LogY * q11EdgeS001G011082P03LogY) := pow_two q11EdgeS001G011082P03LogY
  have hBridge10 : (q11EdgeS001G011082P03LogY ^ 2) = N3.frac (52383140987162847680569) (3881489525733845994379321) := hBridge9.trans hBridge8
  have hInt11 : (226983178996838876695527771115096305318002810142888772822232070262282845963394096525814491899523681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3881489525733845994379321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (881032831794000804704772292696576810553616327739153228883230105311496660290107406040903062193597414846820907691803136200601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7529500106771995550564241126774652761703111416555507136965652228988052188539851644137665121 : Int) * (52383140987162847680569 : Int) * (881032831794000804704772292696576810553616327739153228883230105311496660290107406040903062193597414846820907691803136200601 : Int) = (394418865655895158016775187669633351020989890856180138231333128411990328396907943507843903193406594378086100733849 : Int) * 226983178996838876695527771115096305318002810142888772822232070262282845963394096525814491899523681 * 3881489525733845994379321 := rfl
  have hBridge15 : (q11EdgeS001G011082P03LogP4 * (q11EdgeS001G011082P03LogY ^ 2)) = N3.frac (394418865655895158016775187669633351020989890856180138231333128411990328396907943507843903193406594378086100733849) (881032831794000804704772292696576810553616327739153228883230105311496660290107406040903062193597414846820907691803136200601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (881032831794000804704772292696576810553616327739153228883230105311496660290107406040903062193597414846820907691803136200601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (881032831794000804704772292696576810553616327739153228883230105311496660290107406040903062193597414846820907691803136200601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (394418865655895158016775187669633351020989890856180138231333128411990328396907943507843903193406594378086100733849 : Int) * 881032831794000804704772292696576810553616327739153228883230105311496660290107406040903062193597414846820907691803136200601 = (394418865655895158016775187669633351020989890856180138231333128411990328396907943507843903193406594378086100733849 : Int) * 881032831794000804704772292696576810553616327739153228883230105311496660290107406040903062193597414846820907691803136200601 := rfl
  have hBridge19 : (q11EdgeS001G011082P03LogP4 * (q11EdgeS001G011082P03LogY ^ 2)) = q11EdgeS001G011082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P03LogY ^ 2) 4 q11EdgeS001G011082P03LogP4 q11EdgeS001G011082P03LogP5 q11EdgeS001G011082P03LogP4_exact hBridge19
theorem q11EdgeS001G011082P03LogP6_exact : (q11EdgeS001G011082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G011082P03LogP6 := by
  have hBridge1 : q11EdgeS001G011082P03LogP6 = N3.frac (20660899047649598487528096506146257390434883328469441533001397483639283195618321758859915596000261223415959834074517046714847598437880081) (3419719708436043495831841950166302572440768507764516666960562074953687997484791030747823379875623831494960538545159013266965551868534881669142171921) := rfl
  have hBridge2 : q11EdgeS001G011082P03LogP5 = N3.frac (394418865655895158016775187669633351020989890856180138231333128411990328396907943507843903193406594378086100733849) (881032831794000804704772292696576810553616327739153228883230105311496660290107406040903062193597414846820907691803136200601) := rfl
  have hBridge3 : q11EdgeS001G011082P03LogY = N3.frac (-228873635413) (1970149620139) := rfl
  have hInt4 : (1970149620139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1970149620139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3881489525733845994379321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-228873635413 : Int) * (-228873635413 : Int) * (3881489525733845994379321 : Int) = (52383140987162847680569 : Int) * 1970149620139 * 1970149620139 := rfl
  have hBridge8 : (q11EdgeS001G011082P03LogY * q11EdgeS001G011082P03LogY) = N3.frac (52383140987162847680569) (3881489525733845994379321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P03LogY ^ 2) = (q11EdgeS001G011082P03LogY * q11EdgeS001G011082P03LogY) := pow_two q11EdgeS001G011082P03LogY
  have hBridge10 : (q11EdgeS001G011082P03LogY ^ 2) = N3.frac (52383140987162847680569) (3881489525733845994379321) := hBridge9.trans hBridge8
  have hInt11 : (881032831794000804704772292696576810553616327739153228883230105311496660290107406040903062193597414846820907691803136200601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3881489525733845994379321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3419719708436043495831841950166302572440768507764516666960562074953687997484791030747823379875623831494960538545159013266965551868534881669142171921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (394418865655895158016775187669633351020989890856180138231333128411990328396907943507843903193406594378086100733849 : Int) * (52383140987162847680569 : Int) * (3419719708436043495831841950166302572440768507764516666960562074953687997484791030747823379875623831494960538545159013266965551868534881669142171921 : Int) = (20660899047649598487528096506146257390434883328469441533001397483639283195618321758859915596000261223415959834074517046714847598437880081 : Int) * 881032831794000804704772292696576810553616327739153228883230105311496660290107406040903062193597414846820907691803136200601 * 3881489525733845994379321 := rfl
  have hBridge15 : (q11EdgeS001G011082P03LogP5 * (q11EdgeS001G011082P03LogY ^ 2)) = N3.frac (20660899047649598487528096506146257390434883328469441533001397483639283195618321758859915596000261223415959834074517046714847598437880081) (3419719708436043495831841950166302572440768507764516666960562074953687997484791030747823379875623831494960538545159013266965551868534881669142171921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3419719708436043495831841950166302572440768507764516666960562074953687997484791030747823379875623831494960538545159013266965551868534881669142171921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3419719708436043495831841950166302572440768507764516666960562074953687997484791030747823379875623831494960538545159013266965551868534881669142171921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20660899047649598487528096506146257390434883328469441533001397483639283195618321758859915596000261223415959834074517046714847598437880081 : Int) * 3419719708436043495831841950166302572440768507764516666960562074953687997484791030747823379875623831494960538545159013266965551868534881669142171921 = (20660899047649598487528096506146257390434883328469441533001397483639283195618321758859915596000261223415959834074517046714847598437880081 : Int) * 3419719708436043495831841950166302572440768507764516666960562074953687997484791030747823379875623831494960538545159013266965551868534881669142171921 := rfl
  have hBridge19 : (q11EdgeS001G011082P03LogP5 * (q11EdgeS001G011082P03LogY ^ 2)) = q11EdgeS001G011082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P03LogY ^ 2) 5 q11EdgeS001G011082P03LogP5 q11EdgeS001G011082P03LogP6 q11EdgeS001G011082P03LogP5_exact hBridge19
def q11EdgeS001G011082P03LogPositive : QI := ⟨((158453265433 : Rat) / 137438953472), ((1267626123469 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G011082P03LogPositive_exact : logPos q11EdgeS001G011082P03LogArgument q11EdgeS001G011082P03LogK = q11EdgeS001G011082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G011082P03LogArgument q11EdgeS001G011082P03LogK q11EdgeS001G011082P03LogDown q11EdgeS001G011082P03LogUp q11EdgeS001G011082P03LogY q11EdgeS001G011082P03LogH0 q11EdgeS001G011082P03LogP6 q11EdgeS001G011082P03LogPositive
    q11EdgeS001G011082P03LogDown_exact q11EdgeS001G011082P03LogUp_exact q11EdgeS001G011082P03LogY_exact q11EdgeS001G011082P03LogH0_exact q11EdgeS001G011082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P03LogDown = N3.frac (870637992363) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G011082P03LogUp = N3.frac (217659498091) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G011082P03LogY = N3.frac (-228873635413) (1970149620139) := rfl
  have hBridge7 : q11EdgeS001G011082P03LogH0 = N3.frac (3066624103338779913950809822376916891725777160218410382508394818591625387901742658285421141799106340099645997099684386947106188) (3052778762166212788302035994193638648568280575616165938080392314904335927905222161931729110500815042444234445152097866935082465) := rfl
  have hBridge8 : q11EdgeS001G011082P03LogP6 = N3.frac (20660899047649598487528096506146257390434883328469441533001397483639283195618321758859915596000261223415959834074517046714847598437880081) (3419719708436043495831841950166302572440768507764516666960562074953687997484791030747823379875623831494960538545159013266965551868534881669142171921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (870637992363 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 870637992362 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G011082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1970149620139 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1970149620138 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-228873635413 : Int) * 1 < (0 : Int) * 1970149620139 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 228873635412 rfl
  have hBridge16 : q11EdgeS001G011082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G011082P03LogY) = N3.frac (228873635413) (1970149620139) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-228873635413) (1970149620139))
  have hInt18 : (1970149620139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3052778762166212788302035994193638648568280575616165938080392314904335927905222161931729110500815042444234445152097866935082465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6014430918650170749653500236760902393087027292254561588776675514052872296486523532324200453504629111921405654207065042621104886592389762635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-228873635413 : Int) * (3066624103338779913950809822376916891725777160218410382508394818591625387901742658285421141799106340099645997099684386947106188 : Int) * (6014430918650170749653500236760902393087027292254561588776675514052872296486523532324200453504629111921405654207065042621104886592389762635 : Int) = (-701869406976277950049825159702793765743846718141910945336640228122197943165698150239766922101290839373183160030558019795500397787708235644 : Int) * 1970149620139 * 3052778762166212788302035994193638648568280575616165938080392314904335927905222161931729110500815042444234445152097866935082465 := rfl
  have hBridge22 : (q11EdgeS001G011082P03LogY * q11EdgeS001G011082P03LogH0) = N3.frac (-701869406976277950049825159702793765743846718141910945336640228122197943165698150239766922101290839373183160030558019795500397787708235644) (6014430918650170749653500236760902393087027292254561588776675514052872296486523532324200453504629111921405654207065042621104886592389762635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6014430918650170749653500236760902393087027292254561588776675514052872296486523532324200453504629111921405654207065042621104886592389762635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6014430918650170749653500236760902393087027292254561588776675514052872296486523532324200453504629111921405654207065042621104886592389762635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-701869406976277950049825159702793765743846718141910945336640228122197943165698150239766922101290839373183160030558019795500397787708235644 : Int) * (6014430918650170749653500236760902393087027292254561588776675514052872296486523532324200453504629111921405654207065042621104886592389762635 : Int) = (-1403738813952555900099650319405587531487693436283821890673280456244395886331396300479533844202581678746366320061116039591000795575416471288 : Int) * 1 * 6014430918650170749653500236760902393087027292254561588776675514052872296486523532324200453504629111921405654207065042621104886592389762635 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G011082P03LogY * q11EdgeS001G011082P03LogH0)) = N3.frac (-1403738813952555900099650319405587531487693436283821890673280456244395886331396300479533844202581678746366320061116039591000795575416471288) (6014430918650170749653500236760902393087027292254561588776675514052872296486523532324200453504629111921405654207065042621104886592389762635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1970149620139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3419719708436043495831841950166302572440768507764516666960562074953687997484791030747823379875623831494960538545159013266965551868534881669142171921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6737359484557122927089185047940825980972318605649496383475285743663938054261784636657618500963023388685452249507539897685264243410992498786931764288143581917019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (228873635413 : Int) * (20660899047649598487528096506146257390434883328469441533001397483639283195618321758859915596000261223415959834074517046714847598437880081 : Int) * (6737359484557122927089185047940825980972318605649496383475285743663938054261784636657618500963023388685452249507539897685264243410992498786931764288143581917019 : Int) = (4728735075936553118810341787341597627632850280437306884735881655289952934518605333340229224658916388300865729509422988823867518618729993987408908453 : Int) * 1970149620139 * 3419719708436043495831841950166302572440768507764516666960562074953687997484791030747823379875623831494960538545159013266965551868534881669142171921 := rfl
  have hBridge32 : ((-q11EdgeS001G011082P03LogY) * q11EdgeS001G011082P03LogP6) = N3.frac (4728735075936553118810341787341597627632850280437306884735881655289952934518605333340229224658916388300865729509422988823867518618729993987408908453) (6737359484557122927089185047940825980972318605649496383475285743663938054261784636657618500963023388685452249507539897685264243410992498786931764288143581917019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1970149620139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1970149620139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3881489525733845994379321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-228873635413 : Int) * (-228873635413 : Int) * (3881489525733845994379321 : Int) = (52383140987162847680569 : Int) * 1970149620139 * 1970149620139 := rfl
  have hBridge37 : (q11EdgeS001G011082P03LogY * q11EdgeS001G011082P03LogY) = N3.frac (52383140987162847680569) (3881489525733845994379321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G011082P03LogY ^ 2) = (q11EdgeS001G011082P03LogY * q11EdgeS001G011082P03LogY) := pow_two q11EdgeS001G011082P03LogY
  have hBridge39 : (q11EdgeS001G011082P03LogY ^ 2) = N3.frac (52383140987162847680569) (3881489525733845994379321) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3881489525733845994379321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3881489525733845994379321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3881489525733845994379321 - (52383140987162847680569 : Int) * 1) * (3881489525733845994379321 : Int) = (3829106384746683146698752 : Int) * 1 * 3881489525733845994379321 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G011082P03LogY ^ 2)) = N3.frac (3829106384746683146698752) (3881489525733845994379321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6737359484557122927089185047940825980972318605649496383475285743663938054261784636657618500963023388685452249507539897685264243410992498786931764288143581917019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3881489525733845994379321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6646434583325029634669050143314222485809140467088161556146838365261853046911495957593391363591252087684435152357257458136372386587001858961120996011168998883328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3829106384746683146698752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4728735075936553118810341787341597627632850280437306884735881655289952934518605333340229224658916388300865729509422988823867518618729993987408908453 : Int) * 3881489525733845994379321 * (6646434583325029634669050143314222485809140467088161556146838365261853046911495957593391363591252087684435152357257458136372386587001858961120996011168998883328 : Int) = (4728735075936553118810341787341597627632850280437306884735881655289952934518605333340229224658916388300865729509422988823867518618729993987408908453 : Int) * 6737359484557122927089185047940825980972318605649496383475285743663938054261784636657618500963023388685452249507539897685264243410992498786931764288143581917019 * (3829106384746683146698752 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G011082P03LogY) * q11EdgeS001G011082P03LogP6) / ((1 : Rat) - (q11EdgeS001G011082P03LogY ^ 2))) = N3.frac (4728735075936553118810341787341597627632850280437306884735881655289952934518605333340229224658916388300865729509422988823867518618729993987408908453) (6646434583325029634669050143314222485809140467088161556146838365261853046911495957593391363591252087684435152357257458136372386587001858961120996011168998883328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6646434583325029634669050143314222485809140467088161556146838365261853046911495957593391363591252087684435152357257458136372386587001858961120996011168998883328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3323217291662514817334525071657111242904570233544080778073419182630926523455747978796695681795626043842217576178628729068186193293500929480560498005584499441664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4728735075936553118810341787341597627632850280437306884735881655289952934518605333340229224658916388300865729509422988823867518618729993987408908453 : Int) * (3323217291662514817334525071657111242904570233544080778073419182630926523455747978796695681795626043842217576178628729068186193293500929480560498005584499441664 : Int) = (4728735075936553118810341787341597627632850280437306884735881655289952934518605333340229224658916388300865729509422988823867518618729993987408908453 : Int) * 1 * 6646434583325029634669050143314222485809140467088161556146838365261853046911495957593391363591252087684435152357257458136372386587001858961120996011168998883328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G011082P03LogY) * q11EdgeS001G011082P03LogP6) / ((1 : Rat) - (q11EdgeS001G011082P03LogY ^ 2)))) = N3.frac (4728735075936553118810341787341597627632850280437306884735881655289952934518605333340229224658916388300865729509422988823867518618729993987408908453) (3323217291662514817334525071657111242904570233544080778073419182630926523455747978796695681795626043842217576178628729068186193293500929480560498005584499441664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G011082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G011082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G011082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G011082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((217659498091 : Int) * 1099511627776 - (870637992363 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G011082P03LogUp - q11EdgeS001G011082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (870637992363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (870637992363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (870637992363 : Int) = (1 : Int) * 1099511627776 * (870637992363 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G011082P03LogUp - q11EdgeS001G011082P03LogDown) / q11EdgeS001G011082P03LogDown) = N3.frac (1) (870637992363) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (6014430918650170749653500236760902393087027292254561588776675514052872296486523532324200453504629111921405654207065042621104886592389762635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3323217291662514817334525071657111242904570233544080778073419182630926523455747978796695681795626043842217576178628729068186193293500929480560498005584499441664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1279438657290068204673792152587987828518259539914471099558266385312906711530462971836727837491316026879253766828772060691251684417997857850015791732150032285040640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1403738813952555900099650319405587531487693436283821890673280456244395886331396300479533844202581678746366320061116039591000795575416471288 : Int) * 3323217291662514817334525071657111242904570233544080778073419182630926523455747978796695681795626043842217576178628729068186193293500929480560498005584499441664 - (4728735075936553118810341787341597627632850280437306884735881655289952934518605333340229224658916388300865729509422988823867518618729993987408908453 : Int) * 6014430918650170749653500236760902393087027292254561588776675514052872296486523532324200453504629111921405654207065042621104886592389762635) * (1279438657290068204673792152587987828518259539914471099558266385312906711530462971836727837491316026879253766828772060691251684417997857850015791732150032285040640 : Int) = (-298614736391957684389441445848398606943150279657981854668304568453380824189259123237413818984492786169520414746226232777069788454870530433150396688988259218278437 : Int) * 6014430918650170749653500236760902393087027292254561588776675514052872296486523532324200453504629111921405654207065042621104886592389762635 * 3323217291662514817334525071657111242904570233544080778073419182630926523455747978796695681795626043842217576178628729068186193293500929480560498005584499441664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G011082P03LogY * q11EdgeS001G011082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G011082P03LogY) * q11EdgeS001G011082P03LogP6) / ((1 : Rat) - (q11EdgeS001G011082P03LogY ^ 2))))) = N3.frac (-298614736391957684389441445848398606943150279657981854668304568453380824189259123237413818984492786169520414746226232777069788454870530433150396688988259218278437) (1279438657290068204673792152587987828518259539914471099558266385312906711530462971836727837491316026879253766828772060691251684417997857850015791732150032285040640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G011082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1279438657290068204673792152587987828518259539914471099558266385312906711530462971836727837491316026879253766828772060691251684417997857850015791732150032285040640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (122016778687483616320971694239424498416734651557395086246325148135462447312399193938896926640636065185475708659054952687382858697700296196939067052092555264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-298614736391957684389441445848398606943150279657981854668304568453380824189259123237413818984492786169520414746226232777069788454870530433150396688988259218278437 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1279438657290068204673792152587987828518259539914471099558266385312906711530462971836727837491316026879253766828772060691251684417997857850015791732150032285040640) * (122016778687483616320971694239424498416734651557395086246325148135462447312399193938896926640636065185475708659054952687382858697700296196939067052092555264000000000000000000000 : Int) = (140673051796728906768596533038214567980157348771650110478950479125938792371736531134781162620303251496179769006741069737891121650519851405079337831036234948337676528150333539051 : Int) * 1279438657290068204673792152587987828518259539914471099558266385312906711530462971836727837491316026879253766828772060691251684417997857850015791732150032285040640 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G011082P03LogY * q11EdgeS001G011082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G011082P03LogY) * q11EdgeS001G011082P03LogP6) / ((1 : Rat) - (q11EdgeS001G011082P03LogY ^ 2))))) + ((q11EdgeS001G011082P03LogK : Rat) * L2.lo)) = N3.frac (140673051796728906768596533038214567980157348771650110478950479125938792371736531134781162620303251496179769006741069737891121650519851405079337831036234948337676528150333539051) (122016778687483616320971694239424498416734651557395086246325148135462447312399193938896926640636065185475708659054952687382858697700296196939067052092555264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (6014430918650170749653500236760902393087027292254561588776675514052872296486523532324200453504629111921405654207065042621104886592389762635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3323217291662514817334525071657111242904570233544080778073419182630926523455747978796695681795626043842217576178628729068186193293500929480560498005584499441664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1279438657290068204673792152587987828518259539914471099558266385312906711530462971836727837491316026879253766828772060691251684417997857850015791732150032285040640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1403738813952555900099650319405587531487693436283821890673280456244395886331396300479533844202581678746366320061116039591000795575416471288 : Int) * 3323217291662514817334525071657111242904570233544080778073419182630926523455747978796695681795626043842217576178628729068186193293500929480560498005584499441664 + (4728735075936553118810341787341597627632850280437306884735881655289952934518605333340229224658916388300865729509422988823867518618729993987408908453 : Int) * 6014430918650170749653500236760902393087027292254561588776675514052872296486523532324200453504629111921405654207065042621104886592389762635) * (1279438657290068204673792152587987828518259539914471099558266385312906711530462971836727837491316026879253766828772060691251684417997857850015791732150032285040640 : Int) = (-298614736388316558380970299946914643766897249484704559952367842152134195314685859477834492877820809666533049127234566165347532753476152443813974593617954358769627 : Int) * 6014430918650170749653500236760902393087027292254561588776675514052872296486523532324200453504629111921405654207065042621104886592389762635 * 3323217291662514817334525071657111242904570233544080778073419182630926523455747978796695681795626043842217576178628729068186193293500929480560498005584499441664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G011082P03LogY * q11EdgeS001G011082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G011082P03LogY) * q11EdgeS001G011082P03LogP6) / ((1 : Rat) - (q11EdgeS001G011082P03LogY ^ 2))))) = N3.frac (-298614736388316558380970299946914643766897249484704559952367842152134195314685859477834492877820809666533049127234566165347532753476152443813974593617954358769627) (1279438657290068204673792152587987828518259539914471099558266385312906711530462971836727837491316026879253766828772060691251684417997857850015791732150032285040640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1279438657290068204673792152587987828518259539914471099558266385312906711530462971836727837491316026879253766828772060691251684417997857850015791732150032285040640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (870637992363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (426479552430022734891264050862662609506086513304823699852755461770968903843487657278909279163772008959751255609590686897083894805999285950005263910716677428346880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-298614736388316558380970299946914643766897249484704559952367842152134195314685859477834492877820809666533049127234566165347532753476152443813974593617954358769627 : Int) * 870637992363 + (1 : Int) * 1279438657290068204673792152587987828518259539914471099558266385312906711530462971836727837491316026879253766828772060691251684417997857850015791732150032285040640) * (426479552430022734891264050862662609506086513304823699852755461770968903843487657278909279163772008959751255609590686897083894805999285950005263910716677428346880 : Int) = (-99538245462282338961841110924701039608721528999795018414660706592234577162154691293971634457445965370830231771389310053794716823931173936718078468559418333445449 : Int) * 1279438657290068204673792152587987828518259539914471099558266385312906711530462971836727837491316026879253766828772060691251684417997857850015791732150032285040640 * 870637992363 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G011082P03LogY * q11EdgeS001G011082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G011082P03LogY) * q11EdgeS001G011082P03LogP6) / ((1 : Rat) - (q11EdgeS001G011082P03LogY ^ 2))))) + ((q11EdgeS001G011082P03LogUp - q11EdgeS001G011082P03LogDown) / q11EdgeS001G011082P03LogDown)) = N3.frac (-99538245462282338961841110924701039608721528999795018414660706592234577162154691293971634457445965370830231771389310053794716823931173936718078468559418333445449) (426479552430022734891264050862662609506086513304823699852755461770968903843487657278909279163772008959751255609590686897083894805999285950005263910716677428346880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G011082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (426479552430022734891264050862662609506086513304823699852755461770968903843487657278909279163772008959751255609590686897083894805999285950005263910716677428346880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (40672259562494538773657231413141499472244883852465028748775049378487482437466397979632308880212021728491902886351650895794286232566765398979689017364185088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-99538245462282338961841110924701039608721528999795018414660706592234577162154691293971634457445965370830231771389310053794716823931173936718078468559418333445449 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 426479552430022734891264050862662609506086513304823699852755461770968903843487657278909279163772008959751255609590686897083894805999285950005263910716677428346880) * (40672259562494538773657231413141499472244883852465028748775049378487482437466397979632308880212021728491902886351650895794286232566765398979689017364185088000000000000000000000 : Int) = (46891017265738766000886146947850049745875930735892951887039144635394731725113284773444101104503848978973552378564395080700980926351216310300934540663163213905442448148153351943 : Int) * 426479552430022734891264050862662609506086513304823699852755461770968903843487657278909279163772008959751255609590686897083894805999285950005263910716677428346880 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G011082P03LogY * q11EdgeS001G011082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G011082P03LogY) * q11EdgeS001G011082P03LogP6) / ((1 : Rat) - (q11EdgeS001G011082P03LogY ^ 2))))) + ((q11EdgeS001G011082P03LogUp - q11EdgeS001G011082P03LogDown) / q11EdgeS001G011082P03LogDown)) + ((q11EdgeS001G011082P03LogK : Rat) * L2.hi)) = N3.frac (46891017265738766000886146947850049745875930735892951887039144635394731725113284773444101104503848978973552378564395080700980926351216310300934540663163213905442448148153351943) (40672259562494538773657231413141499472244883852465028748775049378487482437466397979632308880212021728491902886351650895794286232566765398979689017364185088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (122016778687483616320971694239424498416734651557395086246325148135462447312399193938896926640636065185475708659054952687382858697700296196939067052092555264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1267626123464 : Int) * 122016778687483616320971694239424498416734651557395086246325148135462447312399193938896926640636065185475708659054952687382858697700296196939067052092555264000000000000000000000 ≤ (140673051796728906768596533038214567980157348771650110478950479125938792371736531134781162620303251496179769006741069737891121650519851405079337831036234948337676528150333539051 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59291259367247865443485646301463077704043613929985741204261671228789449764704560458309953015142541905460967603138596853215695189972023166015962246630870280321515959291872280576 rfl
  have hInt115 : (140673051796728906768596533038214567980157348771650110478950479125938792371736531134781162620303251496179769006741069737891121650519851405079337831036234948337676528150333539051 : Int) * 1099511627776 < ((1267626123464 : Int)+1) * 122016778687483616320971694239424498416734651557395086246325148135462447312399193938896926640636065185475708659054952687382858697700296196939067052092555264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62725519320235750877486047937961420712691037627409345042063476906672997547694633480586973625493523280014741055916355834167163507728273030923104805461684983678484040708127719423 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G011082P03LogY * q11EdgeS001G011082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G011082P03LogY) * q11EdgeS001G011082P03LogP6) / ((1 : Rat) - (q11EdgeS001G011082P03LogY ^ 2))))) + ((q11EdgeS001G011082P03LogK : Rat) * L2.lo))) = N3.frac (1267626123464) 1099511627776 := root129_rdn_cert (1267626123464 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (40672259562494538773657231413141499472244883852465028748775049378487482437466397979632308880212021728491902886351650895794286232566765398979689017364185088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1267626123469 : Int)-1) * 40672259562494538773657231413141499472244883852465028748775049378487482437466397979632308880212021728491902886351650895794286232566765398979689017364185088000000000000000000000 < (46891017265738766000886146947850049745875930735892951887039144635394731725113284773444101104503848978973552378564395080700980926351216310300934540663163213905442448148153351943 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35705491248158355853387851892069768864535049357170497881189428005874524821148057328589398109310511755871214720541739679743099416043701669041365560044259124862568803318542368767 rfl
  have hInt119 : (46891017265738766000886146947850049745875930735892951887039144635394731725113284773444101104503848978973552378564395080700980926351216310300934540663163213905442448148153351943 : Int) * 1099511627776 ≤ (1267626123469 : Int) * 40672259562494538773657231413141499472244883852465028748775049378487482437466397979632308880212021728491902886351650895794286232566765398979689017364185088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4966768314336182920269379521071730607709834495294530867585621372612957616318340651042910770901509972620688165809911216051186816523063729938323457319925963137431196681457631232 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G011082P03LogY * q11EdgeS001G011082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G011082P03LogY) * q11EdgeS001G011082P03LogP6) / ((1 : Rat) - (q11EdgeS001G011082P03LogY ^ 2))))) + ((q11EdgeS001G011082P03LogUp - q11EdgeS001G011082P03LogDown) / q11EdgeS001G011082P03LogDown)) + ((q11EdgeS001G011082P03LogK : Rat) * L2.hi))) = N3.frac (1267626123469) 1099511627776 := root129_rup_cert (1267626123469 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G011082P03LogPositive.lo = N3.frac (158453265433) (137438953472) := rfl
  have hBridge122 : q11EdgeS001G011082P03LogPositive.hi = N3.frac (1267626123469) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1267626123464 : Int) * 137438953472 = (158453265433 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G011082P03LogY * q11EdgeS001G011082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G011082P03LogY) * q11EdgeS001G011082P03LogP6) / ((1 : Rat) - (q11EdgeS001G011082P03LogY ^ 2))))) + ((q11EdgeS001G011082P03LogK : Rat) * L2.lo))) = q11EdgeS001G011082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1267626123469 : Int) * 1099511627776 = (1267626123469 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G011082P03LogY * q11EdgeS001G011082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G011082P03LogY) * q11EdgeS001G011082P03LogP6) / ((1 : Rat) - (q11EdgeS001G011082P03LogY ^ 2))))) + ((q11EdgeS001G011082P03LogUp - q11EdgeS001G011082P03LogDown) / q11EdgeS001G011082P03LogDown)) + ((q11EdgeS001G011082P03LogK : Rat) * L2.hi))) = q11EdgeS001G011082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G011082P03LogValue : QI := ⟨((158453265433 : Rat) / 137438953472), ((1267626123469 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G011082P03LogValue_exact : logI q11EdgeS001G011082P03LogArgument = q11EdgeS001G011082P03LogValue := by
  refine q11LogI082_exact q11EdgeS001G011082P03LogArgument q11EdgeS001G011082P03LogK q11EdgeS001G011082P03LogPositive q11EdgeS001G011082P03LogValue q11EdgeS001G011082P03LogK_exact q11EdgeS001G011082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P03LogArgument = N3.frac (4964475529180766069458714167143523876973201) (1567384670212841208400647459571543501562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1567384670212841208400647459571543501562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1567384670212841208400647459571543501562499 rfl
  have hInt7 : (0 : Int) * 1567384670212841208400647459571543501562500 < (4964475529180766069458714167143523876973201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4964475529180766069458714167143523876973200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G011082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G011082P03LogPositive.lo = N3.frac (158453265433) (137438953472) := rfl
  have hBridge10 : q11EdgeS001G011082P03LogPositive.hi = N3.frac (1267626123469) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G011082P03LogValue.lo = N3.frac (158453265433) (137438953472) := rfl
  have hBridge12 : q11EdgeS001G011082P03LogValue.hi = N3.frac (1267626123469) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (158453265433 : Int) * 137438953472 = (158453265433 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS001G011082P03LogPositive.lo = q11EdgeS001G011082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1267626123469 : Int) * 1099511627776 = (1267626123469 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G011082P03LogPositive.hi = q11EdgeS001G011082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G011082P03AtanMagnitude : Rat := ((2225236543375239675351 : Rat) / 113127605862500000000)
def q11EdgeS001G011082P03AtanReduced : Rat := ((113127605862500000000 : Rat) / 2225236543375239675351)
def q11EdgeS001G011082P03AtanRatio : Rat := ((113127605862500000000 : Rat) / 2225236543375239675351)
def q11EdgeS001G011082P03AtanDown : Rat := ((27948740649 : Rat) / 549755813888)
def q11EdgeS001G011082P03AtanUp : Rat := ((55897481299 : Rat) / 1099511627776)
def q11EdgeS001G011082P03AtanIndex : Nat := 0
theorem q11EdgeS001G011082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G011082P03AtanArgument = q11EdgeS001G011082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G011082P03AtanArgument = N3.frac (2225236543375239675351) (113127605862500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (113127605862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113127605862499999999 rfl
  have hInt5 : (0 : Int) * 113127605862500000000 ≤ (2225236543375239675351 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2225236543375239675351 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G011082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G011082P03AtanMagnitude = N3.frac (2225236543375239675351) (113127605862500000000) := rfl
  have hInt8 : (113127605862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (113127605862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2225236543375239675351 : Int) * 113127605862500000000 = (2225236543375239675351 : Int) * 113127605862500000000 := rfl
  have hBridge11 : q11EdgeS001G011082P03AtanArgument = q11EdgeS001G011082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G011082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G011082P03AtanMagnitude = q11EdgeS001G011082P03AtanReduced := by
  have hBridge1 : q11EdgeS001G011082P03AtanMagnitude = N3.frac (2225236543375239675351) (113127605862500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (113127605862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113127605862499999999 rfl
  have hInt5 : (1 : Int) * 113127605862500000000 < (2225236543375239675351 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2112108937512739675350 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G011082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (113127605862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2225236543375239675351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2225236543375239675351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 113127605862500000000 * (2225236543375239675351 : Int) = (113127605862500000000 : Int) * 1 * (2225236543375239675351 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G011082P03AtanMagnitude) = N3.frac (113127605862500000000) (2225236543375239675351) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G011082P03AtanReduced = N3.frac (113127605862500000000) (2225236543375239675351) := rfl
  have hInt14 : (2225236543375239675351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2225236543375239675351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (113127605862500000000 : Int) * 2225236543375239675351 = (113127605862500000000 : Int) * 2225236543375239675351 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G011082P03AtanMagnitude) = q11EdgeS001G011082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G011082P03AtanIndex_exact : atIdx q11EdgeS001G011082P03AtanReduced = q11EdgeS001G011082P03AtanIndex := by
  have hBridge1 : q11EdgeS001G011082P03AtanReduced = N3.frac (113127605862500000000) (2225236543375239675351) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2225236543375239675351 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2225236543375239675350 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (113127605862500000000 : Int) * 8 < (1 : Int) * 2225236543375239675351 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1320215696475239675350 rfl
  have hBridge13 : q11EdgeS001G011082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G011082P03AtanIndex]
theorem q11EdgeS001G011082P03AtanRatio_exact : (q11EdgeS001G011082P03AtanReduced - (q11EdgeS001G011082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G011082P03AtanReduced * ((q11EdgeS001G011082P03AtanIndex : Rat) / 4)) = q11EdgeS001G011082P03AtanRatio := by
  have hBridge1 : q11EdgeS001G011082P03AtanReduced = N3.frac (113127605862500000000) (2225236543375239675351) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G011082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G011082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G011082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G011082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2225236543375239675351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2225236543375239675351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((113127605862500000000 : Int) * 1 - (0 : Int) * 2225236543375239675351) * (2225236543375239675351 : Int) = (113127605862500000000 : Int) * 2225236543375239675351 * 1 := rfl
  have hBridge16 : (q11EdgeS001G011082P03AtanReduced - ((q11EdgeS001G011082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (113127605862500000000) (2225236543375239675351) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2225236543375239675351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (113127605862500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2225236543375239675351 * 1 := rfl
  have hBridge22 : (q11EdgeS001G011082P03AtanReduced * ((q11EdgeS001G011082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G011082P03AtanReduced * ((q11EdgeS001G011082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2225236543375239675351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2225236543375239675351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (113127605862500000000 : Int) * 1 * (2225236543375239675351 : Int) = (113127605862500000000 : Int) * 2225236543375239675351 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G011082P03AtanReduced - ((q11EdgeS001G011082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G011082P03AtanReduced * ((q11EdgeS001G011082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (113127605862500000000) (2225236543375239675351) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G011082P03AtanRatio = N3.frac (113127605862500000000) (2225236543375239675351) := rfl
  have hInt35 : (2225236543375239675351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2225236543375239675351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (113127605862500000000 : Int) * 2225236543375239675351 = (113127605862500000000 : Int) * 2225236543375239675351 := rfl
  have hBridge38 : ((q11EdgeS001G011082P03AtanReduced - ((q11EdgeS001G011082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G011082P03AtanReduced * ((q11EdgeS001G011082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G011082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G011082P03AtanDown_exact : rdn q11EdgeS001G011082P03AtanRatio = q11EdgeS001G011082P03AtanDown := by
  have hBridge1 : q11EdgeS001G011082P03AtanRatio = N3.frac (113127605862500000000) (2225236543375239675351) := rfl
  have hInt2 : 0 < (2225236543375239675351 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (55897481298 : Int) * 2225236543375239675351 ≤ (113127605862500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1335509887599885914402 rfl
  have hInt4 : (113127605862500000000 : Int) * 1099511627776 < ((55897481298 : Int)+1) * 2225236543375239675351 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 889726655775353760948 rfl
  have hBridge5 : (rdn q11EdgeS001G011082P03AtanRatio) = N3.frac (55897481298) 1099511627776 := root129_rdn_cert (55897481298 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G011082P03AtanDown = N3.frac (27948740649) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (55897481298 : Int) * 549755813888 = (27948740649 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G011082P03AtanRatio) = q11EdgeS001G011082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G011082P03AtanUp_exact : rup q11EdgeS001G011082P03AtanRatio = q11EdgeS001G011082P03AtanUp := by
  have hBridge1 : q11EdgeS001G011082P03AtanRatio = N3.frac (113127605862500000000) (2225236543375239675351) := rfl
  have hInt2 : 0 < (2225236543375239675351 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((55897481299 : Int)-1) * 2225236543375239675351 < (113127605862500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1335509887599885914401 rfl
  have hInt4 : (113127605862500000000 : Int) * 1099511627776 ≤ (55897481299 : Int) * 2225236543375239675351 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 889726655775353760949 rfl
  have hBridge5 : (rup q11EdgeS001G011082P03AtanRatio) = N3.frac (55897481299) 1099511627776 := root129_rup_cert (55897481299 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G011082P03AtanUp = N3.frac (55897481299) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (55897481299 : Int) * 1099511627776 = (55897481299 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G011082P03AtanRatio) = q11EdgeS001G011082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G011082P03AtanH0 : Rat := ((970030310811257881623410643758452099691055132647921359283544076688171206854417924452143114372752816916554415537696621933 : Rat) / (385 * 2 ^ 390))
def q11EdgeS001G011082P03AtanH1 : Rat := ((3207351984779059509875124368526214646714163789341592017278735154480231090159076818262409226967721 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS001G011082P03AtanH2 : Rat := ((2121821408000318221936437012153773039302451740782096236052608722902500813 : Rat) / (385 * 2 ^ 234))
def q11EdgeS001G011082P03AtanH3 : Rat := ((1002766828247521778499101057070327845086741271271 : Rat) / (77 * 2 ^ 156))
def q11EdgeS001G011082P03AtanH4 : Rat := ((3317515815005444645971175 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G011082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G011082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G011082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G011082P03AtanP1 : Rat := ((781132103865064941201 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G011082P03AtanP2 : Rat := ((610167363688662603252154303901089587322401 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G011082P03AtanP3 : Rat := ((476621316507925251127912028039411667617324380916189176095143601 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G011082P03AtanP4 : Rat := ((372304211710772658720420612478890980274471910456249989215243765263860936980716404801 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G011082P03AtanP5 : Rat := ((290818772171460395673647647704443251561569993333943537629592716021639775534161183428268629693033179106001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G011082P03AtanP6 : Rat := ((227167879349747859502419891006099076683083366913190094546537221636462825174284976618354206870279029390482810812777856811247201 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G011082P03AtanH6_exact : hsum (-q11EdgeS001G011082P03AtanDown ^ 2) 6 0 = q11EdgeS001G011082P03AtanH6 := by
  have hBridge1 : q11EdgeS001G011082P03AtanDown = N3.frac (27948740649) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27948740649 : Int) * (27948740649 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (781132103865064941201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G011082P03AtanDown * q11EdgeS001G011082P03AtanDown) = N3.frac (781132103865064941201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P03AtanDown ^ 2) = (q11EdgeS001G011082P03AtanDown * q11EdgeS001G011082P03AtanDown) := pow_two q11EdgeS001G011082P03AtanDown
  have hBridge8 : (q11EdgeS001G011082P03AtanDown ^ 2) = N3.frac (781132103865064941201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P03AtanDown ^ 2)) = N3.frac (-781132103865064941201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (781132103865064941201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G011082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G011082P03AtanH5_exact : hsum (-q11EdgeS001G011082P03AtanDown ^ 2) 5 1 = q11EdgeS001G011082P03AtanH5 := by
  have hBridge1 : q11EdgeS001G011082P03AtanDown = N3.frac (27948740649) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27948740649 : Int) * (27948740649 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (781132103865064941201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G011082P03AtanDown * q11EdgeS001G011082P03AtanDown) = N3.frac (781132103865064941201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P03AtanDown ^ 2) = (q11EdgeS001G011082P03AtanDown * q11EdgeS001G011082P03AtanDown) := pow_two q11EdgeS001G011082P03AtanDown
  have hBridge8 : (q11EdgeS001G011082P03AtanDown ^ 2) = N3.frac (781132103865064941201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P03AtanDown ^ 2)) = N3.frac (-781132103865064941201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (781132103865064941201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-781132103865064941201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G011082P03AtanDown ^ 2)) * q11EdgeS001G011082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G011082P03AtanDown ^ 2)) * q11EdgeS001G011082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G011082P03AtanDown ^ 2)) * q11EdgeS001G011082P03AtanH6)) = q11EdgeS001G011082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082P03AtanDown ^ 2) 5 0 q11EdgeS001G011082P03AtanH6 q11EdgeS001G011082P03AtanH5 q11EdgeS001G011082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5f3688d83b0633cf : q11EdgeS001G011082P03AtanH4 = N3.frac (3317515815005444645971175) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G011082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P03AtanH4_exact : hsum (-q11EdgeS001G011082P03AtanDown ^ 2) 4 2 = q11EdgeS001G011082P03AtanH4 := by
  have hBridge1 : q11EdgeS001G011082P03AtanDown = N3.frac (27948740649) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27948740649 : Int) * (27948740649 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (781132103865064941201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G011082P03AtanDown * q11EdgeS001G011082P03AtanDown) = N3.frac (781132103865064941201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P03AtanDown ^ 2) = (q11EdgeS001G011082P03AtanDown * q11EdgeS001G011082P03AtanDown) := pow_two q11EdgeS001G011082P03AtanDown
  have hBridge8 : (q11EdgeS001G011082P03AtanDown ^ 2) = N3.frac (781132103865064941201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P03AtanDown ^ 2)) = N3.frac (-781132103865064941201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (781132103865064941201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P03AtanH4 = N3.frac (3317515815005444645971175) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5f3688d83b0633cf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-781132103865064941201 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-781132103865064941201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G011082P03AtanDown ^ 2)) * q11EdgeS001G011082P03AtanH5) = N3.frac (-781132103865064941201) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-781132103865064941201 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3317515815005444645971175 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G011082P03AtanDown ^ 2)) * q11EdgeS001G011082P03AtanH5)) = N3.frac (3317515815005444645971175) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3317515815005444645971175 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3317515815005444645971175 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G011082P03AtanDown ^ 2)) * q11EdgeS001G011082P03AtanH5)) = q11EdgeS001G011082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082P03AtanDown ^ 2) 4 1 q11EdgeS001G011082P03AtanH5 q11EdgeS001G011082P03AtanH4 q11EdgeS001G011082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6b7a9007e310fd6a : q11EdgeS001G011082P03AtanH3 = N3.frac (1002766828247521778499101057070327845086741271271) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G011082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P03AtanH3_exact : hsum (-q11EdgeS001G011082P03AtanDown ^ 2) 3 3 = q11EdgeS001G011082P03AtanH3 := by
  have hBridge1 : q11EdgeS001G011082P03AtanDown = N3.frac (27948740649) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27948740649 : Int) * (27948740649 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (781132103865064941201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G011082P03AtanDown * q11EdgeS001G011082P03AtanDown) = N3.frac (781132103865064941201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P03AtanDown ^ 2) = (q11EdgeS001G011082P03AtanDown * q11EdgeS001G011082P03AtanDown) := pow_two q11EdgeS001G011082P03AtanDown
  have hBridge8 : (q11EdgeS001G011082P03AtanDown ^ 2) = N3.frac (781132103865064941201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P03AtanDown ^ 2)) = N3.frac (-781132103865064941201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (781132103865064941201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P03AtanH3 = N3.frac (1002766828247521778499101057070327845086741271271) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6b7a9007e310fd6a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082P03AtanH4 = N3.frac (3317515815005444645971175) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5f3688d83b0633cf
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-781132103865064941201 : Int) * (3317515815005444645971175 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-287935345353425395133180774588104418101764575 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082P03AtanDown ^ 2)) * q11EdgeS001G011082P03AtanH4) = N3.frac (-287935345353425395133180774588104418101764575) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-287935345353425395133180774588104418101764575 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1002766828247521778499101057070327845086741271271 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G011082P03AtanDown ^ 2)) * q11EdgeS001G011082P03AtanH4)) = N3.frac (1002766828247521778499101057070327845086741271271) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1002766828247521778499101057070327845086741271271 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1002766828247521778499101057070327845086741271271 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G011082P03AtanDown ^ 2)) * q11EdgeS001G011082P03AtanH4)) = q11EdgeS001G011082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082P03AtanDown ^ 2) 3 2 q11EdgeS001G011082P03AtanH4 q11EdgeS001G011082P03AtanH3 q11EdgeS001G011082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ffda292ae36b8820 : q11EdgeS001G011082P03AtanH2 = N3.frac (2121821408000318221936437012153773039302451740782096236052608722902500813) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G011082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P03AtanH2_exact : hsum (-q11EdgeS001G011082P03AtanDown ^ 2) 2 4 = q11EdgeS001G011082P03AtanH2 := by
  have hBridge1 : q11EdgeS001G011082P03AtanDown = N3.frac (27948740649) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27948740649 : Int) * (27948740649 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (781132103865064941201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G011082P03AtanDown * q11EdgeS001G011082P03AtanDown) = N3.frac (781132103865064941201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P03AtanDown ^ 2) = (q11EdgeS001G011082P03AtanDown * q11EdgeS001G011082P03AtanDown) := pow_two q11EdgeS001G011082P03AtanDown
  have hBridge8 : (q11EdgeS001G011082P03AtanDown ^ 2) = N3.frac (781132103865064941201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P03AtanDown ^ 2)) = N3.frac (-781132103865064941201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (781132103865064941201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P03AtanH2 = N3.frac (2121821408000318221936437012153773039302451740782096236052608722902500813) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ffda292ae36b8820
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082P03AtanH3 = N3.frac (1002766828247521778499101057070327845086741271271) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6b7a9007e310fd6a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-781132103865064941201 : Int) * (1002766828247521778499101057070327845086741271271 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-783293362235084918693558685510160010497964529276564587489747605536471 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082P03AtanDown ^ 2)) * q11EdgeS001G011082P03AtanH3) = N3.frac (-783293362235084918693558685510160010497964529276564587489747605536471) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-783293362235084918693558685510160010497964529276564587489747605536471 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2121821408000318221936437012153773039302451740782096236052608722902500813 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G011082P03AtanDown ^ 2)) * q11EdgeS001G011082P03AtanH3)) = N3.frac (2121821408000318221936437012153773039302451740782096236052608722902500813) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2121821408000318221936437012153773039302451740782096236052608722902500813 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2121821408000318221936437012153773039302451740782096236052608722902500813 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G011082P03AtanDown ^ 2)) * q11EdgeS001G011082P03AtanH3)) = q11EdgeS001G011082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082P03AtanDown ^ 2) 2 3 q11EdgeS001G011082P03AtanH3 q11EdgeS001G011082P03AtanH2 q11EdgeS001G011082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8b3167881437f6ee : q11EdgeS001G011082P03AtanH1 = N3.frac (3207351984779059509875124368526214646714163789341592017278735154480231090159076818262409226967721) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G011082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P03AtanH1_exact : hsum (-q11EdgeS001G011082P03AtanDown ^ 2) 1 5 = q11EdgeS001G011082P03AtanH1 := by
  have hBridge1 : q11EdgeS001G011082P03AtanDown = N3.frac (27948740649) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27948740649 : Int) * (27948740649 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (781132103865064941201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G011082P03AtanDown * q11EdgeS001G011082P03AtanDown) = N3.frac (781132103865064941201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P03AtanDown ^ 2) = (q11EdgeS001G011082P03AtanDown * q11EdgeS001G011082P03AtanDown) := pow_two q11EdgeS001G011082P03AtanDown
  have hBridge8 : (q11EdgeS001G011082P03AtanDown ^ 2) = N3.frac (781132103865064941201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P03AtanDown ^ 2)) = N3.frac (-781132103865064941201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (781132103865064941201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P03AtanH1 = N3.frac (3207351984779059509875124368526214646714163789341592017278735154480231090159076818262409226967721) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8b3167881437f6ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082P03AtanH2 = N3.frac (2121821408000318221936437012153773039302451740782096236052608722902500813) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ffda292ae36b8820
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-781132103865064941201 : Int) * (2121821408000318221936437012153773039302451740782096236052608722902500813 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-1657422820457222908921248089279446045853269577947604174810962844551348105238211306853699696413 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082P03AtanDown ^ 2)) * q11EdgeS001G011082P03AtanH2) = N3.frac (-1657422820457222908921248089279446045853269577947604174810962844551348105238211306853699696413) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-1657422820457222908921248089279446045853269577947604174810962844551348105238211306853699696413 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3207351984779059509875124368526214646714163789341592017278735154480231090159076818262409226967721 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G011082P03AtanDown ^ 2)) * q11EdgeS001G011082P03AtanH2)) = N3.frac (3207351984779059509875124368526214646714163789341592017278735154480231090159076818262409226967721) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3207351984779059509875124368526214646714163789341592017278735154480231090159076818262409226967721 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3207351984779059509875124368526214646714163789341592017278735154480231090159076818262409226967721 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G011082P03AtanDown ^ 2)) * q11EdgeS001G011082P03AtanH2)) = q11EdgeS001G011082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082P03AtanDown ^ 2) 1 4 q11EdgeS001G011082P03AtanH2 q11EdgeS001G011082P03AtanH1 q11EdgeS001G011082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bda58df5a3e1474c : q11EdgeS001G011082P03AtanH0 = N3.frac (970030310811257881623410643758452099691055132647921359283544076688171206854417924452143114372752816916554415537696621933) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G011082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P03AtanH0_exact : hsum (-q11EdgeS001G011082P03AtanDown ^ 2) 0 6 = q11EdgeS001G011082P03AtanH0 := by
  have hBridge1 : q11EdgeS001G011082P03AtanDown = N3.frac (27948740649) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27948740649 : Int) * (27948740649 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (781132103865064941201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G011082P03AtanDown * q11EdgeS001G011082P03AtanDown) = N3.frac (781132103865064941201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P03AtanDown ^ 2) = (q11EdgeS001G011082P03AtanDown * q11EdgeS001G011082P03AtanDown) := pow_two q11EdgeS001G011082P03AtanDown
  have hBridge8 : (q11EdgeS001G011082P03AtanDown ^ 2) = N3.frac (781132103865064941201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P03AtanDown ^ 2)) = N3.frac (-781132103865064941201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (781132103865064941201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P03AtanH0 = N3.frac (970030310811257881623410643758452099691055132647921359283544076688171206854417924452143114372752816916554415537696621933) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bda58df5a3e1474c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082P03AtanH1 = N3.frac (3207351984779059509875124368526214646714163789341592017278735154480231090159076818262409226967721) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8b3167881437f6ee
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-781132103865064941201 : Int) * (3207351984779059509875124368526214646714163789341592017278735154480231090159076818262409226967721 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-835121867902086167144904309086544466109642976347246614701872792443377595273345013104406147611504472920898143463324307 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082P03AtanDown ^ 2)) * q11EdgeS001G011082P03AtanH1) = N3.frac (-835121867902086167144904309086544466109642976347246614701872792443377595273345013104406147611504472920898143463324307) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-835121867902086167144904309086544466109642976347246614701872792443377595273345013104406147611504472920898143463324307 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970030310811257881623410643758452099691055132647921359283544076688171206854417924452143114372752816916554415537696621933 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G011082P03AtanDown ^ 2)) * q11EdgeS001G011082P03AtanH1)) = N3.frac (970030310811257881623410643758452099691055132647921359283544076688171206854417924452143114372752816916554415537696621933) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970030310811257881623410643758452099691055132647921359283544076688171206854417924452143114372752816916554415537696621933 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970030310811257881623410643758452099691055132647921359283544076688171206854417924452143114372752816916554415537696621933 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G011082P03AtanDown ^ 2)) * q11EdgeS001G011082P03AtanH1)) = q11EdgeS001G011082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082P03AtanDown ^ 2) 0 5 q11EdgeS001G011082P03AtanH1 q11EdgeS001G011082P03AtanH0 q11EdgeS001G011082P03AtanH1_exact hBridge33
theorem q11EdgeS001G011082P03AtanP0_exact : (q11EdgeS001G011082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G011082P03AtanP0 := by
  have hBridge1 : q11EdgeS001G011082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G011082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6095cd7bd5c14176 : q11EdgeS001G011082P03AtanP1 = N3.frac (781132103865064941201) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G011082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P03AtanP1_exact : (q11EdgeS001G011082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G011082P03AtanP1 := by
  have hBridge1 : q11EdgeS001G011082P03AtanP1 = N3.frac (781132103865064941201) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6095cd7bd5c14176
  have hBridge2 : q11EdgeS001G011082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G011082P03AtanDown = N3.frac (27948740649) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27948740649 : Int) * (27948740649 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (781132103865064941201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G011082P03AtanDown * q11EdgeS001G011082P03AtanDown) = N3.frac (781132103865064941201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P03AtanDown ^ 2) = (q11EdgeS001G011082P03AtanDown * q11EdgeS001G011082P03AtanDown) := pow_two q11EdgeS001G011082P03AtanDown
  have hBridge10 : (q11EdgeS001G011082P03AtanDown ^ 2) = N3.frac (781132103865064941201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (781132103865064941201 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (781132103865064941201 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P03AtanP0 * (q11EdgeS001G011082P03AtanDown ^ 2)) = N3.frac (781132103865064941201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (781132103865064941201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (781132103865064941201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082P03AtanP0 * (q11EdgeS001G011082P03AtanDown ^ 2)) = q11EdgeS001G011082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P03AtanDown ^ 2) 0 q11EdgeS001G011082P03AtanP0 q11EdgeS001G011082P03AtanP1 q11EdgeS001G011082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7d0623a7459798d4 : q11EdgeS001G011082P03AtanP2 = N3.frac (610167363688662603252154303901089587322401) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G011082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P03AtanP2_exact : (q11EdgeS001G011082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G011082P03AtanP2 := by
  have hBridge1 : q11EdgeS001G011082P03AtanP2 = N3.frac (610167363688662603252154303901089587322401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7d0623a7459798d4
  have hBridge2 : q11EdgeS001G011082P03AtanP1 = N3.frac (781132103865064941201) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6095cd7bd5c14176
  have hBridge3 : q11EdgeS001G011082P03AtanDown = N3.frac (27948740649) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27948740649 : Int) * (27948740649 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (781132103865064941201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G011082P03AtanDown * q11EdgeS001G011082P03AtanDown) = N3.frac (781132103865064941201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P03AtanDown ^ 2) = (q11EdgeS001G011082P03AtanDown * q11EdgeS001G011082P03AtanDown) := pow_two q11EdgeS001G011082P03AtanDown
  have hBridge10 : (q11EdgeS001G011082P03AtanDown ^ 2) = N3.frac (781132103865064941201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (781132103865064941201 : Int) * (781132103865064941201 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (610167363688662603252154303901089587322401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P03AtanP1 * (q11EdgeS001G011082P03AtanDown ^ 2)) = N3.frac (610167363688662603252154303901089587322401) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (610167363688662603252154303901089587322401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (610167363688662603252154303901089587322401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082P03AtanP1 * (q11EdgeS001G011082P03AtanDown ^ 2)) = q11EdgeS001G011082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P03AtanDown ^ 2) 1 q11EdgeS001G011082P03AtanP1 q11EdgeS001G011082P03AtanP2 q11EdgeS001G011082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_84a401e98adcf697 : q11EdgeS001G011082P03AtanP3 = N3.frac (476621316507925251127912028039411667617324380916189176095143601) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G011082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P03AtanP3_exact : (q11EdgeS001G011082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G011082P03AtanP3 := by
  have hBridge1 : q11EdgeS001G011082P03AtanP3 = N3.frac (476621316507925251127912028039411667617324380916189176095143601) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_84a401e98adcf697
  have hBridge2 : q11EdgeS001G011082P03AtanP2 = N3.frac (610167363688662603252154303901089587322401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7d0623a7459798d4
  have hBridge3 : q11EdgeS001G011082P03AtanDown = N3.frac (27948740649) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27948740649 : Int) * (27948740649 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (781132103865064941201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G011082P03AtanDown * q11EdgeS001G011082P03AtanDown) = N3.frac (781132103865064941201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P03AtanDown ^ 2) = (q11EdgeS001G011082P03AtanDown * q11EdgeS001G011082P03AtanDown) := pow_two q11EdgeS001G011082P03AtanDown
  have hBridge10 : (q11EdgeS001G011082P03AtanDown ^ 2) = N3.frac (781132103865064941201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (610167363688662603252154303901089587322401 : Int) * (781132103865064941201 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (476621316507925251127912028039411667617324380916189176095143601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P03AtanP2 * (q11EdgeS001G011082P03AtanDown ^ 2)) = N3.frac (476621316507925251127912028039411667617324380916189176095143601) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (476621316507925251127912028039411667617324380916189176095143601 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (476621316507925251127912028039411667617324380916189176095143601 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082P03AtanP2 * (q11EdgeS001G011082P03AtanDown ^ 2)) = q11EdgeS001G011082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P03AtanDown ^ 2) 2 q11EdgeS001G011082P03AtanP2 q11EdgeS001G011082P03AtanP3 q11EdgeS001G011082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ae6e0ec8539d728d : q11EdgeS001G011082P03AtanP4 = N3.frac (372304211710772658720420612478890980274471910456249989215243765263860936980716404801) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G011082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P03AtanP4_exact : (q11EdgeS001G011082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G011082P03AtanP4 := by
  have hBridge1 : q11EdgeS001G011082P03AtanP4 = N3.frac (372304211710772658720420612478890980274471910456249989215243765263860936980716404801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ae6e0ec8539d728d
  have hBridge2 : q11EdgeS001G011082P03AtanP3 = N3.frac (476621316507925251127912028039411667617324380916189176095143601) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_84a401e98adcf697
  have hBridge3 : q11EdgeS001G011082P03AtanDown = N3.frac (27948740649) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27948740649 : Int) * (27948740649 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (781132103865064941201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G011082P03AtanDown * q11EdgeS001G011082P03AtanDown) = N3.frac (781132103865064941201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P03AtanDown ^ 2) = (q11EdgeS001G011082P03AtanDown * q11EdgeS001G011082P03AtanDown) := pow_two q11EdgeS001G011082P03AtanDown
  have hBridge10 : (q11EdgeS001G011082P03AtanDown ^ 2) = N3.frac (781132103865064941201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (476621316507925251127912028039411667617324380916189176095143601 : Int) * (781132103865064941201 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (372304211710772658720420612478890980274471910456249989215243765263860936980716404801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P03AtanP3 * (q11EdgeS001G011082P03AtanDown ^ 2)) = N3.frac (372304211710772658720420612478890980274471910456249989215243765263860936980716404801) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (372304211710772658720420612478890980274471910456249989215243765263860936980716404801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (372304211710772658720420612478890980274471910456249989215243765263860936980716404801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082P03AtanP3 * (q11EdgeS001G011082P03AtanDown ^ 2)) = q11EdgeS001G011082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P03AtanDown ^ 2) 3 q11EdgeS001G011082P03AtanP3 q11EdgeS001G011082P03AtanP4 q11EdgeS001G011082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_776ec162b02d46f2 : q11EdgeS001G011082P03AtanP5 = N3.frac (290818772171460395673647647704443251561569993333943537629592716021639775534161183428268629693033179106001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G011082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P03AtanP5_exact : (q11EdgeS001G011082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G011082P03AtanP5 := by
  have hBridge1 : q11EdgeS001G011082P03AtanP5 = N3.frac (290818772171460395673647647704443251561569993333943537629592716021639775534161183428268629693033179106001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_776ec162b02d46f2
  have hBridge2 : q11EdgeS001G011082P03AtanP4 = N3.frac (372304211710772658720420612478890980274471910456249989215243765263860936980716404801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ae6e0ec8539d728d
  have hBridge3 : q11EdgeS001G011082P03AtanDown = N3.frac (27948740649) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27948740649 : Int) * (27948740649 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (781132103865064941201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G011082P03AtanDown * q11EdgeS001G011082P03AtanDown) = N3.frac (781132103865064941201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P03AtanDown ^ 2) = (q11EdgeS001G011082P03AtanDown * q11EdgeS001G011082P03AtanDown) := pow_two q11EdgeS001G011082P03AtanDown
  have hBridge10 : (q11EdgeS001G011082P03AtanDown ^ 2) = N3.frac (781132103865064941201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (372304211710772658720420612478890980274471910456249989215243765263860936980716404801 : Int) * (781132103865064941201 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (290818772171460395673647647704443251561569993333943537629592716021639775534161183428268629693033179106001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P03AtanP4 * (q11EdgeS001G011082P03AtanDown ^ 2)) = N3.frac (290818772171460395673647647704443251561569993333943537629592716021639775534161183428268629693033179106001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (290818772171460395673647647704443251561569993333943537629592716021639775534161183428268629693033179106001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (290818772171460395673647647704443251561569993333943537629592716021639775534161183428268629693033179106001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082P03AtanP4 * (q11EdgeS001G011082P03AtanDown ^ 2)) = q11EdgeS001G011082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P03AtanDown ^ 2) 4 q11EdgeS001G011082P03AtanP4 q11EdgeS001G011082P03AtanP5 q11EdgeS001G011082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cdf5df18f910388b : q11EdgeS001G011082P03AtanP6 = N3.frac (227167879349747859502419891006099076683083366913190094546537221636462825174284976618354206870279029390482810812777856811247201) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G011082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P03AtanP6_exact : (q11EdgeS001G011082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G011082P03AtanP6 := by
  have hBridge1 : q11EdgeS001G011082P03AtanP6 = N3.frac (227167879349747859502419891006099076683083366913190094546537221636462825174284976618354206870279029390482810812777856811247201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_cdf5df18f910388b
  have hBridge2 : q11EdgeS001G011082P03AtanP5 = N3.frac (290818772171460395673647647704443251561569993333943537629592716021639775534161183428268629693033179106001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_776ec162b02d46f2
  have hBridge3 : q11EdgeS001G011082P03AtanDown = N3.frac (27948740649) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27948740649 : Int) * (27948740649 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (781132103865064941201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G011082P03AtanDown * q11EdgeS001G011082P03AtanDown) = N3.frac (781132103865064941201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P03AtanDown ^ 2) = (q11EdgeS001G011082P03AtanDown * q11EdgeS001G011082P03AtanDown) := pow_two q11EdgeS001G011082P03AtanDown
  have hBridge10 : (q11EdgeS001G011082P03AtanDown ^ 2) = N3.frac (781132103865064941201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (290818772171460395673647647704443251561569993333943537629592716021639775534161183428268629693033179106001 : Int) * (781132103865064941201 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (227167879349747859502419891006099076683083366913190094546537221636462825174284976618354206870279029390482810812777856811247201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P03AtanP5 * (q11EdgeS001G011082P03AtanDown ^ 2)) = N3.frac (227167879349747859502419891006099076683083366913190094546537221636462825174284976618354206870279029390482810812777856811247201) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (227167879349747859502419891006099076683083366913190094546537221636462825174284976618354206870279029390482810812777856811247201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (227167879349747859502419891006099076683083366913190094546537221636462825174284976618354206870279029390482810812777856811247201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082P03AtanP5 * (q11EdgeS001G011082P03AtanDown ^ 2)) = q11EdgeS001G011082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P03AtanDown ^ 2) 5 q11EdgeS001G011082P03AtanP5 q11EdgeS001G011082P03AtanP6 q11EdgeS001G011082P03AtanP5_exact hBridge19
def q11EdgeS001G011082P03AtanSeries : QI := ⟨((106519854059784067520327252304292213909039064750706188592118177537784019412432442207313063111252407973087814390704919614995412334812833901586299951091162359 : Rat) / (5005 * 2 ^ 507)), ((106519854061691341878623376178838775288930210941648028198959245133676663671897990135549245094186399804365187237722214122440106064827536688682457442173182729 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G011082P03AtanShifted : QI := ⟨((106519854059784067520327252304292213909039064750706188592118177537784019412432442207313063111252407973087814390704919614995412334812833901586299951091162359 : Rat) / (5005 * 2 ^ 507)), ((106519854061691341878623376178838775288930210941648028198959245133676663671897990135549245094186399804365187237722214122440106064827536688682457442173182729 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G011082P03AtanPositive : QI := ⟨((60797540295652207254744189491395231982907829503712195799733751449453269077532739012228801318715791091206147198439178538307894476159433262979614917231810853624684433952219 : Rat) / (95462799072265625 * 2 ^ 507)), ((60797540295688585626341125691914020950382145059815330054403349368874995102029550437218915869488981501161733891378090561921450650563808400433702788921603495474744361693733 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS001G011082P03AtanValue : QI := ⟨((835629713469 : Rat) / 549755813888), ((417814856735 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_74de124998f45c8b : q11EdgeS001G011082P03AtanSeries.lo = N3.frac (106519854059784067520327252304292213909039064750706188592118177537784019412432442207313063111252407973087814390704919614995412334812833901586299951091162359) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G011082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_57e6100945071d87 : q11EdgeS001G011082P03AtanSeries.hi = N3.frac (106519854061691341878623376178838775288930210941648028198959245133676663671897990135549245094186399804365187237722214122440106064827536688682457442173182729) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G011082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P03AtanSeries_exact : atser q11EdgeS001G011082P03AtanRatio = q11EdgeS001G011082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G011082P03AtanRatio q11EdgeS001G011082P03AtanDown q11EdgeS001G011082P03AtanUp q11EdgeS001G011082P03AtanH0 q11EdgeS001G011082P03AtanP6 q11EdgeS001G011082P03AtanSeries
    q11EdgeS001G011082P03AtanDown_exact q11EdgeS001G011082P03AtanUp_exact q11EdgeS001G011082P03AtanH0_exact q11EdgeS001G011082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P03AtanDown = N3.frac (27948740649) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G011082P03AtanUp = N3.frac (55897481299) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G011082P03AtanH0 = N3.frac (970030310811257881623410643758452099691055132647921359283544076688171206854417924452143114372752816916554415537696621933) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bda58df5a3e1474c
  have hBridge7 : q11EdgeS001G011082P03AtanP6 = N3.frac (227167879349747859502419891006099076683083366913190094546537221636462825174284976618354206870279029390482810812777856811247201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_cdf5df18f910388b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (27948740649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27948740649 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G011082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (27948740649 : Int) * (970030310811257881623410643758452099691055132647921359283544076688171206854417924452143114372752816916554415537696621933 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (27111125578532707322949847169231108335954792927537046699563321852917863906483457670369823315835212792184959234558858769248822054517 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G011082P03AtanDown * q11EdgeS001G011082P03AtanH0) = N3.frac (27111125578532707322949847169231108335954792927537046699563321852917863906483457670369823315835212792184959234558858769248822054517) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (27948740649 : Int) * (227167879349747859502419891006099076683083366913190094546537221636462825174284976618354206870279029390482810812777856811247201 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (6349056143729425688776023721628310771413860187502457649716958068542530862525919035523410781035522578698052628298861215267606166976173449 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G011082P03AtanDown * q11EdgeS001G011082P03AtanP6) = N3.frac (6349056143729425688776023721628310771413860187502457649716958068542530862525919035523410781035522578698052628298861215267606166976173449) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (6349056143729425688776023721628310771413860187502457649716958068542530862525919035523410781035522578698052628298861215267606166976173449 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (6349056143729425688776023721628310771413860187502457649716958068542530862525919035523410781035522578698052628298861215267606166976173449 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G011082P03AtanDown * q11EdgeS001G011082P03AtanP6) / (13 : Rat)) = N3.frac (6349056143729425688776023721628310771413860187502457649716958068542530862525919035523410781035522578698052628298861215267606166976173449) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((27111125578532707322949847169231108335954792927537046699563321852917863906483457670369823315835212792184959234558858769248822054517 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (6349056143729425688776023721628310771413860187502457649716958068542530862525919035523410781035522578698052628298861215267606166976173449 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (106519854059784067520327252304292213909039064750706188592118177537784019412432442207313063111252407973087814390704919614995412334812833901586299951091162359 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G011082P03AtanDown * q11EdgeS001G011082P03AtanH0) - ((q11EdgeS001G011082P03AtanDown * q11EdgeS001G011082P03AtanP6) / (13 : Rat))) = N3.frac (106519854059784067520327252304292213909039064750706188592118177537784019412432442207313063111252407973087814390704919614995412334812833901586299951091162359) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((27111125578532707322949847169231108335954792927537046699563321852917863906483457670369823315835212792184959234558858769248822054517 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (6349056143729425688776023721628310771413860187502457649716958068542530862525919035523410781035522578698052628298861215267606166976173449 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (106519854059784072409100482975949994266577330404505482580790521914676409694490154985061827256210065326114115788057305212495936124935969657643048522744718089 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G011082P03AtanDown * q11EdgeS001G011082P03AtanH0) + ((q11EdgeS001G011082P03AtanDown * q11EdgeS001G011082P03AtanP6) / (13 : Rat))) = N3.frac (106519854059784072409100482975949994266577330404505482580790521914676409694490154985061827256210065326114115788057305212495936124935969657643048522744718089) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((55897481299 : Int) * 549755813888 - (27948740649 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G011082P03AtanUp - q11EdgeS001G011082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((106519854059784072409100482975949994266577330404505482580790521914676409694490154985061827256210065326114115788057305212495936124935969657643048522744718089 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (106519854061691341878623376178838775288930210941648028198959245133676663671897990135549245094186399804365187237722214122440106064827536688682457442173182729 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G011082P03AtanDown * q11EdgeS001G011082P03AtanH0) + ((q11EdgeS001G011082P03AtanDown * q11EdgeS001G011082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G011082P03AtanUp - q11EdgeS001G011082P03AtanDown)) = N3.frac (106519854061691341878623376178838775288930210941648028198959245133676663671897990135549245094186399804365187237722214122440106064827536688682457442173182729) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G011082P03AtanSeries.lo = N3.frac (106519854059784067520327252304292213909039064750706188592118177537784019412432442207313063111252407973087814390704919614995412334812833901586299951091162359) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_74de124998f45c8b
  have hBridge52 : q11EdgeS001G011082P03AtanSeries.hi = N3.frac (106519854061691341878623376178838775288930210941648028198959245133676663671897990135549245094186399804365187237722214122440106064827536688682457442173182729) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_57e6100945071d87
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (106519854059784067520327252304292213909039064750706188592118177537784019412432442207313063111252407973087814390704919614995412334812833901586299951091162359 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (106519854059784067520327252304292213909039064750706188592118177537784019412432442207313063111252407973087814390704919614995412334812833901586299951091162359 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G011082P03AtanDown * q11EdgeS001G011082P03AtanH0) - ((q11EdgeS001G011082P03AtanDown * q11EdgeS001G011082P03AtanP6) / (13 : Rat))) = q11EdgeS001G011082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (106519854061691341878623376178838775288930210941648028198959245133676663671897990135549245094186399804365187237722214122440106064827536688682457442173182729 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (106519854061691341878623376178838775288930210941648028198959245133676663671897990135549245094186399804365187237722214122440106064827536688682457442173182729 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G011082P03AtanDown * q11EdgeS001G011082P03AtanH0) + ((q11EdgeS001G011082P03AtanDown * q11EdgeS001G011082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G011082P03AtanUp - q11EdgeS001G011082P03AtanDown)) = q11EdgeS001G011082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0991c89c63059e26 : q11EdgeS001G011082P03AtanShifted.lo = N3.frac (106519854059784067520327252304292213909039064750706188592118177537784019412432442207313063111252407973087814390704919614995412334812833901586299951091162359) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G011082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_33072ec122279aa2 : q11EdgeS001G011082P03AtanShifted.hi = N3.frac (106519854061691341878623376178838775288930210941648028198959245133676663671897990135549245094186399804365187237722214122440106064827536688682457442173182729) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G011082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P03AtanShifted_exact : atanS q11EdgeS001G011082P03AtanReduced = q11EdgeS001G011082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G011082P03AtanReduced q11EdgeS001G011082P03AtanRatio q11EdgeS001G011082P03AtanIndex q11EdgeS001G011082P03AtanSeries q11EdgeS001G011082P03AtanShifted
    q11EdgeS001G011082P03AtanIndex_exact q11EdgeS001G011082P03AtanRatio_exact q11EdgeS001G011082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P03AtanSeries.lo = N3.frac (106519854059784067520327252304292213909039064750706188592118177537784019412432442207313063111252407973087814390704919614995412334812833901586299951091162359) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_74de124998f45c8b
  have hBridge5 : q11EdgeS001G011082P03AtanSeries.hi = N3.frac (106519854061691341878623376178838775288930210941648028198959245133676663671897990135549245094186399804365187237722214122440106064827536688682457442173182729) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_57e6100945071d87
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (106519854059784067520327252304292213909039064750706188592118177537784019412432442207313063111252407973087814390704919614995412334812833901586299951091162359 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (106519854059784067520327252304292213909039064750706188592118177537784019412432442207313063111252407973087814390704919614995412334812833901586299951091162359 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G011082P03AtanSeries.lo) = N3.frac (106519854059784067520327252304292213909039064750706188592118177537784019412432442207313063111252407973087814390704919614995412334812833901586299951091162359) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (106519854061691341878623376178838775288930210941648028198959245133676663671897990135549245094186399804365187237722214122440106064827536688682457442173182729 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (106519854061691341878623376178838775288930210941648028198959245133676663671897990135549245094186399804365187237722214122440106064827536688682457442173182729 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G011082P03AtanSeries.hi) = N3.frac (106519854061691341878623376178838775288930210941648028198959245133676663671897990135549245094186399804365187237722214122440106064827536688682457442173182729) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G011082P03AtanShifted.lo = N3.frac (106519854059784067520327252304292213909039064750706188592118177537784019412432442207313063111252407973087814390704919614995412334812833901586299951091162359) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0991c89c63059e26
  have hBridge17 : q11EdgeS001G011082P03AtanShifted.hi = N3.frac (106519854061691341878623376178838775288930210941648028198959245133676663671897990135549245094186399804365187237722214122440106064827536688682457442173182729) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_33072ec122279aa2
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (106519854059784067520327252304292213909039064750706188592118177537784019412432442207313063111252407973087814390704919614995412334812833901586299951091162359 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (106519854059784067520327252304292213909039064750706188592118177537784019412432442207313063111252407973087814390704919614995412334812833901586299951091162359 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G011082P03AtanSeries.lo) = q11EdgeS001G011082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (106519854061691341878623376178838775288930210941648028198959245133676663671897990135549245094186399804365187237722214122440106064827536688682457442173182729 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (106519854061691341878623376178838775288930210941648028198959245133676663671897990135549245094186399804365187237722214122440106064827536688682457442173182729 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G011082P03AtanSeries.hi) = q11EdgeS001G011082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G011082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_728fa403a9ca326b : q11EdgeS001G011082P03AtanPositive.lo = N3.frac (60797540295652207254744189491395231982907829503712195799733751449453269077532739012228801318715791091206147198439178538307894476159433262979614917231810853624684433952219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G011082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_475808e4a5914072 : q11EdgeS001G011082P03AtanPositive.hi = N3.frac (60797540295688585626341125691914020950382145059815330054403349368874995102029550437218915869488981501161733891378090561921450650563808400433702788921603495474744361693733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G011082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P03AtanPositive_exact : atanP q11EdgeS001G011082P03AtanMagnitude = q11EdgeS001G011082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G011082P03AtanMagnitude q11EdgeS001G011082P03AtanReduced q11EdgeS001G011082P03AtanShifted q11EdgeS001G011082P03AtanPositive
    q11EdgeS001G011082P03AtanReduced_exact q11EdgeS001G011082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P03AtanMagnitude = N3.frac (2225236543375239675351) (113127605862500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (113127605862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113127605862499999999 rfl
  have hInt7 : (1 : Int) * 113127605862500000000 < (2225236543375239675351 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2112108937512739675350 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G011082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G011082P03AtanShifted.lo = N3.frac (106519854059784067520327252304292213909039064750706188592118177537784019412432442207313063111252407973087814390704919614995412334812833901586299951091162359) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0991c89c63059e26
  have hBridge24 : q11EdgeS001G011082P03AtanShifted.hi = N3.frac (106519854061691341878623376178838775288930210941648028198959245133676663671897990135549245094186399804365187237722214122440106064827536688682457442173182729) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_33072ec122279aa2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (106519854061691341878623376178838775288930210941648028198959245133676663671897990135549245094186399804365187237722214122440106064827536688682457442173182729 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60797540295652207254744189491395231982907829503712195799733751449453269077532739012228801318715791091206147198439178538307894476159433262979614917231810853624684433952219 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G011082P03AtanShifted.hi) = N3.frac (60797540295652207254744189491395231982907829503712195799733751449453269077532739012228801318715791091206147198439178538307894476159433262979614917231810853624684433952219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (106519854059784067520327252304292213909039064750706188592118177537784019412432442207313063111252407973087814390704919614995412334812833901586299951091162359 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60797540295688585626341125691914020950382145059815330054403349368874995102029550437218915869488981501161733891378090561921450650563808400433702788921603495474744361693733 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G011082P03AtanShifted.lo) = N3.frac (60797540295688585626341125691914020950382145059815330054403349368874995102029550437218915869488981501161733891378090561921450650563808400433702788921603495474744361693733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G011082P03AtanPositive.lo = N3.frac (60797540295652207254744189491395231982907829503712195799733751449453269077532739012228801318715791091206147198439178538307894476159433262979614917231810853624684433952219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_728fa403a9ca326b
  have hBridge46 : q11EdgeS001G011082P03AtanPositive.hi = N3.frac (60797540295688585626341125691914020950382145059815330054403349368874995102029550437218915869488981501161733891378090561921450650563808400433702788921603495474744361693733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_475808e4a5914072
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (60797540295652207254744189491395231982907829503712195799733751449453269077532739012228801318715791091206147198439178538307894476159433262979614917231810853624684433952219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60797540295652207254744189491395231982907829503712195799733751449453269077532739012228801318715791091206147198439178538307894476159433262979614917231810853624684433952219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G011082P03AtanShifted.hi) = q11EdgeS001G011082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (60797540295688585626341125691914020950382145059815330054403349368874995102029550437218915869488981501161733891378090561921450650563808400433702788921603495474744361693733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60797540295688585626341125691914020950382145059815330054403349368874995102029550437218915869488981501161733891378090561921450650563808400433702788921603495474744361693733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G011082P03AtanShifted.lo) = q11EdgeS001G011082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G011082P03AtanValue_exact : atanI q11EdgeS001G011082P03AtanArgument = q11EdgeS001G011082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G011082P03AtanArgument q11EdgeS001G011082P03AtanMagnitude q11EdgeS001G011082P03AtanPositive q11EdgeS001G011082P03AtanValue
    q11EdgeS001G011082P03AtanMagnitude_exact q11EdgeS001G011082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P03AtanArgument = N3.frac (2225236543375239675351) (113127605862500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (113127605862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113127605862499999999 rfl
  have hInt7 : (0 : Int) * 113127605862500000000 ≤ (2225236543375239675351 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2225236543375239675351 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G011082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G011082P03AtanPositive.lo = N3.frac (60797540295652207254744189491395231982907829503712195799733751449453269077532739012228801318715791091206147198439178538307894476159433262979614917231810853624684433952219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_728fa403a9ca326b
  have hBridge10 : q11EdgeS001G011082P03AtanPositive.hi = N3.frac (60797540295688585626341125691914020950382145059815330054403349368874995102029550437218915869488981501161733891378090561921450650563808400433702788921603495474744361693733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_475808e4a5914072
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1671259426938 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (60797540295652207254744189491395231982907829503712195799733751449453269077532739012228801318715791091206147198439178538307894476159433262979614917231810853624684433952219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 31807361480972030487926012212487864084964691957918412235536471107799138406837724926224839709247894218642301795082504931766917762258165373949812408694451749133473697234944 rfl
  have hInt13 : (60797540295652207254744189491395231982907829503712195799733751449453269077532739012228801318715791091206147198439178538307894476159433262979614917231810853624684433952219 : Int) * 1099511627776 < ((1671259426938 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8190978344516714774320116773406017157330946324419330126191735184488824608312168011252618328084015709434328707989853846067878060525419568022622358358348250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS001G011082P03AtanPositive.lo) = N3.frac (1671259426938) 1099511627776 := root129_rdn_cert (1671259426938 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1671259426940 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (60797540295688585626341125691914020950382145059815330054403349368874995102029550437218915869488981501161733891378090561921450650563808400433702788921603495474744361693733 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 31807464225870811632514276526508999405104849362814807316613130629501556604282806418080968702975864908913515705809445053301976577762480698960713006108423023354471207927807 rfl
  have hInt17 : (60797540295688585626341125691914020950382145059815330054403349368874995102029550437218915869488981501161733891378090561921450650563808400433702788921603495474744361693733 : Int) * 1099511627776 ≤ (1671259426940 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8190875599617933629731852459384881837190788919522935045115075662786406410867086519396489334356045019163114797262913724532819245021104243011721760944376976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS001G011082P03AtanPositive.hi) = N3.frac (1671259426940) 1099511627776 := root129_rup_cert (1671259426940 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G011082P03AtanValue.lo = N3.frac (835629713469) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G011082P03AtanValue.hi = N3.frac (417814856735) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1671259426938 : Int) * 549755813888 = (835629713469 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G011082P03AtanPositive.lo) = q11EdgeS001G011082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1671259426940 : Int) * 274877906944 = (417814856735 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G011082P03AtanPositive.hi) = q11EdgeS001G011082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G011082P03 : EV := ⟨⟨((-21147567389 : Rat) / 34359738368), ((-676722156443 : Rat) / 1099511627776)⟩, ⟨((158453265433 : Rat) / 274877906944), ((1267626123469 : Rat) / 2199023255552)⟩, ⟨((835629713469 : Rat) / 549755813888), ((417814856735 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G011082P03AtU_exact : edge q11EdgeS001G011082P03U q11EdgeS001G011082Y = q11EdgeS001G011082P03 := by
  refine q11Edge082_exact q11EdgeS001G011082P03U q11EdgeS001G011082Y q11EdgeS001G011082P03LogArgument q11EdgeS001G011082P03AtanArgument q11EdgeS001G011082P03LogValue q11EdgeS001G011082P03AtanValue q11EdgeS001G011082P03
    q11EdgeS001G011082P03LogArgument_exact q11EdgeS001G011082P03AtanArgument_exact q11EdgeS001G011082P03LogValue_exact q11EdgeS001G011082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P03U = N3.frac (2225236543375239675351) (1251952343427193401250) := rfl
  have hBridge5 : q11EdgeS001G011082Y = N3.frac (90502084690000000) (1001561874741754721) := rfl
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
  have hInt17 : 0 < (1251952343427193401250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1251952343427193401249 rfl
  have hInt18 : (0 : Int) * 1251952343427193401250 ≤ (2225236543375239675351 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2225236543375239675351 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G011082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001561874741754721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001561874741754720 rfl
  have hInt22 : (0 : Int) * 1001561874741754721 ≤ (90502084690000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90502084690000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G011082P03LogValue.lo = N3.frac (158453265433) (137438953472) := rfl
  have hBridge25 : q11EdgeS001G011082P03LogValue.hi = N3.frac (1267626123469) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (158453265433 : Int) * (274877906944 : Int) = (158453265433 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P03LogValue.lo) = N3.frac (158453265433) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1267626123469 : Int) * (2199023255552 : Int) = (1267626123469 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P03LogValue.hi) = N3.frac (1267626123469) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G011082P03AtanValue.lo = N3.frac (835629713469) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G011082P03AtanValue.hi = N3.frac (417814856735) (274877906944) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((158453265433 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-116424641511 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P03LogValue.lo) - (1 : Rat)) = N3.frac (-116424641511) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1251952343427193401250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (344134039754902797787888353280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2225236543375239675351 : Int) * (-116424641511 : Int) * (344134039754902797787888353280000 : Int) = (-259072366839639081156444198095361 : Int) * 1251952343427193401250 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS001G011082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P03LogValue.lo) - (1 : Rat))) = N3.frac (-259072366839639081156444198095361) (344134039754902797787888353280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4301675496936284972348604416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (90502084690000000 : Int) * (835629713469 : Int) * (4301675496936284972348604416 : Int) = (590829930451967747575078125 : Int) * 1001561874741754721 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G011082Y * q11EdgeS001G011082P03AtanValue.lo) = N3.frac (590829930451967747575078125) (4301675496936284972348604416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (344134039754902797787888353280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4301675496936284972348604416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (344134039754902797787888353280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-259072366839639081156444198095361 : Int) * 4301675496936284972348604416 + (590829930451967747575078125 : Int) * 344134039754902797787888353280000) * (344134039754902797787888353280000 : Int) = (-211805972403481661350437948095361 : Int) * 344134039754902797787888353280000 * 4301675496936284972348604416 := rfl
  have hBridge57 : ((q11EdgeS001G011082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082P03AtanValue.lo)) = N3.frac (-211805972403481661350437948095361) (344134039754902797787888353280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1267626123469 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-931397132083 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P03LogValue.hi) - (1 : Rat)) = N3.frac (-931397132083) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1251952343427193401250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2753072318039222382303106826240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2225236543375239675351 : Int) * (-931397132083 : Int) * (2753072318039222382303106826240000 : Int) = (-2072578934705986466534677386386133 : Int) * 1251952343427193401250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G011082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P03LogValue.hi) - (1 : Rat))) = N3.frac (-2072578934705986466534677386386133) (2753072318039222382303106826240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2150837748468142486174302208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (90502084690000000 : Int) * (417814856735 : Int) * (2150837748468142486174302208 : Int) = (295414965226337397555859375 : Int) * 1001561874741754721 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G011082Y * q11EdgeS001G011082P03AtanValue.hi) = N3.frac (295414965226337397555859375) (2150837748468142486174302208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2753072318039222382303106826240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2150837748468142486174302208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2753072318039222382303106826240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2072578934705986466534677386386133 : Int) * 2150837748468142486174302208 + (295414965226337397555859375 : Int) * 2753072318039222382303106826240000) * (2753072318039222382303106826240000 : Int) = (-1694447779216274597663177386386133 : Int) * 2753072318039222382303106826240000 * 2150837748468142486174302208 := rfl
  have hBridge77 : ((q11EdgeS001G011082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082P03AtanValue.hi)) = N3.frac (-1694447779216274597663177386386133) (2753072318039222382303106826240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (344134039754902797787888353280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-676722156448 : Int) * 344134039754902797787888353280000 ≤ (-211805972403481661350437948095361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68926178463475847093481965092864 rfl
  have hInt80 : (-211805972403481661350437948095361 : Int) * 1099511627776 < ((-676722156448 : Int)+1) * 344134039754902797787888353280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 275207861291426950694406388187135 rfl
  have hBridge81 : (rdn ((q11EdgeS001G011082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082P03AtanValue.lo))) = N3.frac (-676722156448) 1099511627776 := root129_rdn_cert (-676722156448 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2753072318039222382303106826240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-676722156443 : Int)-1) * 2753072318039222382303106826240000 < (-1694447779216274597663177386386133 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2270027897789780812379207386529791 rfl
  have hInt84 : (-1694447779216274597663177386386133 : Int) * 1099511627776 ≤ (-676722156443 : Int) * 2753072318039222382303106826240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 483044420249441569923899439710208 rfl
  have hBridge85 : (rup ((q11EdgeS001G011082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082P03AtanValue.hi))) = N3.frac (-676722156443) 1099511627776 := root129_rup_cert (-676722156443 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G011082P03.g.lo = N3.frac (-21147567389) (34359738368) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-676722156448 : Int) * 34359738368 = (-21147567389 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G011082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082P03AtanValue.lo))) = q11EdgeS001G011082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G011082P03.g.hi = N3.frac (-676722156443) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-676722156443 : Int) * 1099511627776 = (-676722156443 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G011082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082P03AtanValue.hi))) = q11EdgeS001G011082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G011082P03.l.lo = N3.frac (158453265433) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (158453265433 : Int) * 274877906944 = (158453265433 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P03LogValue.lo) = q11EdgeS001G011082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G011082P03.l.hi = N3.frac (1267626123469) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1267626123469 : Int) * 2199023255552 = (1267626123469 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P03LogValue.hi) = q11EdgeS001G011082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G011082P03.a.lo = N3.frac (835629713469) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (835629713469 : Int) * 549755813888 = (835629713469 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G011082P03AtanValue.lo = q11EdgeS001G011082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G011082P03.a.hi = N3.frac (417814856735) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (417814856735 : Int) * 274877906944 = (417814856735 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G011082P03AtanValue.hi = q11EdgeS001G011082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G011082P03_exact : edge (q11EdgeS001G011082X - pinnedEdge 3) q11EdgeS001G011082Y = q11EdgeS001G011082P03 := by
  rw [q11EdgeS001G011082P03U_exact]
  exact q11EdgeS001G011082P03AtU_exact

end Li2Lean.P0.Q11Data
end
