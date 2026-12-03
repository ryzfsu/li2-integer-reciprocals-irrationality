/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G009.Coordinates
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
def q11EdgeS003G009082P03U : Rat := ((2216441888662148730999 : Rat) / 1263297357246970161250)
def q11EdgeS003G009082P03LogArgument : Rat := ((4999780484739778189646802564187586063538001 : Rat) / 1595920212827178952990971893047851001562500)
def q11EdgeS003G009082P03AtanArgument : Rat := ((2216441888662148730999 : Rat) / 295238613537500000000)
theorem q11EdgeS003G009082P03U_exact : q11EdgeS003G009082X - pinnedEdge 3 = q11EdgeS003G009082P03U := by
  have hBridge1 : q11EdgeS003G009082X = N3.frac (12024010947766020327121) (5053189428987880645000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5053189428987880645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1263297357246970161250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12024010947766020327121 : Int) * 32 - (20 : Int) * 5053189428987880645000) * (1263297357246970161250 : Int) = (2216441888662148730999 : Int) * 5053189428987880645000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G009082X - pinnedEdge 3) = N3.frac (2216441888662148730999) (1263297357246970161250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G009082P03U = N3.frac (2216441888662148730999) (1263297357246970161250) := rfl
  have hInt9 : (1263297357246970161250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1263297357246970161250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2216441888662148730999 : Int) * 1263297357246970161250 = (2216441888662148730999 : Int) * 1263297357246970161250 := rfl
  have hBridge12 : (q11EdgeS003G009082X - pinnedEdge 3) = q11EdgeS003G009082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G009082P03LogArgument_exact : q11EdgeS003G009082P03U ^ 2 + q11EdgeS003G009082Y ^ 2 = q11EdgeS003G009082P03LogArgument := by
  have hBridge1 : q11EdgeS003G009082P03U = N3.frac (2216441888662148730999) (1263297357246970161250) := rfl
  have hInt2 : (1263297357246970161250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1263297357246970161250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1595920212827178952990971893047851001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2216441888662148730999 : Int) * (2216441888662148730999 : Int) * (1595920212827178952990971893047851001562500 : Int) = (4912614645816232911382896314187586063538001 : Int) * 1263297357246970161250 * 1263297357246970161250 := rfl
  have hBridge6 : (q11EdgeS003G009082P03U * q11EdgeS003G009082P03U) = N3.frac (4912614645816232911382896314187586063538001) (1595920212827178952990971893047851001562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P03U ^ 2) = (q11EdgeS003G009082P03U * q11EdgeS003G009082P03U) := pow_two q11EdgeS003G009082P03U
  have hBridge8 : (q11EdgeS003G009082P03U ^ 2) = N3.frac (4912614645816232911382896314187586063538001) (1595920212827178952990971893047851001562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082Y = N3.frac (236190890830000000) (1010637885797576129) := rfl
  have hInt10 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1021388936209394529914222011550624641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (236190890830000000 : Int) * (236190890830000000 : Int) * (1021388936209394529914222011550624641 : Int) = (55786136911068978088900000000000000 : Int) * 1010637885797576129 * 1010637885797576129 := rfl
  have hBridge14 : (q11EdgeS003G009082Y * q11EdgeS003G009082Y) = N3.frac (55786136911068978088900000000000000) (1021388936209394529914222011550624641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G009082Y ^ 2) = (q11EdgeS003G009082Y * q11EdgeS003G009082Y) := pow_two q11EdgeS003G009082Y
  have hBridge16 : (q11EdgeS003G009082Y ^ 2) = N3.frac (55786136911068978088900000000000000) (1021388936209394529914222011550624641) := hBridge15.trans hBridge14
  have hInt17 : (1595920212827178952990971893047851001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1021388936209394529914222011550624641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1595920212827178952990971893047851001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4912614645816232911382896314187586063538001 : Int) * 1021388936209394529914222011550624641 + (55786136911068978088900000000000000 : Int) * 1595920212827178952990971893047851001562500) * (1595920212827178952990971893047851001562500 : Int) = (4999780484739778189646802564187586063538001 : Int) * 1595920212827178952990971893047851001562500 * 1021388936209394529914222011550624641 := rfl
  have hBridge21 : ((q11EdgeS003G009082P03U ^ 2) + (q11EdgeS003G009082Y ^ 2)) = N3.frac (4999780484739778189646802564187586063538001) (1595920212827178952990971893047851001562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G009082P03LogArgument = N3.frac (4999780484739778189646802564187586063538001) (1595920212827178952990971893047851001562500) := rfl
  have hInt23 : (1595920212827178952990971893047851001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1595920212827178952990971893047851001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4999780484739778189646802564187586063538001 : Int) * 1595920212827178952990971893047851001562500 = (4999780484739778189646802564187586063538001 : Int) * 1595920212827178952990971893047851001562500 := rfl
  have hBridge26 : ((q11EdgeS003G009082P03U ^ 2) + (q11EdgeS003G009082Y ^ 2)) = q11EdgeS003G009082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G009082P03AtanArgument_exact : q11EdgeS003G009082P03U / q11EdgeS003G009082Y = q11EdgeS003G009082P03AtanArgument := by
  have hBridge1 : q11EdgeS003G009082P03U = N3.frac (2216441888662148730999) (1263297357246970161250) := rfl
  have hBridge2 : q11EdgeS003G009082Y = N3.frac (236190890830000000) (1010637885797576129) := rfl
  have hInt3 : (1263297357246970161250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (295238613537500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (236190890830000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2216441888662148730999 : Int) * 1010637885797576129 * (295238613537500000000 : Int) = (2216441888662148730999 : Int) * 1263297357246970161250 * (236190890830000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G009082P03U / q11EdgeS003G009082Y) = N3.frac (2216441888662148730999) (295238613537500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G009082P03AtanArgument = N3.frac (2216441888662148730999) (295238613537500000000) := rfl
  have hInt10 : (295238613537500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (295238613537500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2216441888662148730999 : Int) * 295238613537500000000 = (2216441888662148730999 : Int) * 295238613537500000000 := rfl
  have hBridge13 : (q11EdgeS003G009082P03U / q11EdgeS003G009082Y) = q11EdgeS003G009082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G009082P03LogK : Int := 2
def q11EdgeS003G009082P03LogDown : Rat := ((861151568717 : Rat) / 1099511627776)
def q11EdgeS003G009082P03LogUp : Rat := ((430575784359 : Rat) / 549755813888)
def q11EdgeS003G009082P03LogY : Rat := ((-238360059059 : Rat) / 1960663196493)
theorem q11EdgeS003G009082P03LogK_exact : logRed q11EdgeS003G009082P03LogArgument = q11EdgeS003G009082P03LogK := by
  have hBridge1 : q11EdgeS003G009082P03LogArgument = N3.frac (4999780484739778189646802564187586063538001) (1595920212827178952990971893047851001562500) := rfl
  have hInt2 : (1595920212827178952990971893047851001562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-14998725117612980552620460808115477350499 : Int) * 4999780484739778189646802564187586063538001 + (46988773333581660420865008565667849488949 : Int) * 1595920212827178952990971893047851001562500 = 1 := rfl
  have hBridge4 : q11EdgeS003G009082P03LogArgument.num = (4999780484739778189646802564187586063538001 : Int) ∧ q11EdgeS003G009082P03LogArgument.den = (1595920212827178952990971893047851001562500 : Nat) := N3.canonical hInt2 (-14998725117612980552620460808115477350499) (46988773333581660420865008565667849488949) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4999780484739778189646802564187586063538001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4999780484739778189646802564187586063538001 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4999780484739778189646802564187586063538001 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1595920212827178952990971893047851001562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1595920212827178952990971893047851001562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1595920212827178952990971893047851001562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1595920212827178952990971893047851001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3191840425654357905981943786095702003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4999780484739778189646802564187586063538001 : Int) * 1 * (3191840425654357905981943786095702003125000 : Int) = (4999780484739778189646802564187586063538001 : Int) * 1595920212827178952990971893047851001562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G009082P03LogArgument / pow2z (1 : Int)) = N3.frac (4999780484739778189646802564187586063538001) (3191840425654357905981943786095702003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3191840425654357905981943786095702003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3191840425654357905981943786095702003124999 rfl
  have hInt41 : (4 : Int) * 3191840425654357905981943786095702003125000 < (4999780484739778189646802564187586063538001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2231979751601902945012632548179950178114002 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G009082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G009082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G009082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4999780484739778189646802564187586063538001 : Int) - (Nat.log2 1595920212827178952990971893047851001562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G009082P03LogArgument (1) he hBridge42
theorem q11EdgeS003G009082P03LogDown_exact : rdn (q11EdgeS003G009082P03LogArgument / pow2z q11EdgeS003G009082P03LogK) = q11EdgeS003G009082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G009082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G009082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G009082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P03LogArgument = N3.frac (4999780484739778189646802564187586063538001) (1595920212827178952990971893047851001562500) := rfl
  have hInt10 : (1595920212827178952990971893047851001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6383680851308715811963887572191404006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4999780484739778189646802564187586063538001 : Int) * 1 * (6383680851308715811963887572191404006250000 : Int) = (4999780484739778189646802564187586063538001 : Int) * 1595920212827178952990971893047851001562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P03LogArgument / pow2z q11EdgeS003G009082P03LogK) = N3.frac (4999780484739778189646802564187586063538001) (6383680851308715811963887572191404006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6383680851308715811963887572191404006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (861151568717 : Int) * 6383680851308715811963887572191404006250000 ≤ (4999780484739778189646802564187586063538001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5737201148294138517135330367853668661865776 rfl
  have hInt18 : (4999780484739778189646802564187586063538001 : Int) * 1099511627776 < ((861151568717 : Int)+1) * 6383680851308715811963887572191404006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646479703014577294828557204337735344384223 rfl
  have hBridge19 : (rdn (q11EdgeS003G009082P03LogArgument / pow2z q11EdgeS003G009082P03LogK)) = N3.frac (861151568717) 1099511627776 := root129_rdn_cert (861151568717 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G009082P03LogDown = N3.frac (861151568717) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (861151568717 : Int) * 1099511627776 = (861151568717 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G009082P03LogArgument / pow2z q11EdgeS003G009082P03LogK)) = q11EdgeS003G009082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G009082P03LogUp_exact : rup (q11EdgeS003G009082P03LogArgument / pow2z q11EdgeS003G009082P03LogK) = q11EdgeS003G009082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G009082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G009082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G009082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P03LogArgument = N3.frac (4999780484739778189646802564187586063538001) (1595920212827178952990971893047851001562500) := rfl
  have hInt10 : (1595920212827178952990971893047851001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6383680851308715811963887572191404006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4999780484739778189646802564187586063538001 : Int) * 1 * (6383680851308715811963887572191404006250000 : Int) = (4999780484739778189646802564187586063538001 : Int) * 1595920212827178952990971893047851001562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P03LogArgument / pow2z q11EdgeS003G009082P03LogK) = N3.frac (4999780484739778189646802564187586063538001) (6383680851308715811963887572191404006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6383680851308715811963887572191404006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((861151568718 : Int)-1) * 6383680851308715811963887572191404006250000 < (4999780484739778189646802564187586063538001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5737201148294138517135330367853668661865775 rfl
  have hInt18 : (4999780484739778189646802564187586063538001 : Int) * 1099511627776 ≤ (861151568718 : Int) * 6383680851308715811963887572191404006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 646479703014577294828557204337735344384224 rfl
  have hBridge19 : (rup (q11EdgeS003G009082P03LogArgument / pow2z q11EdgeS003G009082P03LogK)) = N3.frac (861151568718) 1099511627776 := root129_rup_cert (861151568718 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G009082P03LogUp = N3.frac (430575784359) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (861151568718 : Int) * 549755813888 = (430575784359 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G009082P03LogArgument / pow2z q11EdgeS003G009082P03LogK)) = q11EdgeS003G009082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G009082P03LogY_exact : logCoordinate q11EdgeS003G009082P03LogDown = q11EdgeS003G009082P03LogY := by
  have hBridge1 : q11EdgeS003G009082P03LogDown = N3.frac (861151568717) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((861151568717 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-238360059059 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G009082P03LogDown - (1 : Rat)) = N3.frac (-238360059059) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((861151568717 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1960663196493 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G009082P03LogDown + (1 : Rat)) = N3.frac (1960663196493) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1960663196493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1960663196493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-238360059059 : Int) * 1099511627776 * (1960663196493 : Int) = (-238360059059 : Int) * 1099511627776 * (1960663196493 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G009082P03LogDown - (1 : Rat)) / (q11EdgeS003G009082P03LogDown + (1 : Rat))) = N3.frac (-238360059059) (1960663196493) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G009082P03LogDown = ((q11EdgeS003G009082P03LogDown - (1 : Rat)) / (q11EdgeS003G009082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G009082P03LogDown = N3.frac (-238360059059) (1960663196493) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G009082P03LogY = N3.frac (-238360059059) (1960663196493) := rfl
  have hInt23 : (1960663196493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1960663196493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-238360059059 : Int) * 1960663196493 = (-238360059059 : Int) * 1960663196493 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G009082P03LogDown = q11EdgeS003G009082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G009082P03LogH0 : Rat := ((324820988355274967182755648802916772804251277681553043626651726697156127358515848447898650344903508574476553991078308204538988 : Rat) / 323214397048864430687685769718094853564916066228833488457755711514565229545350850984406096633186141395377873169446490598545865)
def q11EdgeS003G009082P03LogH1 : Rat := ((28277332846802736326324771027610817513653710189587593991336193765975490730241299878844325967876802283 : Rat) / 84078451367936318084367514261934743583205232425603613004858494323487739687206691328575725710499988385)
def q11EdgeS003G009082P03LogH2 : Rat := ((4421017369037051204017298753962542878136469225567968202329758594385665284448 : Rat) / 21871507114089641787581914161165098308332093057622522360507482836342129639865)
def q11EdgeS003G009082P03LogH3 : Rat := ((164447841242570917521251088312987202494307008902695 : Rat) / 1137896370969790595939226838232041427780094384638877)
def q11EdgeS003G009082P03LogH4 : Rat := ((4755282392299457923797652 : Rat) / 42286201870903631602489539)
def q11EdgeS003G009082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G009082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G009082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G009082P03LogP1 : Rat := ((56815517754609967965481 : Rat) / 3844200170082148327499049)
def q11EdgeS003G009082P03LogP2 : Rat := ((3228003057724400496060686090218261030407561361 : Rat) / 14777874947659618129080868028987551010131095904401)
def q11EdgeS003G009082P03LogP3 : Rat := ((183400665038075941680628917192409019157686565457691390073607837379641 : Rat) / 56809109387245822824888088730298956645018423526292265871448007367122414649)
def q11EdgeS003G009082P03LogP4 : Rat := ((10420003740678079281077178392176816890471656937361557135234920000262907405046229922980172321 : Rat) / 218385587968665761258097439641388944371961642663905488324307777463604518668069328126170716131168801)
def q11EdgeS003G009082P03LogP5 : Rat := ((592017907531597693874665802723400580393815685883958488730602404697588283270608306994811971152624446072943159651401 : Rat) / 839517914412634884903079921345700918350431340854112957033131718219649946871041171388067783462821146481500969271289585970249)
def q11EdgeS003G009082P03LogP6 : Rat := ((33635803936408531050906899397502148582114737774156321031945692577636585124240541574657578390496553378817827262111807705687674837161288881 : Rat) / 3227274909372061467266837986287066698453722330837211206607364187523569294418954451633902312472996501697893791080870873911022246576176423712289793201)
theorem q11EdgeS003G009082P03LogH6_exact : hsum (q11EdgeS003G009082P03LogY ^ 2) 6 0 = q11EdgeS003G009082P03LogH6 := by
  have hBridge1 : q11EdgeS003G009082P03LogY = N3.frac (-238360059059) (1960663196493) := rfl
  have hInt2 : (1960663196493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1960663196493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3844200170082148327499049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-238360059059 : Int) * (-238360059059 : Int) * (3844200170082148327499049 : Int) = (56815517754609967965481 : Int) * 1960663196493 * 1960663196493 := rfl
  have hBridge6 : (q11EdgeS003G009082P03LogY * q11EdgeS003G009082P03LogY) = N3.frac (56815517754609967965481) (3844200170082148327499049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P03LogY ^ 2) = (q11EdgeS003G009082P03LogY * q11EdgeS003G009082P03LogY) := pow_two q11EdgeS003G009082P03LogY
  have hBridge8 : (q11EdgeS003G009082P03LogY ^ 2) = N3.frac (56815517754609967965481) (3844200170082148327499049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G009082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G009082P03LogH5_exact : hsum (q11EdgeS003G009082P03LogY ^ 2) 5 1 = q11EdgeS003G009082P03LogH5 := by
  have hBridge1 : q11EdgeS003G009082P03LogY = N3.frac (-238360059059) (1960663196493) := rfl
  have hInt2 : (1960663196493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1960663196493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3844200170082148327499049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-238360059059 : Int) * (-238360059059 : Int) * (3844200170082148327499049 : Int) = (56815517754609967965481 : Int) * 1960663196493 * 1960663196493 := rfl
  have hBridge6 : (q11EdgeS003G009082P03LogY * q11EdgeS003G009082P03LogY) = N3.frac (56815517754609967965481) (3844200170082148327499049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P03LogY ^ 2) = (q11EdgeS003G009082P03LogY * q11EdgeS003G009082P03LogY) := pow_two q11EdgeS003G009082P03LogY
  have hBridge8 : (q11EdgeS003G009082P03LogY ^ 2) = N3.frac (56815517754609967965481) (3844200170082148327499049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3844200170082148327499049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56815517754609967965481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3844200170082148327499049 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G009082P03LogY ^ 2) * q11EdgeS003G009082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G009082P03LogY ^ 2) * q11EdgeS003G009082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G009082P03LogY ^ 2) * q11EdgeS003G009082P03LogH6)) = q11EdgeS003G009082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082P03LogY ^ 2) 5 0 q11EdgeS003G009082P03LogH6 q11EdgeS003G009082P03LogH5 q11EdgeS003G009082P03LogH6_exact hBridge32
theorem q11EdgeS003G009082P03LogH4_exact : hsum (q11EdgeS003G009082P03LogY ^ 2) 4 2 = q11EdgeS003G009082P03LogH4 := by
  have hBridge1 : q11EdgeS003G009082P03LogY = N3.frac (-238360059059) (1960663196493) := rfl
  have hInt2 : (1960663196493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1960663196493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3844200170082148327499049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-238360059059 : Int) * (-238360059059 : Int) * (3844200170082148327499049 : Int) = (56815517754609967965481 : Int) * 1960663196493 * 1960663196493 := rfl
  have hBridge6 : (q11EdgeS003G009082P03LogY * q11EdgeS003G009082P03LogY) = N3.frac (56815517754609967965481) (3844200170082148327499049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P03LogY ^ 2) = (q11EdgeS003G009082P03LogY * q11EdgeS003G009082P03LogY) := pow_two q11EdgeS003G009082P03LogY
  have hBridge8 : (q11EdgeS003G009082P03LogY ^ 2) = N3.frac (56815517754609967965481) (3844200170082148327499049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P03LogH4 = N3.frac (4755282392299457923797652) (42286201870903631602489539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3844200170082148327499049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42286201870903631602489539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56815517754609967965481 : Int) * (1 : Int) * (42286201870903631602489539 : Int) = (56815517754609967965481 : Int) * 3844200170082148327499049 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G009082P03LogY ^ 2) * q11EdgeS003G009082P03LogH5) = N3.frac (56815517754609967965481) (42286201870903631602489539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42286201870903631602489539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42286201870903631602489539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42286201870903631602489539 + (56815517754609967965481 : Int) * 9) * (42286201870903631602489539 : Int) = (4755282392299457923797652 : Int) * 9 * 42286201870903631602489539 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G009082P03LogY ^ 2) * q11EdgeS003G009082P03LogH5)) = N3.frac (4755282392299457923797652) (42286201870903631602489539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42286201870903631602489539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42286201870903631602489539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4755282392299457923797652 : Int) * 42286201870903631602489539 = (4755282392299457923797652 : Int) * 42286201870903631602489539 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G009082P03LogY ^ 2) * q11EdgeS003G009082P03LogH5)) = q11EdgeS003G009082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082P03LogY ^ 2) 4 1 q11EdgeS003G009082P03LogH5 q11EdgeS003G009082P03LogH4 q11EdgeS003G009082P03LogH5_exact hBridge32
theorem q11EdgeS003G009082P03LogH3_exact : hsum (q11EdgeS003G009082P03LogY ^ 2) 3 3 = q11EdgeS003G009082P03LogH3 := by
  have hBridge1 : q11EdgeS003G009082P03LogY = N3.frac (-238360059059) (1960663196493) := rfl
  have hInt2 : (1960663196493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1960663196493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3844200170082148327499049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-238360059059 : Int) * (-238360059059 : Int) * (3844200170082148327499049 : Int) = (56815517754609967965481 : Int) * 1960663196493 * 1960663196493 := rfl
  have hBridge6 : (q11EdgeS003G009082P03LogY * q11EdgeS003G009082P03LogY) = N3.frac (56815517754609967965481) (3844200170082148327499049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P03LogY ^ 2) = (q11EdgeS003G009082P03LogY * q11EdgeS003G009082P03LogY) := pow_two q11EdgeS003G009082P03LogY
  have hBridge8 : (q11EdgeS003G009082P03LogY ^ 2) = N3.frac (56815517754609967965481) (3844200170082148327499049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P03LogH3 = N3.frac (164447841242570917521251088312987202494307008902695) (1137896370969790595939226838232041427780094384638877) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082P03LogH4 = N3.frac (4755282392299457923797652) (42286201870903631602489539) := rfl
  have hInt19 : (3844200170082148327499049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42286201870903631602489539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (162556624424255799419889548318863061111442054948411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56815517754609967965481 : Int) * (4755282392299457923797652 : Int) * (162556624424255799419889548318863061111442054948411 : Int) = (270173831187874014480219999160591626123564850612 : Int) * 3844200170082148327499049 * 42286201870903631602489539 := rfl
  have hBridge23 : ((q11EdgeS003G009082P03LogY ^ 2) * q11EdgeS003G009082P03LogH4) = N3.frac (270173831187874014480219999160591626123564850612) (162556624424255799419889548318863061111442054948411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (162556624424255799419889548318863061111442054948411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1137896370969790595939226838232041427780094384638877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 162556624424255799419889548318863061111442054948411 + (270173831187874014480219999160591626123564850612 : Int) * 7) * (1137896370969790595939226838232041427780094384638877 : Int) = (164447841242570917521251088312987202494307008902695 : Int) * 7 * 162556624424255799419889548318863061111442054948411 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G009082P03LogY ^ 2) * q11EdgeS003G009082P03LogH4)) = N3.frac (164447841242570917521251088312987202494307008902695) (1137896370969790595939226838232041427780094384638877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1137896370969790595939226838232041427780094384638877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1137896370969790595939226838232041427780094384638877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (164447841242570917521251088312987202494307008902695 : Int) * 1137896370969790595939226838232041427780094384638877 = (164447841242570917521251088312987202494307008902695 : Int) * 1137896370969790595939226838232041427780094384638877 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G009082P03LogY ^ 2) * q11EdgeS003G009082P03LogH4)) = q11EdgeS003G009082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082P03LogY ^ 2) 3 2 q11EdgeS003G009082P03LogH4 q11EdgeS003G009082P03LogH3 q11EdgeS003G009082P03LogH4_exact hBridge32
theorem q11EdgeS003G009082P03LogH2_exact : hsum (q11EdgeS003G009082P03LogY ^ 2) 2 4 = q11EdgeS003G009082P03LogH2 := by
  have hBridge1 : q11EdgeS003G009082P03LogY = N3.frac (-238360059059) (1960663196493) := rfl
  have hInt2 : (1960663196493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1960663196493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3844200170082148327499049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-238360059059 : Int) * (-238360059059 : Int) * (3844200170082148327499049 : Int) = (56815517754609967965481 : Int) * 1960663196493 * 1960663196493 := rfl
  have hBridge6 : (q11EdgeS003G009082P03LogY * q11EdgeS003G009082P03LogY) = N3.frac (56815517754609967965481) (3844200170082148327499049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P03LogY ^ 2) = (q11EdgeS003G009082P03LogY * q11EdgeS003G009082P03LogY) := pow_two q11EdgeS003G009082P03LogY
  have hBridge8 : (q11EdgeS003G009082P03LogY ^ 2) = N3.frac (56815517754609967965481) (3844200170082148327499049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P03LogH2 = N3.frac (4421017369037051204017298753962542878136469225567968202329758594385665284448) (21871507114089641787581914161165098308332093057622522360507482836342129639865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082P03LogH3 = N3.frac (164447841242570917521251088312987202494307008902695) (1137896370969790595939226838232041427780094384638877) := rfl
  have hInt19 : (3844200170082148327499049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1137896370969790595939226838232041427780094384638877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4374301422817928357516382832233019661666418611524504472101496567268425927973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56815517754609967965481 : Int) * (164447841242570917521251088312987202494307008902695 : Int) * (4374301422817928357516382832233019661666418611524504472101496567268425927973 : Int) = (9343189243824569300183184345904643294010122808692746045652405423447871295 : Int) * 3844200170082148327499049 * 1137896370969790595939226838232041427780094384638877 := rfl
  have hBridge23 : ((q11EdgeS003G009082P03LogY ^ 2) * q11EdgeS003G009082P03LogH3) = N3.frac (9343189243824569300183184345904643294010122808692746045652405423447871295) (4374301422817928357516382832233019661666418611524504472101496567268425927973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4374301422817928357516382832233019661666418611524504472101496567268425927973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21871507114089641787581914161165098308332093057622522360507482836342129639865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4374301422817928357516382832233019661666418611524504472101496567268425927973 + (9343189243824569300183184345904643294010122808692746045652405423447871295 : Int) * 5) * (21871507114089641787581914161165098308332093057622522360507482836342129639865 : Int) = (4421017369037051204017298753962542878136469225567968202329758594385665284448 : Int) * 5 * 4374301422817928357516382832233019661666418611524504472101496567268425927973 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G009082P03LogY ^ 2) * q11EdgeS003G009082P03LogH3)) = N3.frac (4421017369037051204017298753962542878136469225567968202329758594385665284448) (21871507114089641787581914161165098308332093057622522360507482836342129639865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21871507114089641787581914161165098308332093057622522360507482836342129639865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21871507114089641787581914161165098308332093057622522360507482836342129639865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4421017369037051204017298753962542878136469225567968202329758594385665284448 : Int) * 21871507114089641787581914161165098308332093057622522360507482836342129639865 = (4421017369037051204017298753962542878136469225567968202329758594385665284448 : Int) * 21871507114089641787581914161165098308332093057622522360507482836342129639865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G009082P03LogY ^ 2) * q11EdgeS003G009082P03LogH3)) = q11EdgeS003G009082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082P03LogY ^ 2) 2 3 q11EdgeS003G009082P03LogH3 q11EdgeS003G009082P03LogH2 q11EdgeS003G009082P03LogH3_exact hBridge32
theorem q11EdgeS003G009082P03LogH1_exact : hsum (q11EdgeS003G009082P03LogY ^ 2) 1 5 = q11EdgeS003G009082P03LogH1 := by
  have hBridge1 : q11EdgeS003G009082P03LogY = N3.frac (-238360059059) (1960663196493) := rfl
  have hInt2 : (1960663196493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1960663196493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3844200170082148327499049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-238360059059 : Int) * (-238360059059 : Int) * (3844200170082148327499049 : Int) = (56815517754609967965481 : Int) * 1960663196493 * 1960663196493 := rfl
  have hBridge6 : (q11EdgeS003G009082P03LogY * q11EdgeS003G009082P03LogY) = N3.frac (56815517754609967965481) (3844200170082148327499049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P03LogY ^ 2) = (q11EdgeS003G009082P03LogY * q11EdgeS003G009082P03LogY) := pow_two q11EdgeS003G009082P03LogY
  have hBridge8 : (q11EdgeS003G009082P03LogY ^ 2) = N3.frac (56815517754609967965481) (3844200170082148327499049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P03LogH1 = N3.frac (28277332846802736326324771027610817513653710189587593991336193765975490730241299878844325967876802283) (84078451367936318084367514261934743583205232425603613004858494323487739687206691328575725710499988385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082P03LogH2 = N3.frac (4421017369037051204017298753962542878136469225567968202329758594385665284448) (21871507114089641787581914161165098308332093057622522360507482836342129639865) := rfl
  have hInt19 : (3844200170082148327499049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21871507114089641787581914161165098308332093057622522360507482836342129639865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (84078451367936318084367514261934743583205232425603613004858494323487739687206691328575725710499988385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56815517754609967965481 : Int) * (4421017369037051204017298753962542878136469225567968202329758594385665284448 : Int) * (84078451367936318084367514261934743583205232425603613004858494323487739687206691328575725710499988385 : Int) = (251182390823963631535599606965902985918632714386389656383362324812910834505736102652417397710139488 : Int) * 3844200170082148327499049 * 21871507114089641787581914161165098308332093057622522360507482836342129639865 := rfl
  have hBridge23 : ((q11EdgeS003G009082P03LogY ^ 2) * q11EdgeS003G009082P03LogH2) = N3.frac (251182390823963631535599606965902985918632714386389656383362324812910834505736102652417397710139488) (84078451367936318084367514261934743583205232425603613004858494323487739687206691328575725710499988385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (84078451367936318084367514261934743583205232425603613004858494323487739687206691328575725710499988385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (84078451367936318084367514261934743583205232425603613004858494323487739687206691328575725710499988385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 84078451367936318084367514261934743583205232425603613004858494323487739687206691328575725710499988385 + (251182390823963631535599606965902985918632714386389656383362324812910834505736102652417397710139488 : Int) * 3) * (84078451367936318084367514261934743583205232425603613004858494323487739687206691328575725710499988385 : Int) = (28277332846802736326324771027610817513653710189587593991336193765975490730241299878844325967876802283 : Int) * 3 * 84078451367936318084367514261934743583205232425603613004858494323487739687206691328575725710499988385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G009082P03LogY ^ 2) * q11EdgeS003G009082P03LogH2)) = N3.frac (28277332846802736326324771027610817513653710189587593991336193765975490730241299878844325967876802283) (84078451367936318084367514261934743583205232425603613004858494323487739687206691328575725710499988385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (84078451367936318084367514261934743583205232425603613004858494323487739687206691328575725710499988385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (84078451367936318084367514261934743583205232425603613004858494323487739687206691328575725710499988385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28277332846802736326324771027610817513653710189587593991336193765975490730241299878844325967876802283 : Int) * 84078451367936318084367514261934743583205232425603613004858494323487739687206691328575725710499988385 = (28277332846802736326324771027610817513653710189587593991336193765975490730241299878844325967876802283 : Int) * 84078451367936318084367514261934743583205232425603613004858494323487739687206691328575725710499988385 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G009082P03LogY ^ 2) * q11EdgeS003G009082P03LogH2)) = q11EdgeS003G009082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082P03LogY ^ 2) 1 4 q11EdgeS003G009082P03LogH2 q11EdgeS003G009082P03LogH1 q11EdgeS003G009082P03LogH2_exact hBridge32
theorem q11EdgeS003G009082P03LogH0_exact : hsum (q11EdgeS003G009082P03LogY ^ 2) 0 6 = q11EdgeS003G009082P03LogH0 := by
  have hBridge1 : q11EdgeS003G009082P03LogY = N3.frac (-238360059059) (1960663196493) := rfl
  have hInt2 : (1960663196493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1960663196493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3844200170082148327499049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-238360059059 : Int) * (-238360059059 : Int) * (3844200170082148327499049 : Int) = (56815517754609967965481 : Int) * 1960663196493 * 1960663196493 := rfl
  have hBridge6 : (q11EdgeS003G009082P03LogY * q11EdgeS003G009082P03LogY) = N3.frac (56815517754609967965481) (3844200170082148327499049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P03LogY ^ 2) = (q11EdgeS003G009082P03LogY * q11EdgeS003G009082P03LogY) := pow_two q11EdgeS003G009082P03LogY
  have hBridge8 : (q11EdgeS003G009082P03LogY ^ 2) = N3.frac (56815517754609967965481) (3844200170082148327499049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G009082P03LogH0 = N3.frac (324820988355274967182755648802916772804251277681553043626651726697156127358515848447898650344903508574476553991078308204538988) (323214397048864430687685769718094853564916066228833488457755711514565229545350850984406096633186141395377873169446490598545865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G009082P03LogH1 = N3.frac (28277332846802736326324771027610817513653710189587593991336193765975490730241299878844325967876802283) (84078451367936318084367514261934743583205232425603613004858494323487739687206691328575725710499988385) := rfl
  have hInt19 : (3844200170082148327499049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (84078451367936318084367514261934743583205232425603613004858494323487739687206691328575725710499988385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (323214397048864430687685769718094853564916066228833488457755711514565229545350850984406096633186141395377873169446490598545865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56815517754609967965481 : Int) * (28277332846802736326324771027610817513653710189587593991336193765975490730241299878844325967876802283 : Int) * (323214397048864430687685769718094853564916066228833488457755711514565229545350850984406096633186141395377873169446490598545865 : Int) = (1606591306410536495069879084821919239335211452719555168896015182590897813164997463492553711717367179098680821631817605993123 : Int) * 3844200170082148327499049 * 84078451367936318084367514261934743583205232425603613004858494323487739687206691328575725710499988385 := rfl
  have hBridge23 : ((q11EdgeS003G009082P03LogY ^ 2) * q11EdgeS003G009082P03LogH1) = N3.frac (1606591306410536495069879084821919239335211452719555168896015182590897813164997463492553711717367179098680821631817605993123) (323214397048864430687685769718094853564916066228833488457755711514565229545350850984406096633186141395377873169446490598545865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (323214397048864430687685769718094853564916066228833488457755711514565229545350850984406096633186141395377873169446490598545865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (323214397048864430687685769718094853564916066228833488457755711514565229545350850984406096633186141395377873169446490598545865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 323214397048864430687685769718094853564916066228833488457755711514565229545350850984406096633186141395377873169446490598545865 + (1606591306410536495069879084821919239335211452719555168896015182590897813164997463492553711717367179098680821631817605993123 : Int) * 1) * (323214397048864430687685769718094853564916066228833488457755711514565229545350850984406096633186141395377873169446490598545865 : Int) = (324820988355274967182755648802916772804251277681553043626651726697156127358515848447898650344903508574476553991078308204538988 : Int) * 1 * 323214397048864430687685769718094853564916066228833488457755711514565229545350850984406096633186141395377873169446490598545865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G009082P03LogY ^ 2) * q11EdgeS003G009082P03LogH1)) = N3.frac (324820988355274967182755648802916772804251277681553043626651726697156127358515848447898650344903508574476553991078308204538988) (323214397048864430687685769718094853564916066228833488457755711514565229545350850984406096633186141395377873169446490598545865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (323214397048864430687685769718094853564916066228833488457755711514565229545350850984406096633186141395377873169446490598545865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (323214397048864430687685769718094853564916066228833488457755711514565229545350850984406096633186141395377873169446490598545865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (324820988355274967182755648802916772804251277681553043626651726697156127358515848447898650344903508574476553991078308204538988 : Int) * 323214397048864430687685769718094853564916066228833488457755711514565229545350850984406096633186141395377873169446490598545865 = (324820988355274967182755648802916772804251277681553043626651726697156127358515848447898650344903508574476553991078308204538988 : Int) * 323214397048864430687685769718094853564916066228833488457755711514565229545350850984406096633186141395377873169446490598545865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G009082P03LogY ^ 2) * q11EdgeS003G009082P03LogH1)) = q11EdgeS003G009082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G009082P03LogY ^ 2) 0 5 q11EdgeS003G009082P03LogH1 q11EdgeS003G009082P03LogH0 q11EdgeS003G009082P03LogH1_exact hBridge32
theorem q11EdgeS003G009082P03LogP0_exact : (q11EdgeS003G009082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G009082P03LogP0 := by
  have hBridge1 : q11EdgeS003G009082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G009082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G009082P03LogP1_exact : (q11EdgeS003G009082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G009082P03LogP1 := by
  have hBridge1 : q11EdgeS003G009082P03LogP1 = N3.frac (56815517754609967965481) (3844200170082148327499049) := rfl
  have hBridge2 : q11EdgeS003G009082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G009082P03LogY = N3.frac (-238360059059) (1960663196493) := rfl
  have hInt4 : (1960663196493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1960663196493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3844200170082148327499049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-238360059059 : Int) * (-238360059059 : Int) * (3844200170082148327499049 : Int) = (56815517754609967965481 : Int) * 1960663196493 * 1960663196493 := rfl
  have hBridge8 : (q11EdgeS003G009082P03LogY * q11EdgeS003G009082P03LogY) = N3.frac (56815517754609967965481) (3844200170082148327499049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P03LogY ^ 2) = (q11EdgeS003G009082P03LogY * q11EdgeS003G009082P03LogY) := pow_two q11EdgeS003G009082P03LogY
  have hBridge10 : (q11EdgeS003G009082P03LogY ^ 2) = N3.frac (56815517754609967965481) (3844200170082148327499049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3844200170082148327499049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3844200170082148327499049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (56815517754609967965481 : Int) * (3844200170082148327499049 : Int) = (56815517754609967965481 : Int) * 1 * 3844200170082148327499049 := rfl
  have hBridge15 : (q11EdgeS003G009082P03LogP0 * (q11EdgeS003G009082P03LogY ^ 2)) = N3.frac (56815517754609967965481) (3844200170082148327499049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3844200170082148327499049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3844200170082148327499049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (56815517754609967965481 : Int) * 3844200170082148327499049 = (56815517754609967965481 : Int) * 3844200170082148327499049 := rfl
  have hBridge19 : (q11EdgeS003G009082P03LogP0 * (q11EdgeS003G009082P03LogY ^ 2)) = q11EdgeS003G009082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P03LogY ^ 2) 0 q11EdgeS003G009082P03LogP0 q11EdgeS003G009082P03LogP1 q11EdgeS003G009082P03LogP0_exact hBridge19
theorem q11EdgeS003G009082P03LogP2_exact : (q11EdgeS003G009082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G009082P03LogP2 := by
  have hBridge1 : q11EdgeS003G009082P03LogP2 = N3.frac (3228003057724400496060686090218261030407561361) (14777874947659618129080868028987551010131095904401) := rfl
  have hBridge2 : q11EdgeS003G009082P03LogP1 = N3.frac (56815517754609967965481) (3844200170082148327499049) := rfl
  have hBridge3 : q11EdgeS003G009082P03LogY = N3.frac (-238360059059) (1960663196493) := rfl
  have hInt4 : (1960663196493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1960663196493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3844200170082148327499049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-238360059059 : Int) * (-238360059059 : Int) * (3844200170082148327499049 : Int) = (56815517754609967965481 : Int) * 1960663196493 * 1960663196493 := rfl
  have hBridge8 : (q11EdgeS003G009082P03LogY * q11EdgeS003G009082P03LogY) = N3.frac (56815517754609967965481) (3844200170082148327499049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P03LogY ^ 2) = (q11EdgeS003G009082P03LogY * q11EdgeS003G009082P03LogY) := pow_two q11EdgeS003G009082P03LogY
  have hBridge10 : (q11EdgeS003G009082P03LogY ^ 2) = N3.frac (56815517754609967965481) (3844200170082148327499049) := hBridge9.trans hBridge8
  have hInt11 : (3844200170082148327499049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3844200170082148327499049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14777874947659618129080868028987551010131095904401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (56815517754609967965481 : Int) * (56815517754609967965481 : Int) * (14777874947659618129080868028987551010131095904401 : Int) = (3228003057724400496060686090218261030407561361 : Int) * 3844200170082148327499049 * 3844200170082148327499049 := rfl
  have hBridge15 : (q11EdgeS003G009082P03LogP1 * (q11EdgeS003G009082P03LogY ^ 2)) = N3.frac (3228003057724400496060686090218261030407561361) (14777874947659618129080868028987551010131095904401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14777874947659618129080868028987551010131095904401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14777874947659618129080868028987551010131095904401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3228003057724400496060686090218261030407561361 : Int) * 14777874947659618129080868028987551010131095904401 = (3228003057724400496060686090218261030407561361 : Int) * 14777874947659618129080868028987551010131095904401 := rfl
  have hBridge19 : (q11EdgeS003G009082P03LogP1 * (q11EdgeS003G009082P03LogY ^ 2)) = q11EdgeS003G009082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P03LogY ^ 2) 1 q11EdgeS003G009082P03LogP1 q11EdgeS003G009082P03LogP2 q11EdgeS003G009082P03LogP1_exact hBridge19
theorem q11EdgeS003G009082P03LogP3_exact : (q11EdgeS003G009082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G009082P03LogP3 := by
  have hBridge1 : q11EdgeS003G009082P03LogP3 = N3.frac (183400665038075941680628917192409019157686565457691390073607837379641) (56809109387245822824888088730298956645018423526292265871448007367122414649) := rfl
  have hBridge2 : q11EdgeS003G009082P03LogP2 = N3.frac (3228003057724400496060686090218261030407561361) (14777874947659618129080868028987551010131095904401) := rfl
  have hBridge3 : q11EdgeS003G009082P03LogY = N3.frac (-238360059059) (1960663196493) := rfl
  have hInt4 : (1960663196493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1960663196493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3844200170082148327499049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-238360059059 : Int) * (-238360059059 : Int) * (3844200170082148327499049 : Int) = (56815517754609967965481 : Int) * 1960663196493 * 1960663196493 := rfl
  have hBridge8 : (q11EdgeS003G009082P03LogY * q11EdgeS003G009082P03LogY) = N3.frac (56815517754609967965481) (3844200170082148327499049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P03LogY ^ 2) = (q11EdgeS003G009082P03LogY * q11EdgeS003G009082P03LogY) := pow_two q11EdgeS003G009082P03LogY
  have hBridge10 : (q11EdgeS003G009082P03LogY ^ 2) = N3.frac (56815517754609967965481) (3844200170082148327499049) := hBridge9.trans hBridge8
  have hInt11 : (14777874947659618129080868028987551010131095904401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3844200170082148327499049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (56809109387245822824888088730298956645018423526292265871448007367122414649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3228003057724400496060686090218261030407561361 : Int) * (56815517754609967965481 : Int) * (56809109387245822824888088730298956645018423526292265871448007367122414649 : Int) = (183400665038075941680628917192409019157686565457691390073607837379641 : Int) * 14777874947659618129080868028987551010131095904401 * 3844200170082148327499049 := rfl
  have hBridge15 : (q11EdgeS003G009082P03LogP2 * (q11EdgeS003G009082P03LogY ^ 2)) = N3.frac (183400665038075941680628917192409019157686565457691390073607837379641) (56809109387245822824888088730298956645018423526292265871448007367122414649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (56809109387245822824888088730298956645018423526292265871448007367122414649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (56809109387245822824888088730298956645018423526292265871448007367122414649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (183400665038075941680628917192409019157686565457691390073607837379641 : Int) * 56809109387245822824888088730298956645018423526292265871448007367122414649 = (183400665038075941680628917192409019157686565457691390073607837379641 : Int) * 56809109387245822824888088730298956645018423526292265871448007367122414649 := rfl
  have hBridge19 : (q11EdgeS003G009082P03LogP2 * (q11EdgeS003G009082P03LogY ^ 2)) = q11EdgeS003G009082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P03LogY ^ 2) 2 q11EdgeS003G009082P03LogP2 q11EdgeS003G009082P03LogP3 q11EdgeS003G009082P03LogP2_exact hBridge19
theorem q11EdgeS003G009082P03LogP4_exact : (q11EdgeS003G009082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G009082P03LogP4 := by
  have hBridge1 : q11EdgeS003G009082P03LogP4 = N3.frac (10420003740678079281077178392176816890471656937361557135234920000262907405046229922980172321) (218385587968665761258097439641388944371961642663905488324307777463604518668069328126170716131168801) := rfl
  have hBridge2 : q11EdgeS003G009082P03LogP3 = N3.frac (183400665038075941680628917192409019157686565457691390073607837379641) (56809109387245822824888088730298956645018423526292265871448007367122414649) := rfl
  have hBridge3 : q11EdgeS003G009082P03LogY = N3.frac (-238360059059) (1960663196493) := rfl
  have hInt4 : (1960663196493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1960663196493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3844200170082148327499049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-238360059059 : Int) * (-238360059059 : Int) * (3844200170082148327499049 : Int) = (56815517754609967965481 : Int) * 1960663196493 * 1960663196493 := rfl
  have hBridge8 : (q11EdgeS003G009082P03LogY * q11EdgeS003G009082P03LogY) = N3.frac (56815517754609967965481) (3844200170082148327499049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P03LogY ^ 2) = (q11EdgeS003G009082P03LogY * q11EdgeS003G009082P03LogY) := pow_two q11EdgeS003G009082P03LogY
  have hBridge10 : (q11EdgeS003G009082P03LogY ^ 2) = N3.frac (56815517754609967965481) (3844200170082148327499049) := hBridge9.trans hBridge8
  have hInt11 : (56809109387245822824888088730298956645018423526292265871448007367122414649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3844200170082148327499049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (218385587968665761258097439641388944371961642663905488324307777463604518668069328126170716131168801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (183400665038075941680628917192409019157686565457691390073607837379641 : Int) * (56815517754609967965481 : Int) * (218385587968665761258097439641388944371961642663905488324307777463604518668069328126170716131168801 : Int) = (10420003740678079281077178392176816890471656937361557135234920000262907405046229922980172321 : Int) * 56809109387245822824888088730298956645018423526292265871448007367122414649 * 3844200170082148327499049 := rfl
  have hBridge15 : (q11EdgeS003G009082P03LogP3 * (q11EdgeS003G009082P03LogY ^ 2)) = N3.frac (10420003740678079281077178392176816890471656937361557135234920000262907405046229922980172321) (218385587968665761258097439641388944371961642663905488324307777463604518668069328126170716131168801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (218385587968665761258097439641388944371961642663905488324307777463604518668069328126170716131168801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (218385587968665761258097439641388944371961642663905488324307777463604518668069328126170716131168801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10420003740678079281077178392176816890471656937361557135234920000262907405046229922980172321 : Int) * 218385587968665761258097439641388944371961642663905488324307777463604518668069328126170716131168801 = (10420003740678079281077178392176816890471656937361557135234920000262907405046229922980172321 : Int) * 218385587968665761258097439641388944371961642663905488324307777463604518668069328126170716131168801 := rfl
  have hBridge19 : (q11EdgeS003G009082P03LogP3 * (q11EdgeS003G009082P03LogY ^ 2)) = q11EdgeS003G009082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P03LogY ^ 2) 3 q11EdgeS003G009082P03LogP3 q11EdgeS003G009082P03LogP4 q11EdgeS003G009082P03LogP3_exact hBridge19
theorem q11EdgeS003G009082P03LogP5_exact : (q11EdgeS003G009082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G009082P03LogP5 := by
  have hBridge1 : q11EdgeS003G009082P03LogP5 = N3.frac (592017907531597693874665802723400580393815685883958488730602404697588283270608306994811971152624446072943159651401) (839517914412634884903079921345700918350431340854112957033131718219649946871041171388067783462821146481500969271289585970249) := rfl
  have hBridge2 : q11EdgeS003G009082P03LogP4 = N3.frac (10420003740678079281077178392176816890471656937361557135234920000262907405046229922980172321) (218385587968665761258097439641388944371961642663905488324307777463604518668069328126170716131168801) := rfl
  have hBridge3 : q11EdgeS003G009082P03LogY = N3.frac (-238360059059) (1960663196493) := rfl
  have hInt4 : (1960663196493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1960663196493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3844200170082148327499049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-238360059059 : Int) * (-238360059059 : Int) * (3844200170082148327499049 : Int) = (56815517754609967965481 : Int) * 1960663196493 * 1960663196493 := rfl
  have hBridge8 : (q11EdgeS003G009082P03LogY * q11EdgeS003G009082P03LogY) = N3.frac (56815517754609967965481) (3844200170082148327499049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P03LogY ^ 2) = (q11EdgeS003G009082P03LogY * q11EdgeS003G009082P03LogY) := pow_two q11EdgeS003G009082P03LogY
  have hBridge10 : (q11EdgeS003G009082P03LogY ^ 2) = N3.frac (56815517754609967965481) (3844200170082148327499049) := hBridge9.trans hBridge8
  have hInt11 : (218385587968665761258097439641388944371961642663905488324307777463604518668069328126170716131168801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3844200170082148327499049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (839517914412634884903079921345700918350431340854112957033131718219649946871041171388067783462821146481500969271289585970249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10420003740678079281077178392176816890471656937361557135234920000262907405046229922980172321 : Int) * (56815517754609967965481 : Int) * (839517914412634884903079921345700918350431340854112957033131718219649946871041171388067783462821146481500969271289585970249 : Int) = (592017907531597693874665802723400580393815685883958488730602404697588283270608306994811971152624446072943159651401 : Int) * 218385587968665761258097439641388944371961642663905488324307777463604518668069328126170716131168801 * 3844200170082148327499049 := rfl
  have hBridge15 : (q11EdgeS003G009082P03LogP4 * (q11EdgeS003G009082P03LogY ^ 2)) = N3.frac (592017907531597693874665802723400580393815685883958488730602404697588283270608306994811971152624446072943159651401) (839517914412634884903079921345700918350431340854112957033131718219649946871041171388067783462821146481500969271289585970249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (839517914412634884903079921345700918350431340854112957033131718219649946871041171388067783462821146481500969271289585970249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (839517914412634884903079921345700918350431340854112957033131718219649946871041171388067783462821146481500969271289585970249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (592017907531597693874665802723400580393815685883958488730602404697588283270608306994811971152624446072943159651401 : Int) * 839517914412634884903079921345700918350431340854112957033131718219649946871041171388067783462821146481500969271289585970249 = (592017907531597693874665802723400580393815685883958488730602404697588283270608306994811971152624446072943159651401 : Int) * 839517914412634884903079921345700918350431340854112957033131718219649946871041171388067783462821146481500969271289585970249 := rfl
  have hBridge19 : (q11EdgeS003G009082P03LogP4 * (q11EdgeS003G009082P03LogY ^ 2)) = q11EdgeS003G009082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P03LogY ^ 2) 4 q11EdgeS003G009082P03LogP4 q11EdgeS003G009082P03LogP5 q11EdgeS003G009082P03LogP4_exact hBridge19
theorem q11EdgeS003G009082P03LogP6_exact : (q11EdgeS003G009082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G009082P03LogP6 := by
  have hBridge1 : q11EdgeS003G009082P03LogP6 = N3.frac (33635803936408531050906899397502148582114737774156321031945692577636585124240541574657578390496553378817827262111807705687674837161288881) (3227274909372061467266837986287066698453722330837211206607364187523569294418954451633902312472996501697893791080870873911022246576176423712289793201) := rfl
  have hBridge2 : q11EdgeS003G009082P03LogP5 = N3.frac (592017907531597693874665802723400580393815685883958488730602404697588283270608306994811971152624446072943159651401) (839517914412634884903079921345700918350431340854112957033131718219649946871041171388067783462821146481500969271289585970249) := rfl
  have hBridge3 : q11EdgeS003G009082P03LogY = N3.frac (-238360059059) (1960663196493) := rfl
  have hInt4 : (1960663196493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1960663196493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3844200170082148327499049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-238360059059 : Int) * (-238360059059 : Int) * (3844200170082148327499049 : Int) = (56815517754609967965481 : Int) * 1960663196493 * 1960663196493 := rfl
  have hBridge8 : (q11EdgeS003G009082P03LogY * q11EdgeS003G009082P03LogY) = N3.frac (56815517754609967965481) (3844200170082148327499049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P03LogY ^ 2) = (q11EdgeS003G009082P03LogY * q11EdgeS003G009082P03LogY) := pow_two q11EdgeS003G009082P03LogY
  have hBridge10 : (q11EdgeS003G009082P03LogY ^ 2) = N3.frac (56815517754609967965481) (3844200170082148327499049) := hBridge9.trans hBridge8
  have hInt11 : (839517914412634884903079921345700918350431340854112957033131718219649946871041171388067783462821146481500969271289585970249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3844200170082148327499049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3227274909372061467266837986287066698453722330837211206607364187523569294418954451633902312472996501697893791080870873911022246576176423712289793201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (592017907531597693874665802723400580393815685883958488730602404697588283270608306994811971152624446072943159651401 : Int) * (56815517754609967965481 : Int) * (3227274909372061467266837986287066698453722330837211206607364187523569294418954451633902312472996501697893791080870873911022246576176423712289793201 : Int) = (33635803936408531050906899397502148582114737774156321031945692577636585124240541574657578390496553378817827262111807705687674837161288881 : Int) * 839517914412634884903079921345700918350431340854112957033131718219649946871041171388067783462821146481500969271289585970249 * 3844200170082148327499049 := rfl
  have hBridge15 : (q11EdgeS003G009082P03LogP5 * (q11EdgeS003G009082P03LogY ^ 2)) = N3.frac (33635803936408531050906899397502148582114737774156321031945692577636585124240541574657578390496553378817827262111807705687674837161288881) (3227274909372061467266837986287066698453722330837211206607364187523569294418954451633902312472996501697893791080870873911022246576176423712289793201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3227274909372061467266837986287066698453722330837211206607364187523569294418954451633902312472996501697893791080870873911022246576176423712289793201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3227274909372061467266837986287066698453722330837211206607364187523569294418954451633902312472996501697893791080870873911022246576176423712289793201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33635803936408531050906899397502148582114737774156321031945692577636585124240541574657578390496553378817827262111807705687674837161288881 : Int) * 3227274909372061467266837986287066698453722330837211206607364187523569294418954451633902312472996501697893791080870873911022246576176423712289793201 = (33635803936408531050906899397502148582114737774156321031945692577636585124240541574657578390496553378817827262111807705687674837161288881 : Int) * 3227274909372061467266837986287066698453722330837211206607364187523569294418954451633902312472996501697893791080870873911022246576176423712289793201 := rfl
  have hBridge19 : (q11EdgeS003G009082P03LogP5 * (q11EdgeS003G009082P03LogY ^ 2)) = q11EdgeS003G009082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P03LogY ^ 2) 5 q11EdgeS003G009082P03LogP5 q11EdgeS003G009082P03LogP6 q11EdgeS003G009082P03LogP5_exact hBridge19
def q11EdgeS003G009082P03LogPositive : QI := ⟨((1255580159371 : Rat) / 1099511627776), ((1255580159379 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G009082P03LogPositive_exact : logPos q11EdgeS003G009082P03LogArgument q11EdgeS003G009082P03LogK = q11EdgeS003G009082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G009082P03LogArgument q11EdgeS003G009082P03LogK q11EdgeS003G009082P03LogDown q11EdgeS003G009082P03LogUp q11EdgeS003G009082P03LogY q11EdgeS003G009082P03LogH0 q11EdgeS003G009082P03LogP6 q11EdgeS003G009082P03LogPositive
    q11EdgeS003G009082P03LogDown_exact q11EdgeS003G009082P03LogUp_exact q11EdgeS003G009082P03LogY_exact q11EdgeS003G009082P03LogH0_exact q11EdgeS003G009082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P03LogDown = N3.frac (861151568717) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G009082P03LogUp = N3.frac (430575784359) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G009082P03LogY = N3.frac (-238360059059) (1960663196493) := rfl
  have hBridge7 : q11EdgeS003G009082P03LogH0 = N3.frac (324820988355274967182755648802916772804251277681553043626651726697156127358515848447898650344903508574476553991078308204538988) (323214397048864430687685769718094853564916066228833488457755711514565229545350850984406096633186141395377873169446490598545865) := rfl
  have hBridge8 : q11EdgeS003G009082P03LogP6 = N3.frac (33635803936408531050906899397502148582114737774156321031945692577636585124240541574657578390496553378817827262111807705687674837161288881) (3227274909372061467266837986287066698453722330837211206607364187523569294418954451633902312472996501697893791080870873911022246576176423712289793201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (861151568717 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 861151568716 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G009082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1960663196493 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1960663196492 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-238360059059 : Int) * 1 < (0 : Int) * 1960663196493 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 238360059058 rfl
  have hBridge16 : q11EdgeS003G009082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G009082P03LogY) = N3.frac (238360059059) (1960663196493) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-238360059059) (1960663196493))
  have hInt18 : (1960663196493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (323214397048864430687685769718094853564916066228833488457755711514565229545350850984406096633186141395377873169446490598545865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (633714572870384200587928623428228959092761090691475955482227334135075029287541884598263373122019785291330248144010897280466008488567651445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-238360059059 : Int) * (324820988355274967182755648802916772804251277681553043626651726697156127358515848447898650344903508574476553991078308204538988 : Int) * (633714572870384200587928623428228959092761090691475955482227334135075029287541884598263373122019785291330248144010897280466008488567651445 : Int) = (-77424349967966092451865923295029104617083019594451192073689909121958461524519563302628615780657591023468544309324227702727717431548092292 : Int) * 1960663196493 * 323214397048864430687685769718094853564916066228833488457755711514565229545350850984406096633186141395377873169446490598545865 := rfl
  have hBridge22 : (q11EdgeS003G009082P03LogY * q11EdgeS003G009082P03LogH0) = N3.frac (-77424349967966092451865923295029104617083019594451192073689909121958461524519563302628615780657591023468544309324227702727717431548092292) (633714572870384200587928623428228959092761090691475955482227334135075029287541884598263373122019785291330248144010897280466008488567651445) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (633714572870384200587928623428228959092761090691475955482227334135075029287541884598263373122019785291330248144010897280466008488567651445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (633714572870384200587928623428228959092761090691475955482227334135075029287541884598263373122019785291330248144010897280466008488567651445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-77424349967966092451865923295029104617083019594451192073689909121958461524519563302628615780657591023468544309324227702727717431548092292 : Int) * (633714572870384200587928623428228959092761090691475955482227334135075029287541884598263373122019785291330248144010897280466008488567651445 : Int) = (-154848699935932184903731846590058209234166039188902384147379818243916923049039126605257231561315182046937088618648455405455434863096184584 : Int) * 1 * 633714572870384200587928623428228959092761090691475955482227334135075029287541884598263373122019785291330248144010897280466008488567651445 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G009082P03LogY * q11EdgeS003G009082P03LogH0)) = N3.frac (-154848699935932184903731846590058209234166039188902384147379818243916923049039126605257231561315182046937088618648455405455434863096184584) (633714572870384200587928623428228959092761090691475955482227334135075029287541884598263373122019785291330248144010897280466008488567651445) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1960663196493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3227274909372061467266837986287066698453722330837211206607364187523569294418954451633902312472996501697893791080870873911022246576176423712289793201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6327599139771082919840274254370355493694967365613540989176556109903335242572051860267498874580609824764999142226238221108567238437280091937643267305810598444093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (238360059059 : Int) * (33635803936408531050906899397502148582114737774156321031945692577636585124240541574657578390496553378817827262111807705687674837161288881 : Int) * (6327599139771082919840274254370355493694967365613540989176556109903335242572051860267498874580609824764999142226238221108567238437280091937643267305810598444093 : Int) = (8017432212779282141645603875899183653112262006962198885072739108486114372853056342257525242860680627710963305799030757788965464394153025583720022979 : Int) * 1960663196493 * 3227274909372061467266837986287066698453722330837211206607364187523569294418954451633902312472996501697893791080870873911022246576176423712289793201 := rfl
  have hBridge32 : ((-q11EdgeS003G009082P03LogY) * q11EdgeS003G009082P03LogP6) = N3.frac (8017432212779282141645603875899183653112262006962198885072739108486114372853056342257525242860680627710963305799030757788965464394153025583720022979) (6327599139771082919840274254370355493694967365613540989176556109903335242572051860267498874580609824764999142226238221108567238437280091937643267305810598444093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1960663196493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1960663196493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3844200170082148327499049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-238360059059 : Int) * (-238360059059 : Int) * (3844200170082148327499049 : Int) = (56815517754609967965481 : Int) * 1960663196493 * 1960663196493 := rfl
  have hBridge37 : (q11EdgeS003G009082P03LogY * q11EdgeS003G009082P03LogY) = N3.frac (56815517754609967965481) (3844200170082148327499049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G009082P03LogY ^ 2) = (q11EdgeS003G009082P03LogY * q11EdgeS003G009082P03LogY) := pow_two q11EdgeS003G009082P03LogY
  have hBridge39 : (q11EdgeS003G009082P03LogY ^ 2) = N3.frac (56815517754609967965481) (3844200170082148327499049) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3844200170082148327499049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3844200170082148327499049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3844200170082148327499049 - (56815517754609967965481 : Int) * 1) * (3844200170082148327499049 : Int) = (3787384652327538359533568 : Int) * 1 * 3844200170082148327499049 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G009082P03LogY ^ 2)) = N3.frac (3787384652327538359533568) (3844200170082148327499049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6327599139771082919840274254370355493694967365613540989176556109903335242572051860267498874580609824764999142226238221108567238437280091937643267305810598444093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3844200170082148327499049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6234080122715829969507770448885621082794727705118312900492897723279828826219155486205506510306661729392822829074812616320161357850306093927916436810408684158976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3787384652327538359533568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (8017432212779282141645603875899183653112262006962198885072739108486114372853056342257525242860680627710963305799030757788965464394153025583720022979 : Int) * 3844200170082148327499049 * (6234080122715829969507770448885621082794727705118312900492897723279828826219155486205506510306661729392822829074812616320161357850306093927916436810408684158976 : Int) = (8017432212779282141645603875899183653112262006962198885072739108486114372853056342257525242860680627710963305799030757788965464394153025583720022979 : Int) * 6327599139771082919840274254370355493694967365613540989176556109903335242572051860267498874580609824764999142226238221108567238437280091937643267305810598444093 * (3787384652327538359533568 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G009082P03LogY) * q11EdgeS003G009082P03LogP6) / ((1 : Rat) - (q11EdgeS003G009082P03LogY ^ 2))) = N3.frac (8017432212779282141645603875899183653112262006962198885072739108486114372853056342257525242860680627710963305799030757788965464394153025583720022979) (6234080122715829969507770448885621082794727705118312900492897723279828826219155486205506510306661729392822829074812616320161357850306093927916436810408684158976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6234080122715829969507770448885621082794727705118312900492897723279828826219155486205506510306661729392822829074812616320161357850306093927916436810408684158976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3117040061357914984753885224442810541397363852559156450246448861639914413109577743102753255153330864696411414537406308160080678925153046963958218405204342079488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (8017432212779282141645603875899183653112262006962198885072739108486114372853056342257525242860680627710963305799030757788965464394153025583720022979 : Int) * (3117040061357914984753885224442810541397363852559156450246448861639914413109577743102753255153330864696411414537406308160080678925153046963958218405204342079488 : Int) = (8017432212779282141645603875899183653112262006962198885072739108486114372853056342257525242860680627710963305799030757788965464394153025583720022979 : Int) * 1 * 6234080122715829969507770448885621082794727705118312900492897723279828826219155486205506510306661729392822829074812616320161357850306093927916436810408684158976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G009082P03LogY) * q11EdgeS003G009082P03LogP6) / ((1 : Rat) - (q11EdgeS003G009082P03LogY ^ 2)))) = N3.frac (8017432212779282141645603875899183653112262006962198885072739108486114372853056342257525242860680627710963305799030757788965464394153025583720022979) (3117040061357914984753885224442810541397363852559156450246448861639914413109577743102753255153330864696411414537406308160080678925153046963958218405204342079488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G009082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G009082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G009082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G009082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((430575784359 : Int) * 1099511627776 - (861151568717 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G009082P03LogUp - q11EdgeS003G009082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (861151568717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (861151568717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (861151568717 : Int) = (1 : Int) * 1099511627776 * (861151568717 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G009082P03LogUp - q11EdgeS003G009082P03LogDown) / q11EdgeS003G009082P03LogDown) = N3.frac (1) (861151568717) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (633714572870384200587928623428228959092761090691475955482227334135075029287541884598263373122019785291330248144010897280466008488567651445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3117040061357914984753885224442810541397363852559156450246448861639914413109577743102753255153330864696411414537406308160080678925153046963958218405204342079488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (109096402147527024466385982855498368948907734839570475758625710157397004458835221008596363930366580264374399508809220785602823762380356643738537644182151972782080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-154848699935932184903731846590058209234166039188902384147379818243916923049039126605257231561315182046937088618648455405455434863096184584 : Int) * 3117040061357914984753885224442810541397363852559156450246448861639914413109577743102753255153330864696411414537406308160080678925153046963958218405204342079488 - (8017432212779282141645603875899183653112262006962198885072739108486114372853056342257525242860680627710963305799030757788965464394153025583720022979 : Int) * 633714572870384200587928623428228959092761090691475955482227334135075029287541884598263373122019785291330248144010897280466008488567651445) * (109096402147527024466385982855498368948907734839570475758625710157397004458835221008596363930366580264374399508809220785602823762380356643738537644182151972782080 : Int) = (-26657799526199784198817322029724567203063150352044428635703345722083237407027732049450671434699196134506739557559924398563792051610740269875093728388019413173161 : Int) * 633714572870384200587928623428228959092761090691475955482227334135075029287541884598263373122019785291330248144010897280466008488567651445 * 3117040061357914984753885224442810541397363852559156450246448861639914413109577743102753255153330864696411414537406308160080678925153046963958218405204342079488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G009082P03LogY * q11EdgeS003G009082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G009082P03LogY) * q11EdgeS003G009082P03LogP6) / ((1 : Rat) - (q11EdgeS003G009082P03LogY ^ 2))))) = N3.frac (-26657799526199784198817322029724567203063150352044428635703345722083237407027732049450671434699196134506739557559924398563792051610740269875093728388019413173161) (109096402147527024466385982855498368948907734839570475758625710157397004458835221008596363930366580264374399508809220785602823762380356643738537644182151972782080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G009082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (109096402147527024466385982855498368948907734839570475758625710157397004458835221008596363930366580264374399508809220785602823762380356643738537644182151972782080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (10404243674042417952192877088117443938151143535573051048147746101131153531917116261348377602612169290959777785187646940765650154340778030752042545717444608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-26657799526199784198817322029724567203063150352044428635703345722083237407027732049450671434699196134506739557559924398563792051610740269875093728388019413173161 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 109096402147527024466385982855498368948907734839570475758625710157397004458835221008596363930366580264374399508809220785602823762380356643738537644182151972782080) * (10404243674042417952192877088117443938151143535573051048147746101131153531917116261348377602612169290959777785187646940765650154340778030752042545717444608000000000000000000000 : Int) = (11881058463037953861243490369635503161578574506578212740788646643466385299367946421636849625838047643106775805152096393804519236591836000549139794638763320254789799278789281447 : Int) * 109096402147527024466385982855498368948907734839570475758625710157397004458835221008596363930366580264374399508809220785602823762380356643738537644182151972782080 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G009082P03LogY * q11EdgeS003G009082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G009082P03LogY) * q11EdgeS003G009082P03LogP6) / ((1 : Rat) - (q11EdgeS003G009082P03LogY ^ 2))))) + ((q11EdgeS003G009082P03LogK : Rat) * L2.lo)) = N3.frac (11881058463037953861243490369635503161578574506578212740788646643466385299367946421636849625838047643106775805152096393804519236591836000549139794638763320254789799278789281447) (10404243674042417952192877088117443938151143535573051048147746101131153531917116261348377602612169290959777785187646940765650154340778030752042545717444608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (633714572870384200587928623428228959092761090691475955482227334135075029287541884598263373122019785291330248144010897280466008488567651445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3117040061357914984753885224442810541397363852559156450246448861639914413109577743102753255153330864696411414537406308160080678925153046963958218405204342079488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (36365467382509008155461994285166122982969244946523491919541903385799001486278407002865454643455526754791466502936406928534274587460118881246179214727383990927360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-154848699935932184903731846590058209234166039188902384147379818243916923049039126605257231561315182046937088618648455405455434863096184584 : Int) * 3117040061357914984753885224442810541397363852559156450246448861639914413109577743102753255153330864696411414537406308160080678925153046963958218405204342079488 + (8017432212779282141645603875899183653112262006962198885072739108486114372853056342257525242860680627710963305799030757788965464394153025583720022979 : Int) * 633714572870384200587928623428228959092761090691475955482227334135075029287541884598263373122019785291330248144010897280466008488567651445) * (36365467382509008155461994285166122982969244946523491919541903385799001486278407002865454643455526754791466502936406928534274587460118881246179214727383990927360 : Int) = (-8885933175212854647974257426603124977250069165442190098405330600042715223144568014450319163580389789168830637873385655719286632855170895789167672199053003854877 : Int) * 633714572870384200587928623428228959092761090691475955482227334135075029287541884598263373122019785291330248144010897280466008488567651445 * 3117040061357914984753885224442810541397363852559156450246448861639914413109577743102753255153330864696411414537406308160080678925153046963958218405204342079488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G009082P03LogY * q11EdgeS003G009082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G009082P03LogY) * q11EdgeS003G009082P03LogP6) / ((1 : Rat) - (q11EdgeS003G009082P03LogY ^ 2))))) = N3.frac (-8885933175212854647974257426603124977250069165442190098405330600042715223144568014450319163580389789168830637873385655719286632855170895789167672199053003854877) (36365467382509008155461994285166122982969244946523491919541903385799001486278407002865454643455526754791466502936406928534274587460118881246179214727383990927360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (36365467382509008155461994285166122982969244946523491919541903385799001486278407002865454643455526754791466502936406928534274587460118881246179214727383990927360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (861151568717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (36365467382509008155461994285166122982969244946523491919541903385799001486278407002865454643455526754791466502936406928534274587460118881246179214727383990927360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-8885933175212854647974257426603124977250069165442190098405330600042715223144568014450319163580389789168830637873385655719286632855170895789167672199053003854877 : Int) * 861151568717 + (1 : Int) * 36365467382509008155461994285166122982969244946523491919541903385799001486278407002865454643455526754791466502936406928534274587460118881246179214727383990927360) * (36365467382509008155461994285166122982969244946523491919541903385799001486278407002865454643455526754791466502936406928534274587460118881246179214727383990927360 : Int) = (-8885933175170625766667464171993976741070573713786377743071726849180883181496511202661965463514182800974639582043413016718243758640969228358797826627720316064797 : Int) * 36365467382509008155461994285166122982969244946523491919541903385799001486278407002865454643455526754791466502936406928534274587460118881246179214727383990927360 * 861151568717 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G009082P03LogY * q11EdgeS003G009082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G009082P03LogY) * q11EdgeS003G009082P03LogP6) / ((1 : Rat) - (q11EdgeS003G009082P03LogY ^ 2))))) + ((q11EdgeS003G009082P03LogUp - q11EdgeS003G009082P03LogDown) / q11EdgeS003G009082P03LogDown)) = N3.frac (-8885933175170625766667464171993976741070573713786377743071726849180883181496511202661965463514182800974639582043413016718243758640969228358797826627720316064797) (36365467382509008155461994285166122982969244946523491919541903385799001486278407002865454643455526754791466502936406928534274587460118881246179214727383990927360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G009082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (36365467382509008155461994285166122982969244946523491919541903385799001486278407002865454643455526754791466502936406928534274587460118881246179214727383990927360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (3468081224680805984064292362705814646050381178524350349382582033710384510639038753782792534204056430319925928395882313588550051446926010250680848572481536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-8885933175170625766667464171993976741070573713786377743071726849180883181496511202661965463514182800974639582043413016718243758640969228358797826627720316064797 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 36365467382509008155461994285166122982969244946523491919541903385799001486278407002865454643455526754791466502936406928534274587460118881246179214727383990927360) * (3468081224680805984064292362705814646050381178524350349382582033710384510639038753782792534204056430319925928395882313588550051446926010250680848572481536000000000000000000000 : Int) = (3960352821034519258470715328736205567052788880491061279717697781639538228694785046002781594139794814675118732640649947841564343928993901808676846474360721946115867645706233971 : Int) * 36365467382509008155461994285166122982969244946523491919541903385799001486278407002865454643455526754791466502936406928534274587460118881246179214727383990927360 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G009082P03LogY * q11EdgeS003G009082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G009082P03LogY) * q11EdgeS003G009082P03LogP6) / ((1 : Rat) - (q11EdgeS003G009082P03LogY ^ 2))))) + ((q11EdgeS003G009082P03LogUp - q11EdgeS003G009082P03LogDown) / q11EdgeS003G009082P03LogDown)) + ((q11EdgeS003G009082P03LogK : Rat) * L2.hi)) = N3.frac (3960352821034519258470715328736205567052788880491061279717697781639538228694785046002781594139794814675118732640649947841564343928993901808676846474360721946115867645706233971) (3468081224680805984064292362705814646050381178524350349382582033710384510639038753782792534204056430319925928395882313588550051446926010250680848572481536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (10404243674042417952192877088117443938151143535573051048147746101131153531917116261348377602612169290959777785187646940765650154340778030752042545717444608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1255580159371 : Int) * 10404243674042417952192877088117443938151143535573051048147746101131153531917116261348377602612169290959777785187646940765650154340778030752042545717444608000000000000000000000 ≤ (11881058463037953861243490369635503161578574506578212740788646643466385299367946421636849625838047643106775805152096393804519236591836000549139794638763320254789799278789281447 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7783671815690462572197334759082129972798867635281576925106380669285463425755320809653887978861510221223364183850849820569636180437206944163361713441701697741913674292366671872 rfl
  have hInt115 : (11881058463037953861243490369635503161578574506578212740788646643466385299367946421636849625838047643106775805152096393804519236591836000549139794638763320254789799278789281447 : Int) * 1099511627776 < ((1255580159371 : Int)+1) * 10404243674042417952192877088117443938151143535573051048147746101131153531917116261348377602612169290959777785187646940765650154340778030752042545717444608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2620571858351955379995542329035313965352275900291474123041365431845690106161795451694489623750659069736413601336797120196013973903571086588680832275742910258086325707633328127 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G009082P03LogY * q11EdgeS003G009082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G009082P03LogY) * q11EdgeS003G009082P03LogP6) / ((1 : Rat) - (q11EdgeS003G009082P03LogY ^ 2))))) + ((q11EdgeS003G009082P03LogK : Rat) * L2.lo))) = N3.frac (1255580159371) 1099511627776 := root129_rdn_cert (1255580159371 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3468081224680805984064292362705814646050381178524350349382582033710384510639038753782792534204056430319925928395882313588550051446926010250680848572481536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1255580159379 : Int)-1) * 3468081224680805984064292362705814646050381178524350349382582033710384510639038753782792534204056430319925928395882313588550051446926010250680848572481536000000000000000000000 < (3960352821034519258470715328736205567052788880491061279717697781639538228694785046002781594139794814675118732640649947841564343928993901808676846474360721946115867645706233971 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2362077517816354560905395320700758559944235348479207862468931351356042709624282306620290026885701627334635843444860831948128880912268404138153280130139587833034170564918378495 rfl
  have hInt119 : (3960352821034519258470715328736205567052788880491061279717697781639538228694785046002781594139794814675118732640649947841564343928993901808676846474360721946115867645706233971 : Int) * 1099511627776 ≤ (1255580159379 : Int) * 3468081224680805984064292362705814646050381178524350349382582033710384510639038753782792534204056430319925928395882313588550051446926010250680848572481536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1106003706864451423158897042005056086106145830045142486913650682354341801014756447162502507318354802985290084951021481640421170534657606112527568442341948166965829435081621504 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G009082P03LogY * q11EdgeS003G009082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G009082P03LogY) * q11EdgeS003G009082P03LogP6) / ((1 : Rat) - (q11EdgeS003G009082P03LogY ^ 2))))) + ((q11EdgeS003G009082P03LogUp - q11EdgeS003G009082P03LogDown) / q11EdgeS003G009082P03LogDown)) + ((q11EdgeS003G009082P03LogK : Rat) * L2.hi))) = N3.frac (1255580159379) 1099511627776 := root129_rup_cert (1255580159379 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G009082P03LogPositive.lo = N3.frac (1255580159371) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G009082P03LogPositive.hi = N3.frac (1255580159379) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1255580159371 : Int) * 1099511627776 = (1255580159371 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G009082P03LogY * q11EdgeS003G009082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G009082P03LogY) * q11EdgeS003G009082P03LogP6) / ((1 : Rat) - (q11EdgeS003G009082P03LogY ^ 2))))) + ((q11EdgeS003G009082P03LogK : Rat) * L2.lo))) = q11EdgeS003G009082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1255580159379 : Int) * 1099511627776 = (1255580159379 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G009082P03LogY * q11EdgeS003G009082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G009082P03LogY) * q11EdgeS003G009082P03LogP6) / ((1 : Rat) - (q11EdgeS003G009082P03LogY ^ 2))))) + ((q11EdgeS003G009082P03LogUp - q11EdgeS003G009082P03LogDown) / q11EdgeS003G009082P03LogDown)) + ((q11EdgeS003G009082P03LogK : Rat) * L2.hi))) = q11EdgeS003G009082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G009082P03LogValue : QI := ⟨((1255580159371 : Rat) / 1099511627776), ((1255580159379 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G009082P03LogValue_exact : logI q11EdgeS003G009082P03LogArgument = q11EdgeS003G009082P03LogValue := by
  refine q11LogI082_exact q11EdgeS003G009082P03LogArgument q11EdgeS003G009082P03LogK q11EdgeS003G009082P03LogPositive q11EdgeS003G009082P03LogValue q11EdgeS003G009082P03LogK_exact q11EdgeS003G009082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P03LogArgument = N3.frac (4999780484739778189646802564187586063538001) (1595920212827178952990971893047851001562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1595920212827178952990971893047851001562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1595920212827178952990971893047851001562499 rfl
  have hInt7 : (0 : Int) * 1595920212827178952990971893047851001562500 < (4999780484739778189646802564187586063538001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4999780484739778189646802564187586063538000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G009082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G009082P03LogPositive.lo = N3.frac (1255580159371) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G009082P03LogPositive.hi = N3.frac (1255580159379) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G009082P03LogValue.lo = N3.frac (1255580159371) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G009082P03LogValue.hi = N3.frac (1255580159379) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1255580159371 : Int) * 1099511627776 = (1255580159371 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G009082P03LogPositive.lo = q11EdgeS003G009082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1255580159379 : Int) * 1099511627776 = (1255580159379 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G009082P03LogPositive.hi = q11EdgeS003G009082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G009082P03AtanMagnitude : Rat := ((2216441888662148730999 : Rat) / 295238613537500000000)
def q11EdgeS003G009082P03AtanReduced : Rat := ((295238613537500000000 : Rat) / 2216441888662148730999)
def q11EdgeS003G009082P03AtanRatio : Rat := ((-60911025559538160647 : Rat) / 538882715775652642588)
def q11EdgeS003G009082P03AtanDown : Rat := ((-124280068561 : Rat) / 1099511627776)
def q11EdgeS003G009082P03AtanUp : Rat := ((-7767504285 : Rat) / 68719476736)
def q11EdgeS003G009082P03AtanIndex : Nat := 1
theorem q11EdgeS003G009082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G009082P03AtanArgument = q11EdgeS003G009082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G009082P03AtanArgument = N3.frac (2216441888662148730999) (295238613537500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (295238613537500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 295238613537499999999 rfl
  have hInt5 : (0 : Int) * 295238613537500000000 ≤ (2216441888662148730999 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2216441888662148730999 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G009082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G009082P03AtanMagnitude = N3.frac (2216441888662148730999) (295238613537500000000) := rfl
  have hInt8 : (295238613537500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (295238613537500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2216441888662148730999 : Int) * 295238613537500000000 = (2216441888662148730999 : Int) * 295238613537500000000 := rfl
  have hBridge11 : q11EdgeS003G009082P03AtanArgument = q11EdgeS003G009082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G009082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G009082P03AtanMagnitude = q11EdgeS003G009082P03AtanReduced := by
  have hBridge1 : q11EdgeS003G009082P03AtanMagnitude = N3.frac (2216441888662148730999) (295238613537500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (295238613537500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 295238613537499999999 rfl
  have hInt5 : (1 : Int) * 295238613537500000000 < (2216441888662148730999 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1921203275124648730998 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G009082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (295238613537500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2216441888662148730999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2216441888662148730999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 295238613537500000000 * (2216441888662148730999 : Int) = (295238613537500000000 : Int) * 1 * (2216441888662148730999 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G009082P03AtanMagnitude) = N3.frac (295238613537500000000) (2216441888662148730999) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G009082P03AtanReduced = N3.frac (295238613537500000000) (2216441888662148730999) := rfl
  have hInt14 : (2216441888662148730999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2216441888662148730999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (295238613537500000000 : Int) * 2216441888662148730999 = (295238613537500000000 : Int) * 2216441888662148730999 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G009082P03AtanMagnitude) = q11EdgeS003G009082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G009082P03AtanIndex_exact : atIdx q11EdgeS003G009082P03AtanReduced = q11EdgeS003G009082P03AtanIndex := by
  have hBridge1 : q11EdgeS003G009082P03AtanReduced = N3.frac (295238613537500000000) (2216441888662148730999) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2216441888662148730999 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2216441888662148730998 rfl
  have hInt12 : (1 : Int) * 2216441888662148730999 ≤ (295238613537500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 145467019637851269001 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G009082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2216441888662148730999 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2216441888662148730998 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (295238613537500000000 : Int) * 8 < (3 : Int) * 2216441888662148730999 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4287416757686446192996 rfl
  have hBridge25 : q11EdgeS003G009082P03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G009082P03AtanIndex]
theorem q11EdgeS003G009082P03AtanRatio_exact : (q11EdgeS003G009082P03AtanReduced - (q11EdgeS003G009082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G009082P03AtanReduced * ((q11EdgeS003G009082P03AtanIndex : Rat) / 4)) = q11EdgeS003G009082P03AtanRatio := by
  have hBridge1 : q11EdgeS003G009082P03AtanReduced = N3.frac (295238613537500000000) (2216441888662148730999) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G009082P03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G009082P03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G009082P03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G009082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2216441888662148730999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8865767554648594923996 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((295238613537500000000 : Int) * 4 - (1 : Int) * 2216441888662148730999) * (8865767554648594923996 : Int) = (-1035487434512148730999 : Int) * 2216441888662148730999 * 4 := rfl
  have hBridge16 : (q11EdgeS003G009082P03AtanReduced - ((q11EdgeS003G009082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1035487434512148730999) (8865767554648594923996) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2216441888662148730999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2216441888662148730999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (295238613537500000000 : Int) * (1 : Int) * (2216441888662148730999 : Int) = (73809653384375000000 : Int) * 2216441888662148730999 * 4 := rfl
  have hBridge22 : (q11EdgeS003G009082P03AtanReduced * ((q11EdgeS003G009082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (73809653384375000000) (2216441888662148730999) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2216441888662148730999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2216441888662148730999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2216441888662148730999 + (73809653384375000000 : Int) * 1) * (2216441888662148730999 : Int) = (2290251542046523730999 : Int) * 1 * 2216441888662148730999 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G009082P03AtanReduced * ((q11EdgeS003G009082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2290251542046523730999) (2216441888662148730999) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8865767554648594923996 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2216441888662148730999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (538882715775652642588 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2290251542046523730999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1035487434512148730999 : Int) * 2216441888662148730999 * (538882715775652642588 : Int) = (-60911025559538160647 : Int) * 8865767554648594923996 * (2290251542046523730999 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G009082P03AtanReduced - ((q11EdgeS003G009082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G009082P03AtanReduced * ((q11EdgeS003G009082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-60911025559538160647) (538882715775652642588) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G009082P03AtanRatio = N3.frac (-60911025559538160647) (538882715775652642588) := rfl
  have hInt35 : (538882715775652642588 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (538882715775652642588 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-60911025559538160647 : Int) * 538882715775652642588 = (-60911025559538160647 : Int) * 538882715775652642588 := rfl
  have hBridge38 : ((q11EdgeS003G009082P03AtanReduced - ((q11EdgeS003G009082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G009082P03AtanReduced * ((q11EdgeS003G009082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G009082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G009082P03AtanDown_exact : rdn q11EdgeS003G009082P03AtanRatio = q11EdgeS003G009082P03AtanDown := by
  have hBridge1 : q11EdgeS003G009082P03AtanRatio = N3.frac (-60911025559538160647) (538882715775652642588) := rfl
  have hInt2 : 0 < (538882715775652642588 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-124280068561 : Int) * 538882715775652642588 ≤ (-60911025559538160647 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 462642499585513144796 rfl
  have hInt4 : (-60911025559538160647 : Int) * 1099511627776 < ((-124280068561 : Int)+1) * 538882715775652642588 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76240216190139497791 rfl
  have hBridge5 : (rdn q11EdgeS003G009082P03AtanRatio) = N3.frac (-124280068561) 1099511627776 := root129_rdn_cert (-124280068561 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G009082P03AtanDown = N3.frac (-124280068561) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-124280068561 : Int) * 1099511627776 = (-124280068561 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G009082P03AtanRatio) = q11EdgeS003G009082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G009082P03AtanUp_exact : rup q11EdgeS003G009082P03AtanRatio = q11EdgeS003G009082P03AtanUp := by
  have hBridge1 : q11EdgeS003G009082P03AtanRatio = N3.frac (-60911025559538160647) (538882715775652642588) := rfl
  have hInt2 : 0 < (538882715775652642588 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-124280068560 : Int)-1) * 538882715775652642588 < (-60911025559538160647 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 462642499585513144795 rfl
  have hInt4 : (-60911025559538160647 : Int) * 1099511627776 ≤ (-124280068560 : Int) * 538882715775652642588 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76240216190139497792 rfl
  have hBridge5 : (rup q11EdgeS003G009082P03AtanRatio) = N3.frac (-124280068560) 1099511627776 := root129_rup_cert (-124280068560 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G009082P03AtanUp = N3.frac (-7767504285) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-124280068560 : Int) * 68719476736 = (-7767504285 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G009082P03AtanRatio) = q11EdgeS003G009082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G009082P03AtanH0 : Rat := ((809970922926247491581414058342307228841947438074238208469111366081795320776634513200484778817109899984647081763016535979343 : Rat) / (315 * 2 ^ 400))
def q11EdgeS003G009082P03AtanH1 : Rat := ((222574910668741005210864669700377528572533985886000090878682075360010578148444014742473307250263057 : Rat) / (315 * 2 ^ 320))
def q11EdgeS003G009082P03AtanH2 : Rat := ((110305538412990897184814037177180863102459398450401335768920899045426962063 : Rat) / (315 * 2 ^ 240))
def q11EdgeS003G009082P03AtanH3 : Rat := ((13024173514154133996197895497071812223544605551965 : Rat) / (63 * 2 ^ 160))
def q11EdgeS003G009082P03AtanH4 : Rat := ((1196288563344289016024677 : Rat) / (9 * 2 ^ 80))
def q11EdgeS003G009082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G009082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G009082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G009082P03AtanP1 : Rat := ((15445535441526860610721 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G009082P03AtanP2 : Rat := ((238564565075462352951993802229051305100139841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G009082P03AtanP3 : Rat := ((3684757444965494884433319086668887844568518829955106659691763835361 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G009082P03AtanP4 : Rat := ((56913051709644511817432301335990597645340593120246675504684800298608311537112997755505281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G009082P03AtanP5 : Rat := ((879052557266765193969033092565172708709831790047668730621421178992730203605578691837220254802816535587600717601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G009082P03AtanP6 : Rat := ((13577437428228642062051364824327839475774422516135442271122338171037715837350185360777020714263935388003527797233878741711360714000321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G009082P03AtanH6_exact : hsum (-q11EdgeS003G009082P03AtanDown ^ 2) 6 0 = q11EdgeS003G009082P03AtanH6 := by
  have hBridge1 : q11EdgeS003G009082P03AtanDown = N3.frac (-124280068561) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-124280068561 : Int) * (-124280068561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15445535441526860610721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G009082P03AtanDown * q11EdgeS003G009082P03AtanDown) = N3.frac (15445535441526860610721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P03AtanDown ^ 2) = (q11EdgeS003G009082P03AtanDown * q11EdgeS003G009082P03AtanDown) := pow_two q11EdgeS003G009082P03AtanDown
  have hBridge8 : (q11EdgeS003G009082P03AtanDown ^ 2) = N3.frac (15445535441526860610721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P03AtanDown ^ 2)) = N3.frac (-15445535441526860610721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15445535441526860610721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G009082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G009082P03AtanH5_exact : hsum (-q11EdgeS003G009082P03AtanDown ^ 2) 5 1 = q11EdgeS003G009082P03AtanH5 := by
  have hBridge1 : q11EdgeS003G009082P03AtanDown = N3.frac (-124280068561) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-124280068561 : Int) * (-124280068561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15445535441526860610721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G009082P03AtanDown * q11EdgeS003G009082P03AtanDown) = N3.frac (15445535441526860610721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P03AtanDown ^ 2) = (q11EdgeS003G009082P03AtanDown * q11EdgeS003G009082P03AtanDown) := pow_two q11EdgeS003G009082P03AtanDown
  have hBridge8 : (q11EdgeS003G009082P03AtanDown ^ 2) = N3.frac (15445535441526860610721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P03AtanDown ^ 2)) = N3.frac (-15445535441526860610721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15445535441526860610721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-15445535441526860610721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G009082P03AtanDown ^ 2)) * q11EdgeS003G009082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G009082P03AtanDown ^ 2)) * q11EdgeS003G009082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G009082P03AtanDown ^ 2)) * q11EdgeS003G009082P03AtanH6)) = q11EdgeS003G009082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082P03AtanDown ^ 2) 5 0 q11EdgeS003G009082P03AtanH6 q11EdgeS003G009082P03AtanH5 q11EdgeS003G009082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_150d559e96daaf12 : q11EdgeS003G009082P03AtanH4 = N3.frac (1196288563344289016024677) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G009082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P03AtanH4_exact : hsum (-q11EdgeS003G009082P03AtanDown ^ 2) 4 2 = q11EdgeS003G009082P03AtanH4 := by
  have hBridge1 : q11EdgeS003G009082P03AtanDown = N3.frac (-124280068561) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-124280068561 : Int) * (-124280068561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15445535441526860610721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G009082P03AtanDown * q11EdgeS003G009082P03AtanDown) = N3.frac (15445535441526860610721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P03AtanDown ^ 2) = (q11EdgeS003G009082P03AtanDown * q11EdgeS003G009082P03AtanDown) := pow_two q11EdgeS003G009082P03AtanDown
  have hBridge8 : (q11EdgeS003G009082P03AtanDown ^ 2) = N3.frac (15445535441526860610721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P03AtanDown ^ 2)) = N3.frac (-15445535441526860610721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15445535441526860610721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P03AtanH4 = N3.frac (1196288563344289016024677) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_150d559e96daaf12
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-15445535441526860610721 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-1404139585593350964611 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G009082P03AtanDown ^ 2)) * q11EdgeS003G009082P03AtanH5) = N3.frac (-1404139585593350964611) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-1404139585593350964611 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1196288563344289016024677 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G009082P03AtanDown ^ 2)) * q11EdgeS003G009082P03AtanH5)) = N3.frac (1196288563344289016024677) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1196288563344289016024677 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1196288563344289016024677 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G009082P03AtanDown ^ 2)) * q11EdgeS003G009082P03AtanH5)) = q11EdgeS003G009082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082P03AtanDown ^ 2) 4 1 q11EdgeS003G009082P03AtanH5 q11EdgeS003G009082P03AtanH4 q11EdgeS003G009082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f20cd4f073cf2d7a : q11EdgeS003G009082P03AtanH3 = N3.frac (13024173514154133996197895497071812223544605551965) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G009082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P03AtanH3_exact : hsum (-q11EdgeS003G009082P03AtanDown ^ 2) 3 3 = q11EdgeS003G009082P03AtanH3 := by
  have hBridge1 : q11EdgeS003G009082P03AtanDown = N3.frac (-124280068561) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-124280068561 : Int) * (-124280068561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15445535441526860610721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G009082P03AtanDown * q11EdgeS003G009082P03AtanDown) = N3.frac (15445535441526860610721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P03AtanDown ^ 2) = (q11EdgeS003G009082P03AtanDown * q11EdgeS003G009082P03AtanDown) := pow_two q11EdgeS003G009082P03AtanDown
  have hBridge8 : (q11EdgeS003G009082P03AtanDown ^ 2) = N3.frac (15445535441526860610721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P03AtanDown ^ 2)) = N3.frac (-15445535441526860610721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15445535441526860610721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P03AtanH3 = N3.frac (13024173514154133996197895497071812223544605551965) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f20cd4f073cf2d7a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082P03AtanH4 = N3.frac (1196288563344289016024677) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_150d559e96daaf12
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-15445535441526860610721 : Int) * (1196288563344289016024677 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-18477317403427466805038285339247850479826762117 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082P03AtanDown ^ 2)) * q11EdgeS003G009082P03AtanH4) = N3.frac (-18477317403427466805038285339247850479826762117) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-18477317403427466805038285339247850479826762117 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13024173514154133996197895497071812223544605551965 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G009082P03AtanDown ^ 2)) * q11EdgeS003G009082P03AtanH4)) = N3.frac (13024173514154133996197895497071812223544605551965) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13024173514154133996197895497071812223544605551965 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13024173514154133996197895497071812223544605551965 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G009082P03AtanDown ^ 2)) * q11EdgeS003G009082P03AtanH4)) = q11EdgeS003G009082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082P03AtanDown ^ 2) 3 2 q11EdgeS003G009082P03AtanH4 q11EdgeS003G009082P03AtanH3 q11EdgeS003G009082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_282d1b0858b314e6 : q11EdgeS003G009082P03AtanH2 = N3.frac (110305538412990897184814037177180863102459398450401335768920899045426962063) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G009082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P03AtanH2_exact : hsum (-q11EdgeS003G009082P03AtanDown ^ 2) 2 4 = q11EdgeS003G009082P03AtanH2 := by
  have hBridge1 : q11EdgeS003G009082P03AtanDown = N3.frac (-124280068561) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-124280068561 : Int) * (-124280068561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15445535441526860610721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G009082P03AtanDown * q11EdgeS003G009082P03AtanDown) = N3.frac (15445535441526860610721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P03AtanDown ^ 2) = (q11EdgeS003G009082P03AtanDown * q11EdgeS003G009082P03AtanDown) := pow_two q11EdgeS003G009082P03AtanDown
  have hBridge8 : (q11EdgeS003G009082P03AtanDown ^ 2) = N3.frac (15445535441526860610721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P03AtanDown ^ 2)) = N3.frac (-15445535441526860610721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15445535441526860610721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P03AtanH2 = N3.frac (110305538412990897184814037177180863102459398450401335768920899045426962063) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_282d1b0858b314e6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082P03AtanH3 = N3.frac (13024173514154133996197895497071812223544605551965) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f20cd4f073cf2d7a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-15445535441526860610721 : Int) * (13024173514154133996197895497071812223544605551965 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-201165333609463115786741073924600678934417410552531718548058327201616765 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082P03AtanDown ^ 2)) * q11EdgeS003G009082P03AtanH3) = N3.frac (-201165333609463115786741073924600678934417410552531718548058327201616765) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-201165333609463115786741073924600678934417410552531718548058327201616765 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (110305538412990897184814037177180863102459398450401335768920899045426962063 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G009082P03AtanDown ^ 2)) * q11EdgeS003G009082P03AtanH3)) = N3.frac (110305538412990897184814037177180863102459398450401335768920899045426962063) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (110305538412990897184814037177180863102459398450401335768920899045426962063 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (110305538412990897184814037177180863102459398450401335768920899045426962063 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G009082P03AtanDown ^ 2)) * q11EdgeS003G009082P03AtanH3)) = q11EdgeS003G009082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082P03AtanDown ^ 2) 2 3 q11EdgeS003G009082P03AtanH3 q11EdgeS003G009082P03AtanH2 q11EdgeS003G009082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e8d9210676283c0a : q11EdgeS003G009082P03AtanH1 = N3.frac (222574910668741005210864669700377528572533985886000090878682075360010578148444014742473307250263057) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G009082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P03AtanH1_exact : hsum (-q11EdgeS003G009082P03AtanDown ^ 2) 1 5 = q11EdgeS003G009082P03AtanH1 := by
  have hBridge1 : q11EdgeS003G009082P03AtanDown = N3.frac (-124280068561) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-124280068561 : Int) * (-124280068561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15445535441526860610721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G009082P03AtanDown * q11EdgeS003G009082P03AtanDown) = N3.frac (15445535441526860610721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P03AtanDown ^ 2) = (q11EdgeS003G009082P03AtanDown * q11EdgeS003G009082P03AtanDown) := pow_two q11EdgeS003G009082P03AtanDown
  have hBridge8 : (q11EdgeS003G009082P03AtanDown ^ 2) = N3.frac (15445535441526860610721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P03AtanDown ^ 2)) = N3.frac (-15445535441526860610721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15445535441526860610721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P03AtanH1 = N3.frac (222574910668741005210864669700377528572533985886000090878682075360010578148444014742473307250263057) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e8d9210676283c0a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082P03AtanH2 = N3.frac (110305538412990897184814037177180863102459398450401335768920899045426962063) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_282d1b0858b314e6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-15445535441526860610721 : Int) * (110305538412990897184814037177180863102459398450401335768920899045426962063 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-1703728102954553440612609447425443460749988961448449965757293461322493058523243009937711878077423 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082P03AtanDown ^ 2)) * q11EdgeS003G009082P03AtanH2) = N3.frac (-1703728102954553440612609447425443460749988961448449965757293461322493058523243009937711878077423) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-1703728102954553440612609447425443460749988961448449965757293461322493058523243009937711878077423 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (222574910668741005210864669700377528572533985886000090878682075360010578148444014742473307250263057 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G009082P03AtanDown ^ 2)) * q11EdgeS003G009082P03AtanH2)) = N3.frac (222574910668741005210864669700377528572533985886000090878682075360010578148444014742473307250263057) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (222574910668741005210864669700377528572533985886000090878682075360010578148444014742473307250263057 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (222574910668741005210864669700377528572533985886000090878682075360010578148444014742473307250263057 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G009082P03AtanDown ^ 2)) * q11EdgeS003G009082P03AtanH2)) = q11EdgeS003G009082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082P03AtanDown ^ 2) 1 4 q11EdgeS003G009082P03AtanH2 q11EdgeS003G009082P03AtanH1 q11EdgeS003G009082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_23d2f15df6bdb33e : q11EdgeS003G009082P03AtanH0 = N3.frac (809970922926247491581414058342307228841947438074238208469111366081795320776634513200484778817109899984647081763016535979343) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G009082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P03AtanH0_exact : hsum (-q11EdgeS003G009082P03AtanDown ^ 2) 0 6 = q11EdgeS003G009082P03AtanH0 := by
  have hBridge1 : q11EdgeS003G009082P03AtanDown = N3.frac (-124280068561) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-124280068561 : Int) * (-124280068561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15445535441526860610721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G009082P03AtanDown * q11EdgeS003G009082P03AtanDown) = N3.frac (15445535441526860610721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G009082P03AtanDown ^ 2) = (q11EdgeS003G009082P03AtanDown * q11EdgeS003G009082P03AtanDown) := pow_two q11EdgeS003G009082P03AtanDown
  have hBridge8 : (q11EdgeS003G009082P03AtanDown ^ 2) = N3.frac (15445535441526860610721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G009082P03AtanDown ^ 2)) = N3.frac (-15445535441526860610721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15445535441526860610721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G009082P03AtanH0 = N3.frac (809970922926247491581414058342307228841947438074238208469111366081795320776634513200484778817109899984647081763016535979343) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_23d2f15df6bdb33e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G009082P03AtanH1 = N3.frac (222574910668741005210864669700377528572533985886000090878682075360010578148444014742473307250263057) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e8d9210676283c0a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-15445535441526860610721 : Int) * (222574910668741005210864669700377528572533985886000090878682075360010578148444014742473307250263057 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-3437788671128714160200480838641511571909886666967198072546331228508680158670463107853507466133516917662417408398924434097 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G009082P03AtanDown ^ 2)) * q11EdgeS003G009082P03AtanH1) = N3.frac (-3437788671128714160200480838641511571909886666967198072546331228508680158670463107853507466133516917662417408398924434097) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-3437788671128714160200480838641511571909886666967198072546331228508680158670463107853507466133516917662417408398924434097 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (809970922926247491581414058342307228841947438074238208469111366081795320776634513200484778817109899984647081763016535979343 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G009082P03AtanDown ^ 2)) * q11EdgeS003G009082P03AtanH1)) = N3.frac (809970922926247491581414058342307228841947438074238208469111366081795320776634513200484778817109899984647081763016535979343) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (809970922926247491581414058342307228841947438074238208469111366081795320776634513200484778817109899984647081763016535979343 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (809970922926247491581414058342307228841947438074238208469111366081795320776634513200484778817109899984647081763016535979343 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G009082P03AtanDown ^ 2)) * q11EdgeS003G009082P03AtanH1)) = q11EdgeS003G009082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G009082P03AtanDown ^ 2) 0 5 q11EdgeS003G009082P03AtanH1 q11EdgeS003G009082P03AtanH0 q11EdgeS003G009082P03AtanH1_exact hBridge33
theorem q11EdgeS003G009082P03AtanP0_exact : (q11EdgeS003G009082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G009082P03AtanP0 := by
  have hBridge1 : q11EdgeS003G009082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G009082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_dcdc9e9648e10cfc : q11EdgeS003G009082P03AtanP1 = N3.frac (15445535441526860610721) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G009082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P03AtanP1_exact : (q11EdgeS003G009082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G009082P03AtanP1 := by
  have hBridge1 : q11EdgeS003G009082P03AtanP1 = N3.frac (15445535441526860610721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dcdc9e9648e10cfc
  have hBridge2 : q11EdgeS003G009082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G009082P03AtanDown = N3.frac (-124280068561) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-124280068561 : Int) * (-124280068561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15445535441526860610721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G009082P03AtanDown * q11EdgeS003G009082P03AtanDown) = N3.frac (15445535441526860610721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P03AtanDown ^ 2) = (q11EdgeS003G009082P03AtanDown * q11EdgeS003G009082P03AtanDown) := pow_two q11EdgeS003G009082P03AtanDown
  have hBridge10 : (q11EdgeS003G009082P03AtanDown ^ 2) = N3.frac (15445535441526860610721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15445535441526860610721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15445535441526860610721 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P03AtanP0 * (q11EdgeS003G009082P03AtanDown ^ 2)) = N3.frac (15445535441526860610721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15445535441526860610721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (15445535441526860610721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082P03AtanP0 * (q11EdgeS003G009082P03AtanDown ^ 2)) = q11EdgeS003G009082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P03AtanDown ^ 2) 0 q11EdgeS003G009082P03AtanP0 q11EdgeS003G009082P03AtanP1 q11EdgeS003G009082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fd4cbf0e8b552728 : q11EdgeS003G009082P03AtanP2 = N3.frac (238564565075462352951993802229051305100139841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G009082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P03AtanP2_exact : (q11EdgeS003G009082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G009082P03AtanP2 := by
  have hBridge1 : q11EdgeS003G009082P03AtanP2 = N3.frac (238564565075462352951993802229051305100139841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fd4cbf0e8b552728
  have hBridge2 : q11EdgeS003G009082P03AtanP1 = N3.frac (15445535441526860610721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dcdc9e9648e10cfc
  have hBridge3 : q11EdgeS003G009082P03AtanDown = N3.frac (-124280068561) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-124280068561 : Int) * (-124280068561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15445535441526860610721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G009082P03AtanDown * q11EdgeS003G009082P03AtanDown) = N3.frac (15445535441526860610721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P03AtanDown ^ 2) = (q11EdgeS003G009082P03AtanDown * q11EdgeS003G009082P03AtanDown) := pow_two q11EdgeS003G009082P03AtanDown
  have hBridge10 : (q11EdgeS003G009082P03AtanDown ^ 2) = N3.frac (15445535441526860610721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15445535441526860610721 : Int) * (15445535441526860610721 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (238564565075462352951993802229051305100139841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P03AtanP1 * (q11EdgeS003G009082P03AtanDown ^ 2)) = N3.frac (238564565075462352951993802229051305100139841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (238564565075462352951993802229051305100139841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (238564565075462352951993802229051305100139841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082P03AtanP1 * (q11EdgeS003G009082P03AtanDown ^ 2)) = q11EdgeS003G009082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P03AtanDown ^ 2) 1 q11EdgeS003G009082P03AtanP1 q11EdgeS003G009082P03AtanP2 q11EdgeS003G009082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2f938d3541251cf4 : q11EdgeS003G009082P03AtanP3 = N3.frac (3684757444965494884433319086668887844568518829955106659691763835361) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G009082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P03AtanP3_exact : (q11EdgeS003G009082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G009082P03AtanP3 := by
  have hBridge1 : q11EdgeS003G009082P03AtanP3 = N3.frac (3684757444965494884433319086668887844568518829955106659691763835361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2f938d3541251cf4
  have hBridge2 : q11EdgeS003G009082P03AtanP2 = N3.frac (238564565075462352951993802229051305100139841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fd4cbf0e8b552728
  have hBridge3 : q11EdgeS003G009082P03AtanDown = N3.frac (-124280068561) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-124280068561 : Int) * (-124280068561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15445535441526860610721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G009082P03AtanDown * q11EdgeS003G009082P03AtanDown) = N3.frac (15445535441526860610721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P03AtanDown ^ 2) = (q11EdgeS003G009082P03AtanDown * q11EdgeS003G009082P03AtanDown) := pow_two q11EdgeS003G009082P03AtanDown
  have hBridge10 : (q11EdgeS003G009082P03AtanDown ^ 2) = N3.frac (15445535441526860610721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (238564565075462352951993802229051305100139841 : Int) * (15445535441526860610721 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3684757444965494884433319086668887844568518829955106659691763835361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P03AtanP2 * (q11EdgeS003G009082P03AtanDown ^ 2)) = N3.frac (3684757444965494884433319086668887844568518829955106659691763835361) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3684757444965494884433319086668887844568518829955106659691763835361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3684757444965494884433319086668887844568518829955106659691763835361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082P03AtanP2 * (q11EdgeS003G009082P03AtanDown ^ 2)) = q11EdgeS003G009082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P03AtanDown ^ 2) 2 q11EdgeS003G009082P03AtanP2 q11EdgeS003G009082P03AtanP3 q11EdgeS003G009082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_21c4106b26642593 : q11EdgeS003G009082P03AtanP4 = N3.frac (56913051709644511817432301335990597645340593120246675504684800298608311537112997755505281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G009082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P03AtanP4_exact : (q11EdgeS003G009082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G009082P03AtanP4 := by
  have hBridge1 : q11EdgeS003G009082P03AtanP4 = N3.frac (56913051709644511817432301335990597645340593120246675504684800298608311537112997755505281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_21c4106b26642593
  have hBridge2 : q11EdgeS003G009082P03AtanP3 = N3.frac (3684757444965494884433319086668887844568518829955106659691763835361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2f938d3541251cf4
  have hBridge3 : q11EdgeS003G009082P03AtanDown = N3.frac (-124280068561) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-124280068561 : Int) * (-124280068561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15445535441526860610721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G009082P03AtanDown * q11EdgeS003G009082P03AtanDown) = N3.frac (15445535441526860610721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P03AtanDown ^ 2) = (q11EdgeS003G009082P03AtanDown * q11EdgeS003G009082P03AtanDown) := pow_two q11EdgeS003G009082P03AtanDown
  have hBridge10 : (q11EdgeS003G009082P03AtanDown ^ 2) = N3.frac (15445535441526860610721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3684757444965494884433319086668887844568518829955106659691763835361 : Int) * (15445535441526860610721 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (56913051709644511817432301335990597645340593120246675504684800298608311537112997755505281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P03AtanP3 * (q11EdgeS003G009082P03AtanDown ^ 2)) = N3.frac (56913051709644511817432301335990597645340593120246675504684800298608311537112997755505281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56913051709644511817432301335990597645340593120246675504684800298608311537112997755505281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (56913051709644511817432301335990597645340593120246675504684800298608311537112997755505281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082P03AtanP3 * (q11EdgeS003G009082P03AtanDown ^ 2)) = q11EdgeS003G009082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P03AtanDown ^ 2) 3 q11EdgeS003G009082P03AtanP3 q11EdgeS003G009082P03AtanP4 q11EdgeS003G009082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e5d13f860c209952 : q11EdgeS003G009082P03AtanP5 = N3.frac (879052557266765193969033092565172708709831790047668730621421178992730203605578691837220254802816535587600717601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G009082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P03AtanP5_exact : (q11EdgeS003G009082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G009082P03AtanP5 := by
  have hBridge1 : q11EdgeS003G009082P03AtanP5 = N3.frac (879052557266765193969033092565172708709831790047668730621421178992730203605578691837220254802816535587600717601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e5d13f860c209952
  have hBridge2 : q11EdgeS003G009082P03AtanP4 = N3.frac (56913051709644511817432301335990597645340593120246675504684800298608311537112997755505281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_21c4106b26642593
  have hBridge3 : q11EdgeS003G009082P03AtanDown = N3.frac (-124280068561) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-124280068561 : Int) * (-124280068561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15445535441526860610721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G009082P03AtanDown * q11EdgeS003G009082P03AtanDown) = N3.frac (15445535441526860610721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P03AtanDown ^ 2) = (q11EdgeS003G009082P03AtanDown * q11EdgeS003G009082P03AtanDown) := pow_two q11EdgeS003G009082P03AtanDown
  have hBridge10 : (q11EdgeS003G009082P03AtanDown ^ 2) = N3.frac (15445535441526860610721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (56913051709644511817432301335990597645340593120246675504684800298608311537112997755505281 : Int) * (15445535441526860610721 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (879052557266765193969033092565172708709831790047668730621421178992730203605578691837220254802816535587600717601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P03AtanP4 * (q11EdgeS003G009082P03AtanDown ^ 2)) = N3.frac (879052557266765193969033092565172708709831790047668730621421178992730203605578691837220254802816535587600717601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (879052557266765193969033092565172708709831790047668730621421178992730203605578691837220254802816535587600717601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (879052557266765193969033092565172708709831790047668730621421178992730203605578691837220254802816535587600717601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082P03AtanP4 * (q11EdgeS003G009082P03AtanDown ^ 2)) = q11EdgeS003G009082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P03AtanDown ^ 2) 4 q11EdgeS003G009082P03AtanP4 q11EdgeS003G009082P03AtanP5 q11EdgeS003G009082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_70205e327b8efdc2 : q11EdgeS003G009082P03AtanP6 = N3.frac (13577437428228642062051364824327839475774422516135442271122338171037715837350185360777020714263935388003527797233878741711360714000321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G009082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P03AtanP6_exact : (q11EdgeS003G009082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G009082P03AtanP6 := by
  have hBridge1 : q11EdgeS003G009082P03AtanP6 = N3.frac (13577437428228642062051364824327839475774422516135442271122338171037715837350185360777020714263935388003527797233878741711360714000321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_70205e327b8efdc2
  have hBridge2 : q11EdgeS003G009082P03AtanP5 = N3.frac (879052557266765193969033092565172708709831790047668730621421178992730203605578691837220254802816535587600717601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e5d13f860c209952
  have hBridge3 : q11EdgeS003G009082P03AtanDown = N3.frac (-124280068561) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-124280068561 : Int) * (-124280068561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15445535441526860610721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G009082P03AtanDown * q11EdgeS003G009082P03AtanDown) = N3.frac (15445535441526860610721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G009082P03AtanDown ^ 2) = (q11EdgeS003G009082P03AtanDown * q11EdgeS003G009082P03AtanDown) := pow_two q11EdgeS003G009082P03AtanDown
  have hBridge10 : (q11EdgeS003G009082P03AtanDown ^ 2) = N3.frac (15445535441526860610721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (879052557266765193969033092565172708709831790047668730621421178992730203605578691837220254802816535587600717601 : Int) * (15445535441526860610721 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (13577437428228642062051364824327839475774422516135442271122338171037715837350185360777020714263935388003527797233878741711360714000321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G009082P03AtanP5 * (q11EdgeS003G009082P03AtanDown ^ 2)) = N3.frac (13577437428228642062051364824327839475774422516135442271122338171037715837350185360777020714263935388003527797233878741711360714000321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13577437428228642062051364824327839475774422516135442271122338171037715837350185360777020714263935388003527797233878741711360714000321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (13577437428228642062051364824327839475774422516135442271122338171037715837350185360777020714263935388003527797233878741711360714000321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G009082P03AtanP5 * (q11EdgeS003G009082P03AtanDown ^ 2)) = q11EdgeS003G009082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G009082P03AtanDown ^ 2) 5 q11EdgeS003G009082P03AtanP5 q11EdgeS003G009082P03AtanP6 q11EdgeS003G009082P03AtanP5_exact hBridge19
def q11EdgeS003G009082P03AtanSeries : QI := ⟨((-1582027097805710188626260653626259190973321316634587872144228256559964438965004656051703182705129196446028897708187819723203269169177985476689031433342735487339 : Rat) / (4095 * 2 ^ 520)), ((-1582027097791863563254405011252830476934215515417749506806823637913839391920200186139903131057178384161584613465465754320184548722032861574676951966946192125589 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS003G009082P03AtanShifted : QI := ⟨((177508634024806661300925499057827514360354592316931139004072575486781187222712951070174360878020922372743522420174102783064646885798854065778489089694698481984144919171250309 : Rat) / (390529632568359375 * 2 ^ 520)), ((177508634026127178402210192660548114566916318409181645458742809804580934946890769156528125505855644302092102396373321705264921242859595301098970772210356194745307738638043003 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS003G009082P03AtanPositive : QI := ⟨((1928070727652099815231696046236306290608486664675538950712873765347475169978991199262436051557770478560333063603431505059301371071661504281365008498572820545571503146102503557 : Rat) / (390529632568359375 * 2 ^ 520)), ((1928070727653420332339683007108694241293900396672043966431707574254548092859636056424966650133743771640805139093668012743268085914473424762076862513866178600609356125808543611 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS003G009082P03AtanValue : QI := ⟨((1581506749083 : Rat) / 1099511627776), ((1581506749085 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6a8b5022160bf044 : q11EdgeS003G009082P03AtanSeries.lo = N3.frac (-1582027097805710188626260653626259190973321316634587872144228256559964438965004656051703182705129196446028897708187819723203269169177985476689031433342735487339) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G009082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_969505930e459f88 : q11EdgeS003G009082P03AtanSeries.hi = N3.frac (-1582027097791863563254405011252830476934215515417749506806823637913839391920200186139903131057178384161584613465465754320184548722032861574676951966946192125589) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G009082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P03AtanSeries_exact : atser q11EdgeS003G009082P03AtanRatio = q11EdgeS003G009082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G009082P03AtanRatio q11EdgeS003G009082P03AtanDown q11EdgeS003G009082P03AtanUp q11EdgeS003G009082P03AtanH0 q11EdgeS003G009082P03AtanP6 q11EdgeS003G009082P03AtanSeries
    q11EdgeS003G009082P03AtanDown_exact q11EdgeS003G009082P03AtanUp_exact q11EdgeS003G009082P03AtanH0_exact q11EdgeS003G009082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P03AtanDown = N3.frac (-124280068561) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G009082P03AtanUp = N3.frac (-7767504285) (68719476736) := rfl
  have hBridge6 : q11EdgeS003G009082P03AtanH0 = N3.frac (809970922926247491581414058342307228841947438074238208469111366081795320776634513200484778817109899984647081763016535979343) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_23d2f15df6bdb33e
  have hBridge7 : q11EdgeS003G009082P03AtanP6 = N3.frac (13577437428228642062051364824327839475774422516135442271122338171037715837350185360777020714263935388003527797233878741711360714000321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_70205e327b8efdc2
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-124280068561 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 124280068560 rfl
  have hBridge11 : q11EdgeS003G009082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (-124280068561 : Int) * (809970922926247491581414058342307228841947438074238208469111366081795320776634513200484778817109899984647081763016535979343 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (-100663241833690485000192409484111196407403144236624626356386971427389892400089125067395107849827338849963792168896267845689471319735423 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G009082P03AtanDown * q11EdgeS003G009082P03AtanH0) = N3.frac (-100663241833690485000192409484111196407403144236624626356386971427389892400089125067395107849827338849963792168896267845689471319735423) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G009082P03AtanDown) = N3.frac (124280068561) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-124280068561) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (124280068561 : Int) * (13577437428228642062051364824327839475774422516135442271122338171037715837350185360777020714263935388003527797233878741711360714000321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1687404854462943152255672036671087610790247528875494894217141738315194668782716561203426654602039080670752571550095756171848320008561806456008081 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G009082P03AtanDown) * q11EdgeS003G009082P03AtanP6) = N3.frac (1687404854462943152255672036671087610790247528875494894217141738315194668782716561203426654602039080670752571550095756171848320008561806456008081) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1687404854462943152255672036671087610790247528875494894217141738315194668782716561203426654602039080670752571550095756171848320008561806456008081 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1687404854462943152255672036671087610790247528875494894217141738315194668782716561203426654602039080670752571550095756171848320008561806456008081 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G009082P03AtanDown) * q11EdgeS003G009082P03AtanP6) / (13 : Rat)) = N3.frac (1687404854462943152255672036671087610790247528875494894217141738315194668782716561203426654602039080670752571550095756171848320008561806456008081) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt33 : ((-100663241833690485000192409484111196407403144236624626356386971427389892400089125067395107849827338849963792168896267845689471319735423 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1687404854462943152255672036671087610790247528875494894217141738315194668782716561203426654602039080670752571550095756171848320008561806456008081 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-1582027097805710188626260653626259190973321316634587872144228256559964438965004656051703182705129196446028897708187819723203269169177985476689031433342735487339 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G009082P03AtanDown * q11EdgeS003G009082P03AtanH0) - (((-q11EdgeS003G009082P03AtanDown) * q11EdgeS003G009082P03AtanP6) / (13 : Rat))) = N3.frac (-1582027097805710188626260653626259190973321316634587872144228256559964438965004656051703182705129196446028897708187819723203269169177985476689031433342735487339) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt38 : ((-100663241833690485000192409484111196407403144236624626356386971427389892400089125067395107849827338849963792168896267845689471319735423 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1687404854462943152255672036671087610790247528875494894217141738315194668782716561203426654602039080670752571550095756171848320008561806456008081 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-1582027097804647123567948999440338117590218531439790016201036694776607639669866083410370071271571037653629613087365245603126708842789721035083637495275450396309 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G009082P03AtanDown * q11EdgeS003G009082P03AtanH0) + (((-q11EdgeS003G009082P03AtanDown) * q11EdgeS003G009082P03AtanP6) / (13 : Rat))) = N3.frac (-1582027097804647123567948999440338117590218531439790016201036694776607639669866083410370071271571037653629613087365245603126708842789721035083637495275450396309) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-7767504285 : Int) * 1099511627776 - (-124280068561 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G009082P03AtanUp - q11EdgeS003G009082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt48 : ((-1582027097804647123567948999440338117590218531439790016201036694776607639669866083410370071271571037653629613087365245603126708842789721035083637495275450396309 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-1582027097791863563254405011252830476934215515417749506806823637913839391920200186139903131057178384161584613465465754320184548722032861574676951966946192125589 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G009082P03AtanDown * q11EdgeS003G009082P03AtanH0) + (((-q11EdgeS003G009082P03AtanDown) * q11EdgeS003G009082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G009082P03AtanUp - q11EdgeS003G009082P03AtanDown)) = N3.frac (-1582027097791863563254405011252830476934215515417749506806823637913839391920200186139903131057178384161584613465465754320184548722032861574676951966946192125589) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G009082P03AtanSeries.lo = N3.frac (-1582027097805710188626260653626259190973321316634587872144228256559964438965004656051703182705129196446028897708187819723203269169177985476689031433342735487339) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6a8b5022160bf044
  have hBridge53 : q11EdgeS003G009082P03AtanSeries.hi = N3.frac (-1582027097791863563254405011252830476934215515417749506806823637913839391920200186139903131057178384161584613465465754320184548722032861574676951966946192125589) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_969505930e459f88
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt56 : (-1582027097805710188626260653626259190973321316634587872144228256559964438965004656051703182705129196446028897708187819723203269169177985476689031433342735487339 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (-1582027097805710188626260653626259190973321316634587872144228256559964438965004656051703182705129196446028897708187819723203269169177985476689031433342735487339 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G009082P03AtanDown * q11EdgeS003G009082P03AtanH0) - (((-q11EdgeS003G009082P03AtanDown) * q11EdgeS003G009082P03AtanP6) / (13 : Rat))) = q11EdgeS003G009082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt60 : (-1582027097791863563254405011252830476934215515417749506806823637913839391920200186139903131057178384161584613465465754320184548722032861574676951966946192125589 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (-1582027097791863563254405011252830476934215515417749506806823637913839391920200186139903131057178384161584613465465754320184548722032861574676951966946192125589 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G009082P03AtanDown * q11EdgeS003G009082P03AtanH0) + (((-q11EdgeS003G009082P03AtanDown) * q11EdgeS003G009082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G009082P03AtanUp - q11EdgeS003G009082P03AtanDown)) = q11EdgeS003G009082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_7d266155d018d358 : q11EdgeS003G009082P03AtanShifted.lo = N3.frac (177508634024806661300925499057827514360354592316931139004072575486781187222712951070174360878020922372743522420174102783064646885798854065778489089694698481984144919171250309) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G009082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_16080ca8f3ac9e60 : q11EdgeS003G009082P03AtanShifted.hi = N3.frac (177508634026127178402210192660548114566916318409181645458742809804580934946890769156528125505855644302092102396373321705264921242859595301098970772210356194745307738638043003) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G009082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P03AtanShifted_exact : atanS q11EdgeS003G009082P03AtanReduced = q11EdgeS003G009082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G009082P03AtanReduced q11EdgeS003G009082P03AtanRatio q11EdgeS003G009082P03AtanIndex q11EdgeS003G009082P03AtanSeries q11EdgeS003G009082P03AtanShifted
    q11EdgeS003G009082P03AtanIndex_exact q11EdgeS003G009082P03AtanRatio_exact q11EdgeS003G009082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G009082P03AtanSeries.lo = N3.frac (-1582027097805710188626260653626259190973321316634587872144228256559964438965004656051703182705129196446028897708187819723203269169177985476689031433342735487339) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6a8b5022160bf044
  have hBridge9 : q11EdgeS003G009082P03AtanSeries.hi = N3.frac (-1582027097791863563254405011252830476934215515417749506806823637913839391920200186139903131057178384161584613465465754320184548722032861574676951966946192125589) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_969505930e459f88
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((244978663126864154172 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (-1582027097805710188626260653626259190973321316634587872144228256559964438965004656051703182705129196446028897708187819723203269169177985476689031433342735487339 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (177508634024806661300925499057827514360354592316931139004072575486781187222712951070174360878020922372743522420174102783064646885798854065778489089694698481984144919171250309 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G009082P03AtanSeries.lo) = N3.frac (177508634024806661300925499057827514360354592316931139004072575486781187222712951070174360878020922372743522420174102783064646885798854065778489089694698481984144919171250309) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((244978663126864154174 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (-1582027097791863563254405011252830476934215515417749506806823637913839391920200186139903131057178384161584613465465754320184548722032861574676951966946192125589 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (177508634026127178402210192660548114566916318409181645458742809804580934946890769156528125505855644302092102396373321705264921242859595301098970772210356194745307738638043003 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G009082P03AtanSeries.hi) = N3.frac (177508634026127178402210192660548114566916318409181645458742809804580934946890769156528125505855644302092102396373321705264921242859595301098970772210356194745307738638043003) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G009082P03AtanShifted.lo = N3.frac (177508634024806661300925499057827514360354592316931139004072575486781187222712951070174360878020922372743522420174102783064646885798854065778489089694698481984144919171250309) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d266155d018d358
  have hBridge21 : q11EdgeS003G009082P03AtanShifted.hi = N3.frac (177508634026127178402210192660548114566916318409181645458742809804580934946890769156528125505855644302092102396373321705264921242859595301098970772210356194745307738638043003) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_16080ca8f3ac9e60
  have hInt22 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (177508634024806661300925499057827514360354592316931139004072575486781187222712951070174360878020922372743522420174102783064646885798854065778489089694698481984144919171250309 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (177508634024806661300925499057827514360354592316931139004072575486781187222712951070174360878020922372743522420174102783064646885798854065778489089694698481984144919171250309 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G009082P03AtanSeries.lo) = q11EdgeS003G009082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (177508634026127178402210192660548114566916318409181645458742809804580934946890769156528125505855644302092102396373321705264921242859595301098970772210356194745307738638043003 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (177508634026127178402210192660548114566916318409181645458742809804580934946890769156528125505855644302092102396373321705264921242859595301098970772210356194745307738638043003 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G009082P03AtanSeries.hi) = q11EdgeS003G009082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G009082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_901c272128bf1adc : q11EdgeS003G009082P03AtanPositive.lo = N3.frac (1928070727652099815231696046236306290608486664675538950712873765347475169978991199262436051557770478560333063603431505059301371071661504281365008498572820545571503146102503557) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G009082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6e30ef437ee5f61f : q11EdgeS003G009082P03AtanPositive.hi = N3.frac (1928070727653420332339683007108694241293900396672043966431707574254548092859636056424966650133743771640805139093668012743268085914473424762076862513866178600609356125808543611) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G009082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G009082P03AtanPositive_exact : atanP q11EdgeS003G009082P03AtanMagnitude = q11EdgeS003G009082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G009082P03AtanMagnitude q11EdgeS003G009082P03AtanReduced q11EdgeS003G009082P03AtanShifted q11EdgeS003G009082P03AtanPositive
    q11EdgeS003G009082P03AtanReduced_exact q11EdgeS003G009082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P03AtanMagnitude = N3.frac (2216441888662148730999) (295238613537500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (295238613537500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 295238613537499999999 rfl
  have hInt7 : (1 : Int) * 295238613537500000000 < (2216441888662148730999 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1921203275124648730998 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G009082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G009082P03AtanShifted.lo = N3.frac (177508634024806661300925499057827514360354592316931139004072575486781187222712951070174360878020922372743522420174102783064646885798854065778489089694698481984144919171250309) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d266155d018d358
  have hBridge24 : q11EdgeS003G009082P03AtanShifted.hi = N3.frac (177508634026127178402210192660548114566916318409181645458742809804580934946890769156528125505855644302092102396373321705264921242859595301098970772210356194745307738638043003) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_16080ca8f3ac9e60
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt32 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt33 : ((157079632679489661923 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) - (177508634026127178402210192660548114566916318409181645458742809804580934946890769156528125505855644302092102396373321705264921242859595301098970772210356194745307738638043003 : Int) * 100000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (1928070727652099815231696046236306290608486664675538950712873765347475169978991199262436051557770478560333063603431505059301371071661504281365008498572820545571503146102503557 : Int) * 100000000000000000000 * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G009082P03AtanShifted.hi) = N3.frac (1928070727652099815231696046236306290608486664675538950712873765347475169978991199262436051557770478560333063603431505059301371071661504281365008498572820545571503146102503557) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) - (177508634024806661300925499057827514360354592316931139004072575486781187222712951070174360878020922372743522420174102783064646885798854065778489089694698481984144919171250309 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (1928070727653420332339683007108694241293900396672043966431707574254548092859636056424966650133743771640805139093668012743268085914473424762076862513866178600609356125808543611 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G009082P03AtanShifted.lo) = N3.frac (1928070727653420332339683007108694241293900396672043966431707574254548092859636056424966650133743771640805139093668012743268085914473424762076862513866178600609356125808543611) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G009082P03AtanPositive.lo = N3.frac (1928070727652099815231696046236306290608486664675538950712873765347475169978991199262436051557770478560333063603431505059301371071661504281365008498572820545571503146102503557) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_901c272128bf1adc
  have hBridge46 : q11EdgeS003G009082P03AtanPositive.hi = N3.frac (1928070727653420332339683007108694241293900396672043966431707574254548092859636056424966650133743771640805139093668012743268085914473424762076862513866178600609356125808543611) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e30ef437ee5f61f
  have hInt47 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt48 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt49 : (1928070727652099815231696046236306290608486664675538950712873765347475169978991199262436051557770478560333063603431505059301371071661504281365008498572820545571503146102503557 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (1928070727652099815231696046236306290608486664675538950712873765347475169978991199262436051557770478560333063603431505059301371071661504281365008498572820545571503146102503557 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G009082P03AtanShifted.hi) = q11EdgeS003G009082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (1928070727653420332339683007108694241293900396672043966431707574254548092859636056424966650133743771640805139093668012743268085914473424762076862513866178600609356125808543611 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (1928070727653420332339683007108694241293900396672043966431707574254548092859636056424966650133743771640805139093668012743268085914473424762076862513866178600609356125808543611 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G009082P03AtanShifted.lo) = q11EdgeS003G009082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G009082P03AtanValue_exact : atanI q11EdgeS003G009082P03AtanArgument = q11EdgeS003G009082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G009082P03AtanArgument q11EdgeS003G009082P03AtanMagnitude q11EdgeS003G009082P03AtanPositive q11EdgeS003G009082P03AtanValue
    q11EdgeS003G009082P03AtanMagnitude_exact q11EdgeS003G009082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P03AtanArgument = N3.frac (2216441888662148730999) (295238613537500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (295238613537500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 295238613537499999999 rfl
  have hInt7 : (0 : Int) * 295238613537500000000 ≤ (2216441888662148730999 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2216441888662148730999 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G009082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G009082P03AtanPositive.lo = N3.frac (1928070727652099815231696046236306290608486664675538950712873765347475169978991199262436051557770478560333063603431505059301371071661504281365008498572820545571503146102503557) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_901c272128bf1adc
  have hBridge10 : q11EdgeS003G009082P03AtanPositive.hi = N3.frac (1928070727653420332339683007108694241293900396672043966431707574254548092859636056424966650133743771640805139093668012743268085914473424762076862513866178600609356125808543611) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e30ef437ee5f61f
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (1581506749083 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) ≤ (1928070727652099815231696046236306290608486664675538950712873765347475169978991199262436051557770478560333063603431505059301371071661504281365008498572820545571503146102503557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 615852342787118484330346934477409832189669484117502734578236444114205140617734966501170971155564357533339944567956310892955791131505155628588126874825636370268836105899999232 rfl
  have hInt13 : (1928070727652099815231696046236306290608486664675538950712873765347475169978991199262436051557770478560333063603431505059301371071661504281365008498572820545571503146102503557 : Int) * 1099511627776 < ((1581506749083 : Int)+1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 724601111146351611440054246373492020643045433737132296715171371121161649009979263723528131651893394819948152582279538185318675424034912826749905173023835629731163894100000767 rfl
  have hBridge14 : (rdn q11EdgeS003G009082P03AtanPositive.lo) = N3.frac (1581506749083) 1099511627776 := root129_rdn_cert (1581506749083 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1581506749085 : Int)-1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) < (1928070727653420332339683007108694241293900396672043966431707574254548092859636056424966650133743771640805139093668012743268085914473424762076862513866178600609356125808543611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 727322803762447707942442423914575346857198742226295675122705584910780214327051771952494946761075685963147606237494875238035985340128106747331808082847291383028829858494939135 rfl
  have hInt17 : (1928070727653420332339683007108694241293900396672043966431707574254548092859636056424966650133743771640805139093668012743268085914473424762076862513866178600609356125808543611 : Int) * 1099511627776 ≤ (1581506749085 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 613130650171022387827958756936326505975516175628339356170702230324586575300662458272204156046382066390140490912740973840238481215411961708006223965002180616971170141505060864 rfl
  have hBridge18 : (rup q11EdgeS003G009082P03AtanPositive.hi) = N3.frac (1581506749085) 1099511627776 := root129_rup_cert (1581506749085 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G009082P03AtanValue.lo = N3.frac (1581506749083) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G009082P03AtanValue.hi = N3.frac (1581506749085) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1581506749083 : Int) * 1099511627776 = (1581506749083 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G009082P03AtanPositive.lo) = q11EdgeS003G009082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1581506749085 : Int) * 1099511627776 = (1581506749085 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G009082P03AtanPositive.hi) = q11EdgeS003G009082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G009082P03 : EV := ⟨⟨((-229012407789 : Rat) / 549755813888), ((-229012407785 : Rat) / 549755813888)⟩, ⟨((1255580159371 : Rat) / 2199023255552), ((1255580159379 : Rat) / 2199023255552)⟩, ⟨((1581506749083 : Rat) / 1099511627776), ((1581506749085 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G009082P03AtU_exact : edge q11EdgeS003G009082P03U q11EdgeS003G009082Y = q11EdgeS003G009082P03 := by
  refine q11Edge082_exact q11EdgeS003G009082P03U q11EdgeS003G009082Y q11EdgeS003G009082P03LogArgument q11EdgeS003G009082P03AtanArgument q11EdgeS003G009082P03LogValue q11EdgeS003G009082P03AtanValue q11EdgeS003G009082P03
    q11EdgeS003G009082P03LogArgument_exact q11EdgeS003G009082P03AtanArgument_exact q11EdgeS003G009082P03LogValue_exact q11EdgeS003G009082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G009082P03U = N3.frac (2216441888662148730999) (1263297357246970161250) := rfl
  have hBridge5 : q11EdgeS003G009082Y = N3.frac (236190890830000000) (1010637885797576129) := rfl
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
  have hInt17 : 0 < (1263297357246970161250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1263297357246970161249 rfl
  have hInt18 : (0 : Int) * 1263297357246970161250 ≤ (2216441888662148730999 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2216441888662148730999 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G009082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1010637885797576129 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1010637885797576128 rfl
  have hInt22 : (0 : Int) * 1010637885797576129 ≤ (236190890830000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 236190890830000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G009082P03LogValue.lo = N3.frac (1255580159371) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G009082P03LogValue.hi = N3.frac (1255580159379) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1255580159371 : Int) * (2199023255552 : Int) = (1255580159371 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P03LogValue.lo) = N3.frac (1255580159371) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1255580159379 : Int) * (2199023255552 : Int) = (1255580159379 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P03LogValue.hi) = N3.frac (1255580159379) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G009082P03AtanValue.lo = N3.frac (1581506749083) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G009082P03AtanValue.hi = N3.frac (1581506749085) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1255580159371 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-943443096181 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P03LogValue.lo) - (1 : Rat)) = N3.frac (-943443096181) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1263297357246970161250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2778020267263470304080177397760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2216441888662148730999 : Int) * (-943443096181 : Int) * (2778020267263470304080177397760000 : Int) = (-2091086797944680878634016653214819 : Int) * 1263297357246970161250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G009082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P03LogValue.lo) - (1 : Rat))) = N3.frac (-2091086797944680878634016653214819) (2778020267263470304080177397760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8681313335198344700250554368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (236190890830000000 : Int) * (1581506749083 : Int) * (8681313335198344700250554368 : Int) = (2918261624371648871944453125 : Int) * 1010637885797576129 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G009082Y * q11EdgeS003G009082P03AtanValue.lo) = N3.frac (2918261624371648871944453125) (8681313335198344700250554368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2778020267263470304080177397760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8681313335198344700250554368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2778020267263470304080177397760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2091086797944680878634016653214819 : Int) * 8681313335198344700250554368 + (2918261624371648871944453125 : Int) * 2778020267263470304080177397760000) * (2778020267263470304080177397760000 : Int) = (-1157243078145753239611791653214819 : Int) * 2778020267263470304080177397760000 * 8681313335198344700250554368 := rfl
  have hBridge57 : ((q11EdgeS003G009082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082P03AtanValue.lo)) = N3.frac (-1157243078145753239611791653214819) (2778020267263470304080177397760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1255580159379 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-943443096173 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P03LogValue.hi) - (1 : Rat)) = N3.frac (-943443096173) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1263297357246970161250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2778020267263470304080177397760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2216441888662148730999 : Int) * (-943443096173 : Int) * (2778020267263470304080177397760000 : Int) = (-2091086797926949343524719463366827 : Int) * 1263297357246970161250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G009082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P03LogValue.hi) - (1 : Rat))) = N3.frac (-2091086797926949343524719463366827) (2778020267263470304080177397760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1010637885797576129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8681313335198344700250554368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (236190890830000000 : Int) * (1581506749085 : Int) * (8681313335198344700250554368 : Int) = (2918261624375339354613671875 : Int) * 1010637885797576129 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G009082Y * q11EdgeS003G009082P03AtanValue.hi) = N3.frac (2918261624375339354613671875) (8681313335198344700250554368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2778020267263470304080177397760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8681313335198344700250554368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2778020267263470304080177397760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2091086797926949343524719463366827 : Int) * 8681313335198344700250554368 + (2918261624375339354613671875 : Int) * 2778020267263470304080177397760000) * (2778020267263470304080177397760000 : Int) = (-1157243078126840750048344463366827 : Int) * 2778020267263470304080177397760000 * 8681313335198344700250554368 := rfl
  have hBridge77 : ((q11EdgeS003G009082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082P03AtanValue.hi)) = N3.frac (-1157243078126840750048344463366827) (2778020267263470304080177397760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2778020267263470304080177397760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-458024815578 : Int) * 2778020267263470304080177397760000 ≤ (-1157243078145753239611791653214819 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 751340495416430584552208210067456 rfl
  have hInt80 : (-1157243078145753239611791653214819 : Int) * 1099511627776 < ((-458024815578 : Int)+1) * 2778020267263470304080177397760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2026679771847039719527969187692543 rfl
  have hBridge81 : (rdn ((q11EdgeS003G009082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082P03AtanValue.lo))) = N3.frac (-458024815578) 1099511627776 := root129_rdn_cert (-458024815578 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2778020267263470304080177397760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-458024815570 : Int)-1) * 2778020267263470304080177397760000 < (-1157243078126840750048344463366827 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2099700809774569795569552350773247 rfl
  have hInt84 : (-1157243078126840750048344463366827 : Int) * 1099511627776 ≤ (-458024815570 : Int) * 2778020267263470304080177397760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 678319457488900508510625046986752 rfl
  have hBridge85 : (rup ((q11EdgeS003G009082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082P03AtanValue.hi))) = N3.frac (-458024815570) 1099511627776 := root129_rup_cert (-458024815570 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G009082P03.g.lo = N3.frac (-229012407789) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-458024815578 : Int) * 549755813888 = (-229012407789 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G009082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082P03AtanValue.lo))) = q11EdgeS003G009082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G009082P03.g.hi = N3.frac (-229012407785) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-458024815570 : Int) * 549755813888 = (-229012407785 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G009082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G009082Y * q11EdgeS003G009082P03AtanValue.hi))) = q11EdgeS003G009082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G009082P03.l.lo = N3.frac (1255580159371) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1255580159371 : Int) * 2199023255552 = (1255580159371 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P03LogValue.lo) = q11EdgeS003G009082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G009082P03.l.hi = N3.frac (1255580159379) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1255580159379 : Int) * 2199023255552 = (1255580159379 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G009082P03LogValue.hi) = q11EdgeS003G009082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G009082P03.a.lo = N3.frac (1581506749083) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1581506749083 : Int) * 1099511627776 = (1581506749083 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G009082P03AtanValue.lo = q11EdgeS003G009082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G009082P03.a.hi = N3.frac (1581506749085) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1581506749085 : Int) * 1099511627776 = (1581506749085 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G009082P03AtanValue.hi = q11EdgeS003G009082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G009082P03_exact : edge (q11EdgeS003G009082X - pinnedEdge 3) q11EdgeS003G009082Y = q11EdgeS003G009082P03 := by
  rw [q11EdgeS003G009082P03U_exact]
  exact q11EdgeS003G009082P03AtU_exact

end Li2Lean.P0.Q11Data
end
