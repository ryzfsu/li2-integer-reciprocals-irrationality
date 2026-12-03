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
def q11EdgeS001G014082P07U : Rat := ((1998701902060764667 : Rat) / 1565233373540805625)
def q11EdgeS001G014082P07LogArgument : Rat := ((4017206299840910355740941862755620889 : Rat) / 2449955513645931154404716974031640625)
def q11EdgeS001G014082P07AtanArgument : Rat := ((1998701902060764667 : Rat) / 149656294687500000)
theorem q11EdgeS001G014082P07U_exact : q11EdgeS001G014082X - pinnedEdge 7 = q11EdgeS001G014082P07U := by
  have hBridge1 : q11EdgeS001G014082X = N3.frac (30076715578353367961) (12521866988326445000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1565233373540805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((30076715578353367961 : Int) * 32 - (36 : Int) * 12521866988326445000) * (1565233373540805625 : Int) = (1998701902060764667 : Int) * 12521866988326445000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G014082X - pinnedEdge 7) = N3.frac (1998701902060764667) (1565233373540805625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G014082P07U = N3.frac (1998701902060764667) (1565233373540805625) := rfl
  have hInt9 : (1565233373540805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1565233373540805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1998701902060764667 : Int) * 1565233373540805625 = (1998701902060764667 : Int) * 1565233373540805625 := rfl
  have hBridge12 : (q11EdgeS001G014082X - pinnedEdge 7) = q11EdgeS001G014082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G014082P07LogArgument_exact : q11EdgeS001G014082P07U ^ 2 + q11EdgeS001G014082Y ^ 2 = q11EdgeS001G014082P07LogArgument := by
  have hBridge1 : q11EdgeS001G014082P07U = N3.frac (1998701902060764667) (1565233373540805625) := rfl
  have hInt2 : (1565233373540805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1565233373540805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2449955513645931154404716974031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1998701902060764667 : Int) * (1998701902060764667 : Int) * (2449955513645931154404716974031640625 : Int) = (3994809293301318515018285612755620889 : Int) * 1565233373540805625 * 1565233373540805625 := rfl
  have hBridge6 : (q11EdgeS001G014082P07U * q11EdgeS001G014082P07U) = N3.frac (3994809293301318515018285612755620889) (2449955513645931154404716974031640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P07U ^ 2) = (q11EdgeS001G014082P07U * q11EdgeS001G014082P07U) := pow_two q11EdgeS001G014082P07U
  have hBridge8 : (q11EdgeS001G014082P07U ^ 2) = N3.frac (3994809293301318515018285612755620889) (2449955513645931154404716974031640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082Y = N3.frac (239450071500000) (2504373397665289) := rfl
  have hInt10 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6271886114933583755276075453521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (239450071500000 : Int) * (239450071500000 : Int) * (6271886114933583755276075453521 : Int) = (57336336741355112250000000000 : Int) * 2504373397665289 * 2504373397665289 := rfl
  have hBridge14 : (q11EdgeS001G014082Y * q11EdgeS001G014082Y) = N3.frac (57336336741355112250000000000) (6271886114933583755276075453521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G014082Y ^ 2) = (q11EdgeS001G014082Y * q11EdgeS001G014082Y) := pow_two q11EdgeS001G014082Y
  have hBridge16 : (q11EdgeS001G014082Y ^ 2) = N3.frac (57336336741355112250000000000) (6271886114933583755276075453521) := hBridge15.trans hBridge14
  have hInt17 : (2449955513645931154404716974031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6271886114933583755276075453521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2449955513645931154404716974031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3994809293301318515018285612755620889 : Int) * 6271886114933583755276075453521 + (57336336741355112250000000000 : Int) * 2449955513645931154404716974031640625) * (2449955513645931154404716974031640625 : Int) = (4017206299840910355740941862755620889 : Int) * 2449955513645931154404716974031640625 * 6271886114933583755276075453521 := rfl
  have hBridge21 : ((q11EdgeS001G014082P07U ^ 2) + (q11EdgeS001G014082Y ^ 2)) = N3.frac (4017206299840910355740941862755620889) (2449955513645931154404716974031640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G014082P07LogArgument = N3.frac (4017206299840910355740941862755620889) (2449955513645931154404716974031640625) := rfl
  have hInt23 : (2449955513645931154404716974031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2449955513645931154404716974031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4017206299840910355740941862755620889 : Int) * 2449955513645931154404716974031640625 = (4017206299840910355740941862755620889 : Int) * 2449955513645931154404716974031640625 := rfl
  have hBridge26 : ((q11EdgeS001G014082P07U ^ 2) + (q11EdgeS001G014082Y ^ 2)) = q11EdgeS001G014082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G014082P07AtanArgument_exact : q11EdgeS001G014082P07U / q11EdgeS001G014082Y = q11EdgeS001G014082P07AtanArgument := by
  have hBridge1 : q11EdgeS001G014082P07U = N3.frac (1998701902060764667) (1565233373540805625) := rfl
  have hBridge2 : q11EdgeS001G014082Y = N3.frac (239450071500000) (2504373397665289) := rfl
  have hInt3 : (1565233373540805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (149656294687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (239450071500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1998701902060764667 : Int) * 2504373397665289 * (149656294687500000 : Int) = (1998701902060764667 : Int) * 1565233373540805625 * (239450071500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G014082P07U / q11EdgeS001G014082Y) = N3.frac (1998701902060764667) (149656294687500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G014082P07AtanArgument = N3.frac (1998701902060764667) (149656294687500000) := rfl
  have hInt10 : (149656294687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (149656294687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1998701902060764667 : Int) * 149656294687500000 = (1998701902060764667 : Int) * 149656294687500000 := rfl
  have hBridge13 : (q11EdgeS001G014082P07U / q11EdgeS001G014082Y) = q11EdgeS001G014082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G014082P07LogK : Int := 1
def q11EdgeS001G014082P07LogDown : Rat := ((901437804329 : Rat) / 1099511627776)
def q11EdgeS001G014082P07LogUp : Rat := ((450718902165 : Rat) / 549755813888)
def q11EdgeS001G014082P07LogY : Rat := ((-198073823447 : Rat) / 2000949432105)
theorem q11EdgeS001G014082P07LogK_exact : logRed q11EdgeS001G014082P07LogArgument = q11EdgeS001G014082P07LogK := by
  have hBridge1 : q11EdgeS001G014082P07LogArgument = N3.frac (4017206299840910355740941862755620889) (2449955513645931154404716974031640625) := rfl
  have hInt2 : (2449955513645931154404716974031640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (356731278961304781177857804778989259 : Int) * 4017206299840910355740941862755620889 + (-584934352159328963929855805212249202 : Int) * 2449955513645931154404716974031640625 = 1 := rfl
  have hBridge4 : q11EdgeS001G014082P07LogArgument.num = (4017206299840910355740941862755620889 : Int) ∧ q11EdgeS001G014082P07LogArgument.den = (2449955513645931154404716974031640625 : Nat) := N3.canonical hInt2 (356731278961304781177857804778989259) (-584934352159328963929855805212249202) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 121 ≤ 4017206299840910355740941862755620889 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4017206299840910355740941862755620889 : Nat) < 2 ^ (121 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4017206299840910355740941862755620889 = 121 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 120 ≤ 2449955513645931154404716974031640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2449955513645931154404716974031640625 : Nat) < 2 ^ (120 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2449955513645931154404716974031640625 = 120 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (2449955513645931154404716974031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4899911027291862308809433948063281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4017206299840910355740941862755620889 : Int) * 1 * (4899911027291862308809433948063281250 : Int) = (4017206299840910355740941862755620889 : Int) * 2449955513645931154404716974031640625 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G014082P07LogArgument / pow2z (1 : Int)) = N3.frac (4017206299840910355740941862755620889) (4899911027291862308809433948063281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (4899911027291862308809433948063281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4899911027291862308809433948063281249 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (4017206299840910355740941862755620889 : Int) * 3 ≤ (4 : Int) * 4899911027291862308809433948063281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7548025209644718168014910203986262333 rfl
  have hBridge42 : (q11EdgeS001G014082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (4899911027291862308809433948063281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4899911027291862308809433948063281249 rfl
  have hInt45 : (2 : Int) * 4899911027291862308809433948063281250 ≤ (4017206299840910355740941862755620889 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2251796844939006449603957692140300167 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G014082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (121 : Int) - 120 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G014082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G014082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4017206299840910355740941862755620889 : Int) - (Nat.log2 2449955513645931154404716974031640625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G014082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G014082P07LogDown_exact : rdn (q11EdgeS001G014082P07LogArgument / pow2z q11EdgeS001G014082P07LogK) = q11EdgeS001G014082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G014082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G014082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G014082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P07LogArgument = N3.frac (4017206299840910355740941862755620889) (2449955513645931154404716974031640625) := rfl
  have hInt10 : (2449955513645931154404716974031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4899911027291862308809433948063281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4017206299840910355740941862755620889 : Int) * 1 * (4899911027291862308809433948063281250 : Int) = (4017206299840910355740941862755620889 : Int) * 2449955513645931154404716974031640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P07LogArgument / pow2z q11EdgeS001G014082P07LogK) = N3.frac (4017206299840910355740941862755620889) (4899911027291862308809433948063281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4899911027291862308809433948063281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (901437804329 : Int) * 4899911027291862308809433948063281250 ≤ (4017206299840910355740941862755620889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 650120375849521862296240610743681614 rfl
  have hInt18 : (4017206299840910355740941862755620889 : Int) * 1099511627776 < ((901437804329 : Int)+1) * 4899911027291862308809433948063281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4249790651442340446513193337319599635 rfl
  have hBridge19 : (rdn (q11EdgeS001G014082P07LogArgument / pow2z q11EdgeS001G014082P07LogK)) = N3.frac (901437804329) 1099511627776 := root129_rdn_cert (901437804329 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G014082P07LogDown = N3.frac (901437804329) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (901437804329 : Int) * 1099511627776 = (901437804329 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G014082P07LogArgument / pow2z q11EdgeS001G014082P07LogK)) = q11EdgeS001G014082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G014082P07LogUp_exact : rup (q11EdgeS001G014082P07LogArgument / pow2z q11EdgeS001G014082P07LogK) = q11EdgeS001G014082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G014082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G014082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G014082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P07LogArgument = N3.frac (4017206299840910355740941862755620889) (2449955513645931154404716974031640625) := rfl
  have hInt10 : (2449955513645931154404716974031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4899911027291862308809433948063281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4017206299840910355740941862755620889 : Int) * 1 * (4899911027291862308809433948063281250 : Int) = (4017206299840910355740941862755620889 : Int) * 2449955513645931154404716974031640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P07LogArgument / pow2z q11EdgeS001G014082P07LogK) = N3.frac (4017206299840910355740941862755620889) (4899911027291862308809433948063281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4899911027291862308809433948063281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((901437804330 : Int)-1) * 4899911027291862308809433948063281250 < (4017206299840910355740941862755620889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 650120375849521862296240610743681613 rfl
  have hInt18 : (4017206299840910355740941862755620889 : Int) * 1099511627776 ≤ (901437804330 : Int) * 4899911027291862308809433948063281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4249790651442340446513193337319599636 rfl
  have hBridge19 : (rup (q11EdgeS001G014082P07LogArgument / pow2z q11EdgeS001G014082P07LogK)) = N3.frac (901437804330) 1099511627776 := root129_rup_cert (901437804330 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G014082P07LogUp = N3.frac (450718902165) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (901437804330 : Int) * 549755813888 = (450718902165 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G014082P07LogArgument / pow2z q11EdgeS001G014082P07LogK)) = q11EdgeS001G014082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G014082P07LogY_exact : logCoordinate q11EdgeS001G014082P07LogDown = q11EdgeS001G014082P07LogY := by
  have hBridge1 : q11EdgeS001G014082P07LogDown = N3.frac (901437804329) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((901437804329 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-198073823447 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G014082P07LogDown - (1 : Rat)) = N3.frac (-198073823447) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((901437804329 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2000949432105 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G014082P07LogDown + (1 : Rat)) = N3.frac (2000949432105) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2000949432105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2000949432105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-198073823447 : Int) * 1099511627776 * (2000949432105 : Int) = (-198073823447 : Int) * 1099511627776 * (2000949432105 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G014082P07LogDown - (1 : Rat)) / (q11EdgeS001G014082P07LogDown + (1 : Rat))) = N3.frac (-198073823447) (2000949432105) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G014082P07LogDown = ((q11EdgeS001G014082P07LogDown - (1 : Rat)) / (q11EdgeS001G014082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G014082P07LogDown = N3.frac (-198073823447) (2000949432105) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G014082P07LogY = N3.frac (-198073823447) (2000949432105) := rfl
  have hInt23 : (2000949432105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2000949432105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-198073823447 : Int) * 2000949432105 = (-198073823447 : Int) * 2000949432105 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G014082P07LogDown = q11EdgeS001G014082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G014082P07LogH0 : Rat := ((26494468679973904063499232715577338876719581568469402852039507377006485559962561490663740941541123281383839761680833106877556 : Rat) / 26407701574301059373579230568582749472197917421552518937340845383102300295510530542781197075480745277184111777189093349609375)
def q11EdgeS001G014082P07LogH1 : Rat := ((2211571277350966106546014182798805522701496575338108980065113288192100552568483264380557515781359109 : Rat) / 6595661774165611760893189767252579247974396522745817137194294121074337591388737984295644068905859375)
def q11EdgeS001G014082P07LogH2 : Rat := ((331793978356324308404455473136375075912071483265780110983187124441740956576 : Rat) / 1647351024351344592707838941578451377768361517693549007631362454724938109375)
def q11EdgeS001G014082P07LogH3 : Rat := ((59229712193087791163321233426525269779314902999389 : Rat) / 411447022353527350443767399351468075213720003799375)
def q11EdgeS001G014082P07LogH4 : Rat := ((1644254966076620814618428 : Rat) / 14680594976084847350680425)
def q11EdgeS001G014082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G014082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G014082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G014082P07LogP1 : Rat := ((39233239534913326961809 : Rat) / 4003798629841322004731025)
def q11EdgeS001G014082P07LogP2 : Rat := ((1539247084403886088087860100053179258544552481 : Rat) / 16030403468319247419887041533174080852482597550625)
def q11EdgeS001G014082P07LogP3 : Rat := ((60389649565834614357473202011573795400156748669444735274739283198129 : Rat) / 64182507442260178936669049671887716016949150040008402894728407326945640625)
def q11EdgeS001G014082P07LogP4 : Rat := ((2369281586845864022877935561764523525499222703502385228473697160411164558059815600563255361 : Rat) / 256973835357101756917916484438412178492508955431655213137440030691207958106054726660869249437890625)
def q11EdgeS001G014082P07LogP5 : Rat := ((92954592022383335500146841305317046534377631195944851020832786637093443180039875195824574463075860501984761508049 : Rat) / 1028871489907833482087502489685042187228490289151396841714578391549440271253657034134332353590158906903277082228146494140625)
def q11EdgeS001G014082P07LogP6 : Rat := ((3646909774684308826365145197840489562539415456190755424127159752237775727007594799951311277157548671004438993788515533851727842269100641 : Rat) / 4119394261575783256442093547593088220252416258749800869173858737296153908370651567275105981714418993654038812449733622357816030894920673691650390625)
theorem q11EdgeS001G014082P07LogH6_exact : hsum (q11EdgeS001G014082P07LogY ^ 2) 6 0 = q11EdgeS001G014082P07LogH6 := by
  have hBridge1 : q11EdgeS001G014082P07LogY = N3.frac (-198073823447) (2000949432105) := rfl
  have hInt2 : (2000949432105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2000949432105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4003798629841322004731025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-198073823447 : Int) * (-198073823447 : Int) * (4003798629841322004731025 : Int) = (39233239534913326961809 : Int) * 2000949432105 * 2000949432105 := rfl
  have hBridge6 : (q11EdgeS001G014082P07LogY * q11EdgeS001G014082P07LogY) = N3.frac (39233239534913326961809) (4003798629841322004731025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P07LogY ^ 2) = (q11EdgeS001G014082P07LogY * q11EdgeS001G014082P07LogY) := pow_two q11EdgeS001G014082P07LogY
  have hBridge8 : (q11EdgeS001G014082P07LogY ^ 2) = N3.frac (39233239534913326961809) (4003798629841322004731025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G014082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G014082P07LogH5_exact : hsum (q11EdgeS001G014082P07LogY ^ 2) 5 1 = q11EdgeS001G014082P07LogH5 := by
  have hBridge1 : q11EdgeS001G014082P07LogY = N3.frac (-198073823447) (2000949432105) := rfl
  have hInt2 : (2000949432105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2000949432105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4003798629841322004731025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-198073823447 : Int) * (-198073823447 : Int) * (4003798629841322004731025 : Int) = (39233239534913326961809 : Int) * 2000949432105 * 2000949432105 := rfl
  have hBridge6 : (q11EdgeS001G014082P07LogY * q11EdgeS001G014082P07LogY) = N3.frac (39233239534913326961809) (4003798629841322004731025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P07LogY ^ 2) = (q11EdgeS001G014082P07LogY * q11EdgeS001G014082P07LogY) := pow_two q11EdgeS001G014082P07LogY
  have hBridge8 : (q11EdgeS001G014082P07LogY ^ 2) = N3.frac (39233239534913326961809) (4003798629841322004731025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4003798629841322004731025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39233239534913326961809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4003798629841322004731025 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G014082P07LogY ^ 2) * q11EdgeS001G014082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G014082P07LogY ^ 2) * q11EdgeS001G014082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G014082P07LogY ^ 2) * q11EdgeS001G014082P07LogH6)) = q11EdgeS001G014082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082P07LogY ^ 2) 5 0 q11EdgeS001G014082P07LogH6 q11EdgeS001G014082P07LogH5 q11EdgeS001G014082P07LogH6_exact hBridge32
theorem q11EdgeS001G014082P07LogH4_exact : hsum (q11EdgeS001G014082P07LogY ^ 2) 4 2 = q11EdgeS001G014082P07LogH4 := by
  have hBridge1 : q11EdgeS001G014082P07LogY = N3.frac (-198073823447) (2000949432105) := rfl
  have hInt2 : (2000949432105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2000949432105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4003798629841322004731025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-198073823447 : Int) * (-198073823447 : Int) * (4003798629841322004731025 : Int) = (39233239534913326961809 : Int) * 2000949432105 * 2000949432105 := rfl
  have hBridge6 : (q11EdgeS001G014082P07LogY * q11EdgeS001G014082P07LogY) = N3.frac (39233239534913326961809) (4003798629841322004731025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P07LogY ^ 2) = (q11EdgeS001G014082P07LogY * q11EdgeS001G014082P07LogY) := pow_two q11EdgeS001G014082P07LogY
  have hBridge8 : (q11EdgeS001G014082P07LogY ^ 2) = N3.frac (39233239534913326961809) (4003798629841322004731025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P07LogH4 = N3.frac (1644254966076620814618428) (14680594976084847350680425) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4003798629841322004731025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44041784928254542052041275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39233239534913326961809 : Int) * (1 : Int) * (44041784928254542052041275 : Int) = (39233239534913326961809 : Int) * 4003798629841322004731025 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G014082P07LogY ^ 2) * q11EdgeS001G014082P07LogH5) = N3.frac (39233239534913326961809) (44041784928254542052041275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44041784928254542052041275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14680594976084847350680425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44041784928254542052041275 + (39233239534913326961809 : Int) * 9) * (14680594976084847350680425 : Int) = (1644254966076620814618428 : Int) * 9 * 44041784928254542052041275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G014082P07LogY ^ 2) * q11EdgeS001G014082P07LogH5)) = N3.frac (1644254966076620814618428) (14680594976084847350680425) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14680594976084847350680425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14680594976084847350680425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1644254966076620814618428 : Int) * 14680594976084847350680425 = (1644254966076620814618428 : Int) * 14680594976084847350680425 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G014082P07LogY ^ 2) * q11EdgeS001G014082P07LogH5)) = q11EdgeS001G014082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082P07LogY ^ 2) 4 1 q11EdgeS001G014082P07LogH5 q11EdgeS001G014082P07LogH4 q11EdgeS001G014082P07LogH5_exact hBridge32
theorem q11EdgeS001G014082P07LogH3_exact : hsum (q11EdgeS001G014082P07LogY ^ 2) 3 3 = q11EdgeS001G014082P07LogH3 := by
  have hBridge1 : q11EdgeS001G014082P07LogY = N3.frac (-198073823447) (2000949432105) := rfl
  have hInt2 : (2000949432105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2000949432105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4003798629841322004731025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-198073823447 : Int) * (-198073823447 : Int) * (4003798629841322004731025 : Int) = (39233239534913326961809 : Int) * 2000949432105 * 2000949432105 := rfl
  have hBridge6 : (q11EdgeS001G014082P07LogY * q11EdgeS001G014082P07LogY) = N3.frac (39233239534913326961809) (4003798629841322004731025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P07LogY ^ 2) = (q11EdgeS001G014082P07LogY * q11EdgeS001G014082P07LogY) := pow_two q11EdgeS001G014082P07LogY
  have hBridge8 : (q11EdgeS001G014082P07LogY ^ 2) = N3.frac (39233239534913326961809) (4003798629841322004731025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P07LogH3 = N3.frac (59229712193087791163321233426525269779314902999389) (411447022353527350443767399351468075213720003799375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082P07LogH4 = N3.frac (1644254966076620814618428) (14680594976084847350680425) := rfl
  have hInt19 : (4003798629841322004731025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14680594976084847350680425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58778146050503907206252485621638296459102857685625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39233239534913326961809 : Int) * (1644254966076620814618428 : Int) * (58778146050503907206252485621638296459102857685625 : Int) = (64509448940554851009821114983853331458863616252 : Int) * 4003798629841322004731025 * 14680594976084847350680425 := rfl
  have hBridge23 : ((q11EdgeS001G014082P07LogY ^ 2) * q11EdgeS001G014082P07LogH4) = N3.frac (64509448940554851009821114983853331458863616252) (58778146050503907206252485621638296459102857685625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58778146050503907206252485621638296459102857685625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (411447022353527350443767399351468075213720003799375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58778146050503907206252485621638296459102857685625 + (64509448940554851009821114983853331458863616252 : Int) * 7) * (411447022353527350443767399351468075213720003799375 : Int) = (59229712193087791163321233426525269779314902999389 : Int) * 7 * 58778146050503907206252485621638296459102857685625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G014082P07LogY ^ 2) * q11EdgeS001G014082P07LogH4)) = N3.frac (59229712193087791163321233426525269779314902999389) (411447022353527350443767399351468075213720003799375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (411447022353527350443767399351468075213720003799375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (411447022353527350443767399351468075213720003799375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (59229712193087791163321233426525269779314902999389 : Int) * 411447022353527350443767399351468075213720003799375 = (59229712193087791163321233426525269779314902999389 : Int) * 411447022353527350443767399351468075213720003799375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G014082P07LogY ^ 2) * q11EdgeS001G014082P07LogH4)) = q11EdgeS001G014082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082P07LogY ^ 2) 3 2 q11EdgeS001G014082P07LogH4 q11EdgeS001G014082P07LogH3 q11EdgeS001G014082P07LogH4_exact hBridge32
theorem q11EdgeS001G014082P07LogH2_exact : hsum (q11EdgeS001G014082P07LogY ^ 2) 2 4 = q11EdgeS001G014082P07LogH2 := by
  have hBridge1 : q11EdgeS001G014082P07LogY = N3.frac (-198073823447) (2000949432105) := rfl
  have hInt2 : (2000949432105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2000949432105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4003798629841322004731025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-198073823447 : Int) * (-198073823447 : Int) * (4003798629841322004731025 : Int) = (39233239534913326961809 : Int) * 2000949432105 * 2000949432105 := rfl
  have hBridge6 : (q11EdgeS001G014082P07LogY * q11EdgeS001G014082P07LogY) = N3.frac (39233239534913326961809) (4003798629841322004731025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P07LogY ^ 2) = (q11EdgeS001G014082P07LogY * q11EdgeS001G014082P07LogY) := pow_two q11EdgeS001G014082P07LogY
  have hBridge8 : (q11EdgeS001G014082P07LogY ^ 2) = N3.frac (39233239534913326961809) (4003798629841322004731025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P07LogH2 = N3.frac (331793978356324308404455473136375075912071483265780110983187124441740956576) (1647351024351344592707838941578451377768361517693549007631362454724938109375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082P07LogH3 = N3.frac (59229712193087791163321233426525269779314902999389) (411447022353527350443767399351468075213720003799375) := rfl
  have hInt19 : (4003798629841322004731025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (411447022353527350443767399351468075213720003799375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1647351024351344592707838941578451377768361517693549007631362454724938109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39233239534913326961809 : Int) * (59229712193087791163321233426525269779314902999389 : Int) * (1647351024351344592707838941578451377768361517693549007631362454724938109375 : Int) = (2323773486055389862887684820684800358399179727070309456914633496753334701 : Int) * 4003798629841322004731025 * 411447022353527350443767399351468075213720003799375 := rfl
  have hBridge23 : ((q11EdgeS001G014082P07LogY ^ 2) * q11EdgeS001G014082P07LogH3) = N3.frac (2323773486055389862887684820684800358399179727070309456914633496753334701) (1647351024351344592707838941578451377768361517693549007631362454724938109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1647351024351344592707838941578451377768361517693549007631362454724938109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1647351024351344592707838941578451377768361517693549007631362454724938109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1647351024351344592707838941578451377768361517693549007631362454724938109375 + (2323773486055389862887684820684800358399179727070309456914633496753334701 : Int) * 5) * (1647351024351344592707838941578451377768361517693549007631362454724938109375 : Int) = (331793978356324308404455473136375075912071483265780110983187124441740956576 : Int) * 5 * 1647351024351344592707838941578451377768361517693549007631362454724938109375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G014082P07LogY ^ 2) * q11EdgeS001G014082P07LogH3)) = N3.frac (331793978356324308404455473136375075912071483265780110983187124441740956576) (1647351024351344592707838941578451377768361517693549007631362454724938109375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1647351024351344592707838941578451377768361517693549007631362454724938109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1647351024351344592707838941578451377768361517693549007631362454724938109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (331793978356324308404455473136375075912071483265780110983187124441740956576 : Int) * 1647351024351344592707838941578451377768361517693549007631362454724938109375 = (331793978356324308404455473136375075912071483265780110983187124441740956576 : Int) * 1647351024351344592707838941578451377768361517693549007631362454724938109375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G014082P07LogY ^ 2) * q11EdgeS001G014082P07LogH3)) = q11EdgeS001G014082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082P07LogY ^ 2) 2 3 q11EdgeS001G014082P07LogH3 q11EdgeS001G014082P07LogH2 q11EdgeS001G014082P07LogH3_exact hBridge32
theorem q11EdgeS001G014082P07LogH1_exact : hsum (q11EdgeS001G014082P07LogY ^ 2) 1 5 = q11EdgeS001G014082P07LogH1 := by
  have hBridge1 : q11EdgeS001G014082P07LogY = N3.frac (-198073823447) (2000949432105) := rfl
  have hInt2 : (2000949432105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2000949432105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4003798629841322004731025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-198073823447 : Int) * (-198073823447 : Int) * (4003798629841322004731025 : Int) = (39233239534913326961809 : Int) * 2000949432105 * 2000949432105 := rfl
  have hBridge6 : (q11EdgeS001G014082P07LogY * q11EdgeS001G014082P07LogY) = N3.frac (39233239534913326961809) (4003798629841322004731025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P07LogY ^ 2) = (q11EdgeS001G014082P07LogY * q11EdgeS001G014082P07LogY) := pow_two q11EdgeS001G014082P07LogY
  have hBridge8 : (q11EdgeS001G014082P07LogY ^ 2) = N3.frac (39233239534913326961809) (4003798629841322004731025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P07LogH1 = N3.frac (2211571277350966106546014182798805522701496575338108980065113288192100552568483264380557515781359109) (6595661774165611760893189767252579247974396522745817137194294121074337591388737984295644068905859375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082P07LogH2 = N3.frac (331793978356324308404455473136375075912071483265780110983187124441740956576) (1647351024351344592707838941578451377768361517693549007631362454724938109375) := rfl
  have hInt19 : (4003798629841322004731025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1647351024351344592707838941578451377768361517693549007631362454724938109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6595661774165611760893189767252579247974396522745817137194294121074337591388737984295644068905859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39233239534913326961809 : Int) * (331793978356324308404455473136375075912071483265780110983187124441740956576 : Int) * (6595661774165611760893189767252579247974396522745817137194294121074337591388737984295644068905859375 : Int) = (13017352629095519581617593714612440043364401089503267667015247833988022105570602948676159479405984 : Int) * 4003798629841322004731025 * 1647351024351344592707838941578451377768361517693549007631362454724938109375 := rfl
  have hBridge23 : ((q11EdgeS001G014082P07LogY ^ 2) * q11EdgeS001G014082P07LogH2) = N3.frac (13017352629095519581617593714612440043364401089503267667015247833988022105570602948676159479405984) (6595661774165611760893189767252579247974396522745817137194294121074337591388737984295644068905859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6595661774165611760893189767252579247974396522745817137194294121074337591388737984295644068905859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6595661774165611760893189767252579247974396522745817137194294121074337591388737984295644068905859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6595661774165611760893189767252579247974396522745817137194294121074337591388737984295644068905859375 + (13017352629095519581617593714612440043364401089503267667015247833988022105570602948676159479405984 : Int) * 3) * (6595661774165611760893189767252579247974396522745817137194294121074337591388737984295644068905859375 : Int) = (2211571277350966106546014182798805522701496575338108980065113288192100552568483264380557515781359109 : Int) * 3 * 6595661774165611760893189767252579247974396522745817137194294121074337591388737984295644068905859375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G014082P07LogY ^ 2) * q11EdgeS001G014082P07LogH2)) = N3.frac (2211571277350966106546014182798805522701496575338108980065113288192100552568483264380557515781359109) (6595661774165611760893189767252579247974396522745817137194294121074337591388737984295644068905859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6595661774165611760893189767252579247974396522745817137194294121074337591388737984295644068905859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6595661774165611760893189767252579247974396522745817137194294121074337591388737984295644068905859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2211571277350966106546014182798805522701496575338108980065113288192100552568483264380557515781359109 : Int) * 6595661774165611760893189767252579247974396522745817137194294121074337591388737984295644068905859375 = (2211571277350966106546014182798805522701496575338108980065113288192100552568483264380557515781359109 : Int) * 6595661774165611760893189767252579247974396522745817137194294121074337591388737984295644068905859375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G014082P07LogY ^ 2) * q11EdgeS001G014082P07LogH2)) = q11EdgeS001G014082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082P07LogY ^ 2) 1 4 q11EdgeS001G014082P07LogH2 q11EdgeS001G014082P07LogH1 q11EdgeS001G014082P07LogH2_exact hBridge32
theorem q11EdgeS001G014082P07LogH0_exact : hsum (q11EdgeS001G014082P07LogY ^ 2) 0 6 = q11EdgeS001G014082P07LogH0 := by
  have hBridge1 : q11EdgeS001G014082P07LogY = N3.frac (-198073823447) (2000949432105) := rfl
  have hInt2 : (2000949432105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2000949432105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4003798629841322004731025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-198073823447 : Int) * (-198073823447 : Int) * (4003798629841322004731025 : Int) = (39233239534913326961809 : Int) * 2000949432105 * 2000949432105 := rfl
  have hBridge6 : (q11EdgeS001G014082P07LogY * q11EdgeS001G014082P07LogY) = N3.frac (39233239534913326961809) (4003798629841322004731025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P07LogY ^ 2) = (q11EdgeS001G014082P07LogY * q11EdgeS001G014082P07LogY) := pow_two q11EdgeS001G014082P07LogY
  have hBridge8 : (q11EdgeS001G014082P07LogY ^ 2) = N3.frac (39233239534913326961809) (4003798629841322004731025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P07LogH0 = N3.frac (26494468679973904063499232715577338876719581568469402852039507377006485559962561490663740941541123281383839761680833106877556) (26407701574301059373579230568582749472197917421552518937340845383102300295510530542781197075480745277184111777189093349609375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082P07LogH1 = N3.frac (2211571277350966106546014182798805522701496575338108980065113288192100552568483264380557515781359109) (6595661774165611760893189767252579247974396522745817137194294121074337591388737984295644068905859375) := rfl
  have hInt19 : (4003798629841322004731025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6595661774165611760893189767252579247974396522745817137194294121074337591388737984295644068905859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26407701574301059373579230568582749472197917421552518937340845383102300295510530542781197075480745277184111777189093349609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39233239534913326961809 : Int) * (2211571277350966106546014182798805522701496575338108980065113288192100552568483264380557515781359109 : Int) * (26407701574301059373579230568582749472197917421552518937340845383102300295510530542781197075480745277184111777189093349609375 : Int) = (86767105672844689920002146994589404521664146916883914698661993904185264452030947882543866060378004199727984491739757268181 : Int) * 4003798629841322004731025 * 6595661774165611760893189767252579247974396522745817137194294121074337591388737984295644068905859375 := rfl
  have hBridge23 : ((q11EdgeS001G014082P07LogY ^ 2) * q11EdgeS001G014082P07LogH1) = N3.frac (86767105672844689920002146994589404521664146916883914698661993904185264452030947882543866060378004199727984491739757268181) (26407701574301059373579230568582749472197917421552518937340845383102300295510530542781197075480745277184111777189093349609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26407701574301059373579230568582749472197917421552518937340845383102300295510530542781197075480745277184111777189093349609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26407701574301059373579230568582749472197917421552518937340845383102300295510530542781197075480745277184111777189093349609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26407701574301059373579230568582749472197917421552518937340845383102300295510530542781197075480745277184111777189093349609375 + (86767105672844689920002146994589404521664146916883914698661993904185264452030947882543866060378004199727984491739757268181 : Int) * 1) * (26407701574301059373579230568582749472197917421552518937340845383102300295510530542781197075480745277184111777189093349609375 : Int) = (26494468679973904063499232715577338876719581568469402852039507377006485559962561490663740941541123281383839761680833106877556 : Int) * 1 * 26407701574301059373579230568582749472197917421552518937340845383102300295510530542781197075480745277184111777189093349609375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G014082P07LogY ^ 2) * q11EdgeS001G014082P07LogH1)) = N3.frac (26494468679973904063499232715577338876719581568469402852039507377006485559962561490663740941541123281383839761680833106877556) (26407701574301059373579230568582749472197917421552518937340845383102300295510530542781197075480745277184111777189093349609375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26407701574301059373579230568582749472197917421552518937340845383102300295510530542781197075480745277184111777189093349609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26407701574301059373579230568582749472197917421552518937340845383102300295510530542781197075480745277184111777189093349609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26494468679973904063499232715577338876719581568469402852039507377006485559962561490663740941541123281383839761680833106877556 : Int) * 26407701574301059373579230568582749472197917421552518937340845383102300295510530542781197075480745277184111777189093349609375 = (26494468679973904063499232715577338876719581568469402852039507377006485559962561490663740941541123281383839761680833106877556 : Int) * 26407701574301059373579230568582749472197917421552518937340845383102300295510530542781197075480745277184111777189093349609375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G014082P07LogY ^ 2) * q11EdgeS001G014082P07LogH1)) = q11EdgeS001G014082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082P07LogY ^ 2) 0 5 q11EdgeS001G014082P07LogH1 q11EdgeS001G014082P07LogH0 q11EdgeS001G014082P07LogH1_exact hBridge32
theorem q11EdgeS001G014082P07LogP0_exact : (q11EdgeS001G014082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G014082P07LogP0 := by
  have hBridge1 : q11EdgeS001G014082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G014082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G014082P07LogP1_exact : (q11EdgeS001G014082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G014082P07LogP1 := by
  have hBridge1 : q11EdgeS001G014082P07LogP1 = N3.frac (39233239534913326961809) (4003798629841322004731025) := rfl
  have hBridge2 : q11EdgeS001G014082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G014082P07LogY = N3.frac (-198073823447) (2000949432105) := rfl
  have hInt4 : (2000949432105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2000949432105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4003798629841322004731025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-198073823447 : Int) * (-198073823447 : Int) * (4003798629841322004731025 : Int) = (39233239534913326961809 : Int) * 2000949432105 * 2000949432105 := rfl
  have hBridge8 : (q11EdgeS001G014082P07LogY * q11EdgeS001G014082P07LogY) = N3.frac (39233239534913326961809) (4003798629841322004731025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P07LogY ^ 2) = (q11EdgeS001G014082P07LogY * q11EdgeS001G014082P07LogY) := pow_two q11EdgeS001G014082P07LogY
  have hBridge10 : (q11EdgeS001G014082P07LogY ^ 2) = N3.frac (39233239534913326961809) (4003798629841322004731025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4003798629841322004731025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4003798629841322004731025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (39233239534913326961809 : Int) * (4003798629841322004731025 : Int) = (39233239534913326961809 : Int) * 1 * 4003798629841322004731025 := rfl
  have hBridge15 : (q11EdgeS001G014082P07LogP0 * (q11EdgeS001G014082P07LogY ^ 2)) = N3.frac (39233239534913326961809) (4003798629841322004731025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4003798629841322004731025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4003798629841322004731025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39233239534913326961809 : Int) * 4003798629841322004731025 = (39233239534913326961809 : Int) * 4003798629841322004731025 := rfl
  have hBridge19 : (q11EdgeS001G014082P07LogP0 * (q11EdgeS001G014082P07LogY ^ 2)) = q11EdgeS001G014082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P07LogY ^ 2) 0 q11EdgeS001G014082P07LogP0 q11EdgeS001G014082P07LogP1 q11EdgeS001G014082P07LogP0_exact hBridge19
theorem q11EdgeS001G014082P07LogP2_exact : (q11EdgeS001G014082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G014082P07LogP2 := by
  have hBridge1 : q11EdgeS001G014082P07LogP2 = N3.frac (1539247084403886088087860100053179258544552481) (16030403468319247419887041533174080852482597550625) := rfl
  have hBridge2 : q11EdgeS001G014082P07LogP1 = N3.frac (39233239534913326961809) (4003798629841322004731025) := rfl
  have hBridge3 : q11EdgeS001G014082P07LogY = N3.frac (-198073823447) (2000949432105) := rfl
  have hInt4 : (2000949432105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2000949432105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4003798629841322004731025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-198073823447 : Int) * (-198073823447 : Int) * (4003798629841322004731025 : Int) = (39233239534913326961809 : Int) * 2000949432105 * 2000949432105 := rfl
  have hBridge8 : (q11EdgeS001G014082P07LogY * q11EdgeS001G014082P07LogY) = N3.frac (39233239534913326961809) (4003798629841322004731025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P07LogY ^ 2) = (q11EdgeS001G014082P07LogY * q11EdgeS001G014082P07LogY) := pow_two q11EdgeS001G014082P07LogY
  have hBridge10 : (q11EdgeS001G014082P07LogY ^ 2) = N3.frac (39233239534913326961809) (4003798629841322004731025) := hBridge9.trans hBridge8
  have hInt11 : (4003798629841322004731025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4003798629841322004731025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16030403468319247419887041533174080852482597550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39233239534913326961809 : Int) * (39233239534913326961809 : Int) * (16030403468319247419887041533174080852482597550625 : Int) = (1539247084403886088087860100053179258544552481 : Int) * 4003798629841322004731025 * 4003798629841322004731025 := rfl
  have hBridge15 : (q11EdgeS001G014082P07LogP1 * (q11EdgeS001G014082P07LogY ^ 2)) = N3.frac (1539247084403886088087860100053179258544552481) (16030403468319247419887041533174080852482597550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16030403468319247419887041533174080852482597550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16030403468319247419887041533174080852482597550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1539247084403886088087860100053179258544552481 : Int) * 16030403468319247419887041533174080852482597550625 = (1539247084403886088087860100053179258544552481 : Int) * 16030403468319247419887041533174080852482597550625 := rfl
  have hBridge19 : (q11EdgeS001G014082P07LogP1 * (q11EdgeS001G014082P07LogY ^ 2)) = q11EdgeS001G014082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P07LogY ^ 2) 1 q11EdgeS001G014082P07LogP1 q11EdgeS001G014082P07LogP2 q11EdgeS001G014082P07LogP1_exact hBridge19
theorem q11EdgeS001G014082P07LogP3_exact : (q11EdgeS001G014082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G014082P07LogP3 := by
  have hBridge1 : q11EdgeS001G014082P07LogP3 = N3.frac (60389649565834614357473202011573795400156748669444735274739283198129) (64182507442260178936669049671887716016949150040008402894728407326945640625) := rfl
  have hBridge2 : q11EdgeS001G014082P07LogP2 = N3.frac (1539247084403886088087860100053179258544552481) (16030403468319247419887041533174080852482597550625) := rfl
  have hBridge3 : q11EdgeS001G014082P07LogY = N3.frac (-198073823447) (2000949432105) := rfl
  have hInt4 : (2000949432105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2000949432105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4003798629841322004731025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-198073823447 : Int) * (-198073823447 : Int) * (4003798629841322004731025 : Int) = (39233239534913326961809 : Int) * 2000949432105 * 2000949432105 := rfl
  have hBridge8 : (q11EdgeS001G014082P07LogY * q11EdgeS001G014082P07LogY) = N3.frac (39233239534913326961809) (4003798629841322004731025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P07LogY ^ 2) = (q11EdgeS001G014082P07LogY * q11EdgeS001G014082P07LogY) := pow_two q11EdgeS001G014082P07LogY
  have hBridge10 : (q11EdgeS001G014082P07LogY ^ 2) = N3.frac (39233239534913326961809) (4003798629841322004731025) := hBridge9.trans hBridge8
  have hInt11 : (16030403468319247419887041533174080852482597550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4003798629841322004731025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64182507442260178936669049671887716016949150040008402894728407326945640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1539247084403886088087860100053179258544552481 : Int) * (39233239534913326961809 : Int) * (64182507442260178936669049671887716016949150040008402894728407326945640625 : Int) = (60389649565834614357473202011573795400156748669444735274739283198129 : Int) * 16030403468319247419887041533174080852482597550625 * 4003798629841322004731025 := rfl
  have hBridge15 : (q11EdgeS001G014082P07LogP2 * (q11EdgeS001G014082P07LogY ^ 2)) = N3.frac (60389649565834614357473202011573795400156748669444735274739283198129) (64182507442260178936669049671887716016949150040008402894728407326945640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (64182507442260178936669049671887716016949150040008402894728407326945640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (64182507442260178936669049671887716016949150040008402894728407326945640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (60389649565834614357473202011573795400156748669444735274739283198129 : Int) * 64182507442260178936669049671887716016949150040008402894728407326945640625 = (60389649565834614357473202011573795400156748669444735274739283198129 : Int) * 64182507442260178936669049671887716016949150040008402894728407326945640625 := rfl
  have hBridge19 : (q11EdgeS001G014082P07LogP2 * (q11EdgeS001G014082P07LogY ^ 2)) = q11EdgeS001G014082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P07LogY ^ 2) 2 q11EdgeS001G014082P07LogP2 q11EdgeS001G014082P07LogP3 q11EdgeS001G014082P07LogP2_exact hBridge19
theorem q11EdgeS001G014082P07LogP4_exact : (q11EdgeS001G014082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G014082P07LogP4 := by
  have hBridge1 : q11EdgeS001G014082P07LogP4 = N3.frac (2369281586845864022877935561764523525499222703502385228473697160411164558059815600563255361) (256973835357101756917916484438412178492508955431655213137440030691207958106054726660869249437890625) := rfl
  have hBridge2 : q11EdgeS001G014082P07LogP3 = N3.frac (60389649565834614357473202011573795400156748669444735274739283198129) (64182507442260178936669049671887716016949150040008402894728407326945640625) := rfl
  have hBridge3 : q11EdgeS001G014082P07LogY = N3.frac (-198073823447) (2000949432105) := rfl
  have hInt4 : (2000949432105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2000949432105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4003798629841322004731025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-198073823447 : Int) * (-198073823447 : Int) * (4003798629841322004731025 : Int) = (39233239534913326961809 : Int) * 2000949432105 * 2000949432105 := rfl
  have hBridge8 : (q11EdgeS001G014082P07LogY * q11EdgeS001G014082P07LogY) = N3.frac (39233239534913326961809) (4003798629841322004731025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P07LogY ^ 2) = (q11EdgeS001G014082P07LogY * q11EdgeS001G014082P07LogY) := pow_two q11EdgeS001G014082P07LogY
  have hBridge10 : (q11EdgeS001G014082P07LogY ^ 2) = N3.frac (39233239534913326961809) (4003798629841322004731025) := hBridge9.trans hBridge8
  have hInt11 : (64182507442260178936669049671887716016949150040008402894728407326945640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4003798629841322004731025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (256973835357101756917916484438412178492508955431655213137440030691207958106054726660869249437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (60389649565834614357473202011573795400156748669444735274739283198129 : Int) * (39233239534913326961809 : Int) * (256973835357101756917916484438412178492508955431655213137440030691207958106054726660869249437890625 : Int) = (2369281586845864022877935561764523525499222703502385228473697160411164558059815600563255361 : Int) * 64182507442260178936669049671887716016949150040008402894728407326945640625 * 4003798629841322004731025 := rfl
  have hBridge15 : (q11EdgeS001G014082P07LogP3 * (q11EdgeS001G014082P07LogY ^ 2)) = N3.frac (2369281586845864022877935561764523525499222703502385228473697160411164558059815600563255361) (256973835357101756917916484438412178492508955431655213137440030691207958106054726660869249437890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (256973835357101756917916484438412178492508955431655213137440030691207958106054726660869249437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (256973835357101756917916484438412178492508955431655213137440030691207958106054726660869249437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2369281586845864022877935561764523525499222703502385228473697160411164558059815600563255361 : Int) * 256973835357101756917916484438412178492508955431655213137440030691207958106054726660869249437890625 = (2369281586845864022877935561764523525499222703502385228473697160411164558059815600563255361 : Int) * 256973835357101756917916484438412178492508955431655213137440030691207958106054726660869249437890625 := rfl
  have hBridge19 : (q11EdgeS001G014082P07LogP3 * (q11EdgeS001G014082P07LogY ^ 2)) = q11EdgeS001G014082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P07LogY ^ 2) 3 q11EdgeS001G014082P07LogP3 q11EdgeS001G014082P07LogP4 q11EdgeS001G014082P07LogP3_exact hBridge19
theorem q11EdgeS001G014082P07LogP5_exact : (q11EdgeS001G014082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G014082P07LogP5 := by
  have hBridge1 : q11EdgeS001G014082P07LogP5 = N3.frac (92954592022383335500146841305317046534377631195944851020832786637093443180039875195824574463075860501984761508049) (1028871489907833482087502489685042187228490289151396841714578391549440271253657034134332353590158906903277082228146494140625) := rfl
  have hBridge2 : q11EdgeS001G014082P07LogP4 = N3.frac (2369281586845864022877935561764523525499222703502385228473697160411164558059815600563255361) (256973835357101756917916484438412178492508955431655213137440030691207958106054726660869249437890625) := rfl
  have hBridge3 : q11EdgeS001G014082P07LogY = N3.frac (-198073823447) (2000949432105) := rfl
  have hInt4 : (2000949432105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2000949432105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4003798629841322004731025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-198073823447 : Int) * (-198073823447 : Int) * (4003798629841322004731025 : Int) = (39233239534913326961809 : Int) * 2000949432105 * 2000949432105 := rfl
  have hBridge8 : (q11EdgeS001G014082P07LogY * q11EdgeS001G014082P07LogY) = N3.frac (39233239534913326961809) (4003798629841322004731025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P07LogY ^ 2) = (q11EdgeS001G014082P07LogY * q11EdgeS001G014082P07LogY) := pow_two q11EdgeS001G014082P07LogY
  have hBridge10 : (q11EdgeS001G014082P07LogY ^ 2) = N3.frac (39233239534913326961809) (4003798629841322004731025) := hBridge9.trans hBridge8
  have hInt11 : (256973835357101756917916484438412178492508955431655213137440030691207958106054726660869249437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4003798629841322004731025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1028871489907833482087502489685042187228490289151396841714578391549440271253657034134332353590158906903277082228146494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2369281586845864022877935561764523525499222703502385228473697160411164558059815600563255361 : Int) * (39233239534913326961809 : Int) * (1028871489907833482087502489685042187228490289151396841714578391549440271253657034134332353590158906903277082228146494140625 : Int) = (92954592022383335500146841305317046534377631195944851020832786637093443180039875195824574463075860501984761508049 : Int) * 256973835357101756917916484438412178492508955431655213137440030691207958106054726660869249437890625 * 4003798629841322004731025 := rfl
  have hBridge15 : (q11EdgeS001G014082P07LogP4 * (q11EdgeS001G014082P07LogY ^ 2)) = N3.frac (92954592022383335500146841305317046534377631195944851020832786637093443180039875195824574463075860501984761508049) (1028871489907833482087502489685042187228490289151396841714578391549440271253657034134332353590158906903277082228146494140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1028871489907833482087502489685042187228490289151396841714578391549440271253657034134332353590158906903277082228146494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1028871489907833482087502489685042187228490289151396841714578391549440271253657034134332353590158906903277082228146494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92954592022383335500146841305317046534377631195944851020832786637093443180039875195824574463075860501984761508049 : Int) * 1028871489907833482087502489685042187228490289151396841714578391549440271253657034134332353590158906903277082228146494140625 = (92954592022383335500146841305317046534377631195944851020832786637093443180039875195824574463075860501984761508049 : Int) * 1028871489907833482087502489685042187228490289151396841714578391549440271253657034134332353590158906903277082228146494140625 := rfl
  have hBridge19 : (q11EdgeS001G014082P07LogP4 * (q11EdgeS001G014082P07LogY ^ 2)) = q11EdgeS001G014082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P07LogY ^ 2) 4 q11EdgeS001G014082P07LogP4 q11EdgeS001G014082P07LogP5 q11EdgeS001G014082P07LogP4_exact hBridge19
theorem q11EdgeS001G014082P07LogP6_exact : (q11EdgeS001G014082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G014082P07LogP6 := by
  have hBridge1 : q11EdgeS001G014082P07LogP6 = N3.frac (3646909774684308826365145197840489562539415456190755424127159752237775727007594799951311277157548671004438993788515533851727842269100641) (4119394261575783256442093547593088220252416258749800869173858737296153908370651567275105981714418993654038812449733622357816030894920673691650390625) := rfl
  have hBridge2 : q11EdgeS001G014082P07LogP5 = N3.frac (92954592022383335500146841305317046534377631195944851020832786637093443180039875195824574463075860501984761508049) (1028871489907833482087502489685042187228490289151396841714578391549440271253657034134332353590158906903277082228146494140625) := rfl
  have hBridge3 : q11EdgeS001G014082P07LogY = N3.frac (-198073823447) (2000949432105) := rfl
  have hInt4 : (2000949432105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2000949432105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4003798629841322004731025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-198073823447 : Int) * (-198073823447 : Int) * (4003798629841322004731025 : Int) = (39233239534913326961809 : Int) * 2000949432105 * 2000949432105 := rfl
  have hBridge8 : (q11EdgeS001G014082P07LogY * q11EdgeS001G014082P07LogY) = N3.frac (39233239534913326961809) (4003798629841322004731025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P07LogY ^ 2) = (q11EdgeS001G014082P07LogY * q11EdgeS001G014082P07LogY) := pow_two q11EdgeS001G014082P07LogY
  have hBridge10 : (q11EdgeS001G014082P07LogY ^ 2) = N3.frac (39233239534913326961809) (4003798629841322004731025) := hBridge9.trans hBridge8
  have hInt11 : (1028871489907833482087502489685042187228490289151396841714578391549440271253657034134332353590158906903277082228146494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4003798629841322004731025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4119394261575783256442093547593088220252416258749800869173858737296153908370651567275105981714418993654038812449733622357816030894920673691650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92954592022383335500146841305317046534377631195944851020832786637093443180039875195824574463075860501984761508049 : Int) * (39233239534913326961809 : Int) * (4119394261575783256442093547593088220252416258749800869173858737296153908370651567275105981714418993654038812449733622357816030894920673691650390625 : Int) = (3646909774684308826365145197840489562539415456190755424127159752237775727007594799951311277157548671004438993788515533851727842269100641 : Int) * 1028871489907833482087502489685042187228490289151396841714578391549440271253657034134332353590158906903277082228146494140625 * 4003798629841322004731025 := rfl
  have hBridge15 : (q11EdgeS001G014082P07LogP5 * (q11EdgeS001G014082P07LogY ^ 2)) = N3.frac (3646909774684308826365145197840489562539415456190755424127159752237775727007594799951311277157548671004438993788515533851727842269100641) (4119394261575783256442093547593088220252416258749800869173858737296153908370651567275105981714418993654038812449733622357816030894920673691650390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4119394261575783256442093547593088220252416258749800869173858737296153908370651567275105981714418993654038812449733622357816030894920673691650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4119394261575783256442093547593088220252416258749800869173858737296153908370651567275105981714418993654038812449733622357816030894920673691650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3646909774684308826365145197840489562539415456190755424127159752237775727007594799951311277157548671004438993788515533851727842269100641 : Int) * 4119394261575783256442093547593088220252416258749800869173858737296153908370651567275105981714418993654038812449733622357816030894920673691650390625 = (3646909774684308826365145197840489562539415456190755424127159752237775727007594799951311277157548671004438993788515533851727842269100641 : Int) * 4119394261575783256442093547593088220252416258749800869173858737296153908370651567275105981714418993654038812449733622357816030894920673691650390625 := rfl
  have hBridge19 : (q11EdgeS001G014082P07LogP5 * (q11EdgeS001G014082P07LogY ^ 2)) = q11EdgeS001G014082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P07LogY ^ 2) 5 q11EdgeS001G014082P07LogP5 q11EdgeS001G014082P07LogP6 q11EdgeS001G014082P07LogP5_exact hBridge19
def q11EdgeS001G014082P07LogPositive : QI := ⟨((271863510085 : Rat) / 549755813888), ((543727020173 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G014082P07LogPositive_exact : logPos q11EdgeS001G014082P07LogArgument q11EdgeS001G014082P07LogK = q11EdgeS001G014082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G014082P07LogArgument q11EdgeS001G014082P07LogK q11EdgeS001G014082P07LogDown q11EdgeS001G014082P07LogUp q11EdgeS001G014082P07LogY q11EdgeS001G014082P07LogH0 q11EdgeS001G014082P07LogP6 q11EdgeS001G014082P07LogPositive
    q11EdgeS001G014082P07LogDown_exact q11EdgeS001G014082P07LogUp_exact q11EdgeS001G014082P07LogY_exact q11EdgeS001G014082P07LogH0_exact q11EdgeS001G014082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P07LogDown = N3.frac (901437804329) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G014082P07LogUp = N3.frac (450718902165) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G014082P07LogY = N3.frac (-198073823447) (2000949432105) := rfl
  have hBridge7 : q11EdgeS001G014082P07LogH0 = N3.frac (26494468679973904063499232715577338876719581568469402852039507377006485559962561490663740941541123281383839761680833106877556) (26407701574301059373579230568582749472197917421552518937340845383102300295510530542781197075480745277184111777189093349609375) := rfl
  have hBridge8 : q11EdgeS001G014082P07LogP6 = N3.frac (3646909774684308826365145197840489562539415456190755424127159752237775727007594799951311277157548671004438993788515533851727842269100641) (4119394261575783256442093547593088220252416258749800869173858737296153908370651567275105981714418993654038812449733622357816030894920673691650390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (901437804329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 901437804328 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G014082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2000949432105 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2000949432104 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-198073823447 : Int) * 1 < (0 : Int) * 2000949432105 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198073823446 rfl
  have hBridge16 : q11EdgeS001G014082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G014082P07LogY) = N3.frac (198073823447) (2000949432105) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-198073823447) (2000949432105))
  have hInt18 : (2000949432105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26407701574301059373579230568582749472197917421552518937340845383102300295510530542781197075480745277184111777189093349609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (52840475468296019215863248447428508811093911350819198655104422648139158939420969770625293695455284082243709274095358631100711129833984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-198073823447 : Int) * (26494468679973904063499232715577338876719581568469402852039507377006485559962561490663740941541123281383839761680833106877556 : Int) * (52840475468296019215863248447428508811093911350819198655104422648139158939420969770625293695455284082243709274095358631100711129833984375 : Int) = (-5247860711639222218040862897925232187341443698120723842536391648062036688177979336631610962099362000926883978794107892775537508590855532 : Int) * 2000949432105 * 26407701574301059373579230568582749472197917421552518937340845383102300295510530542781197075480745277184111777189093349609375 := rfl
  have hBridge22 : (q11EdgeS001G014082P07LogY * q11EdgeS001G014082P07LogH0) = N3.frac (-5247860711639222218040862897925232187341443698120723842536391648062036688177979336631610962099362000926883978794107892775537508590855532) (52840475468296019215863248447428508811093911350819198655104422648139158939420969770625293695455284082243709274095358631100711129833984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (52840475468296019215863248447428508811093911350819198655104422648139158939420969770625293695455284082243709274095358631100711129833984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52840475468296019215863248447428508811093911350819198655104422648139158939420969770625293695455284082243709274095358631100711129833984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-5247860711639222218040862897925232187341443698120723842536391648062036688177979336631610962099362000926883978794107892775537508590855532 : Int) * (52840475468296019215863248447428508811093911350819198655104422648139158939420969770625293695455284082243709274095358631100711129833984375 : Int) = (-10495721423278444436081725795850464374682887396241447685072783296124073376355958673263221924198724001853767957588215785551075017181711064 : Int) * 1 * 52840475468296019215863248447428508811093911350819198655104422648139158939420969770625293695455284082243709274095358631100711129833984375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G014082P07LogY * q11EdgeS001G014082P07LogH0)) = N3.frac (-10495721423278444436081725795850464374682887396241447685072783296124073376355958673263221924198724001853767957588215785551075017181711064) (52840475468296019215863248447428508811093911350819198655104422648139158939420969770625293695455284082243709274095358631100711129833984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2000949432105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4119394261575783256442093547593088220252416258749800869173858737296153908370651567275105981714418993654038812449733622357816030894920673691650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8242699608316659329398374666873674663937237472699482786455268040904231546154931459387951516415155199642074560610923095515396518127256656952331863001295166015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (198073823447 : Int) * (3646909774684308826365145197840489562539415456190755424127159752237775727007594799951311277157548671004438993788515533851727842269100641 : Int) * (8242699608316659329398374666873674663937237472699482786455268040904231546154931459387951516415155199642074560610923095515396518127256656952331863001295166015625 : Int) = (722357362837958336634673548671577015278478442048110653032120644842309452515284402033671314107844379463842737408948755508364092505504104228908529527 : Int) * 2000949432105 * 4119394261575783256442093547593088220252416258749800869173858737296153908370651567275105981714418993654038812449733622357816030894920673691650390625 := rfl
  have hBridge32 : ((-q11EdgeS001G014082P07LogY) * q11EdgeS001G014082P07LogP6) = N3.frac (722357362837958336634673548671577015278478442048110653032120644842309452515284402033671314107844379463842737408948755508364092505504104228908529527) (8242699608316659329398374666873674663937237472699482786455268040904231546154931459387951516415155199642074560610923095515396518127256656952331863001295166015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2000949432105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2000949432105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4003798629841322004731025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-198073823447 : Int) * (-198073823447 : Int) * (4003798629841322004731025 : Int) = (39233239534913326961809 : Int) * 2000949432105 * 2000949432105 := rfl
  have hBridge37 : (q11EdgeS001G014082P07LogY * q11EdgeS001G014082P07LogY) = N3.frac (39233239534913326961809) (4003798629841322004731025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G014082P07LogY ^ 2) = (q11EdgeS001G014082P07LogY * q11EdgeS001G014082P07LogY) := pow_two q11EdgeS001G014082P07LogY
  have hBridge39 : (q11EdgeS001G014082P07LogY ^ 2) = N3.frac (39233239534913326961809) (4003798629841322004731025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4003798629841322004731025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4003798629841322004731025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4003798629841322004731025 - (39233239534913326961809 : Int) * 1) * (4003798629841322004731025 : Int) = (3964565390306408677769216 : Int) * 1 * 4003798629841322004731025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G014082P07LogY ^ 2)) = N3.frac (3964565390306408677769216) (4003798629841322004731025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8242699608316659329398374666873674663937237472699482786455268040904231546154931459387951516415155199642074560610923095515396518127256656952331863001295166015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4003798629841322004731025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8161929360348359231646376037835051686439791179317398932556717474278719100834575707808662018953525322810007419097789675559286619456087515639928009523200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3964565390306408677769216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (722357362837958336634673548671577015278478442048110653032120644842309452515284402033671314107844379463842737408948755508364092505504104228908529527 : Int) * 4003798629841322004731025 * (8161929360348359231646376037835051686439791179317398932556717474278719100834575707808662018953525322810007419097789675559286619456087515639928009523200000000000 : Int) = (722357362837958336634673548671577015278478442048110653032120644842309452515284402033671314107844379463842737408948755508364092505504104228908529527 : Int) * 8242699608316659329398374666873674663937237472699482786455268040904231546154931459387951516415155199642074560610923095515396518127256656952331863001295166015625 * (3964565390306408677769216 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G014082P07LogY) * q11EdgeS001G014082P07LogP6) / ((1 : Rat) - (q11EdgeS001G014082P07LogY ^ 2))) = N3.frac (722357362837958336634673548671577015278478442048110653032120644842309452515284402033671314107844379463842737408948755508364092505504104228908529527) (8161929360348359231646376037835051686439791179317398932556717474278719100834575707808662018953525322810007419097789675559286619456087515639928009523200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8161929360348359231646376037835051686439791179317398932556717474278719100834575707808662018953525322810007419097789675559286619456087515639928009523200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4080964680174179615823188018917525843219895589658699466278358737139359550417287853904331009476762661405003709548894837779643309728043757819964004761600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (722357362837958336634673548671577015278478442048110653032120644842309452515284402033671314107844379463842737408948755508364092505504104228908529527 : Int) * (4080964680174179615823188018917525843219895589658699466278358737139359550417287853904331009476762661405003709548894837779643309728043757819964004761600000000000 : Int) = (722357362837958336634673548671577015278478442048110653032120644842309452515284402033671314107844379463842737408948755508364092505504104228908529527 : Int) * 1 * 8161929360348359231646376037835051686439791179317398932556717474278719100834575707808662018953525322810007419097789675559286619456087515639928009523200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G014082P07LogY) * q11EdgeS001G014082P07LogP6) / ((1 : Rat) - (q11EdgeS001G014082P07LogY ^ 2)))) = N3.frac (722357362837958336634673548671577015278478442048110653032120644842309452515284402033671314107844379463842737408948755508364092505504104228908529527) (4080964680174179615823188018917525843219895589658699466278358737139359550417287853904331009476762661405003709548894837779643309728043757819964004761600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G014082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G014082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G014082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G014082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((450718902165 : Int) * 1099511627776 - (901437804329 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G014082P07LogUp - q11EdgeS001G014082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (901437804329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (901437804329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (901437804329 : Int) = (1 : Int) * 1099511627776 * (901437804329 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G014082P07LogUp - q11EdgeS001G014082P07LogDown) / q11EdgeS001G014082P07LogDown) = N3.frac (1) (901437804329) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (52840475468296019215863248447428508811093911350819198655104422648139158939420969770625293695455284082243709274095358631100711129833984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4080964680174179615823188018917525843219895589658699466278358737139359550417287853904331009476762661405003709548894837779643309728043757819964004761600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (62846856074682366083677095491329897985586392080743971780686724551946137076426232950126697545942144985637057127052980501806506969811873870427445673328640000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-10495721423278444436081725795850464374682887396241447685072783296124073376355958673263221924198724001853767957588215785551075017181711064 : Int) * 4080964680174179615823188018917525843219895589658699466278358737139359550417287853904331009476762661405003709548894837779643309728043757819964004761600000000000 - (722357362837958336634673548671577015278478442048110653032120644842309452515284402033671314107844379463842737408948755508364092505504104228908529527 : Int) * 52840475468296019215863248447428508811093911350819198655104422648139158939420969770625293695455284082243709274095358631100711129833984375) * (62846856074682366083677095491329897985586392080743971780686724551946137076426232950126697545942144985637057127052980501806506969811873870427445673328640000000000 : Int) = (-12483292170319296683748242352675770349336778665556044428545610390832319074345161776559100061284043199019974435809492911478197622830128196311184074045010007096463 : Int) * 52840475468296019215863248447428508811093911350819198655104422648139158939420969770625293695455284082243709274095358631100711129833984375 * 4080964680174179615823188018917525843219895589658699466278358737139359550417287853904331009476762661405003709548894837779643309728043757819964004761600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G014082P07LogY * q11EdgeS001G014082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G014082P07LogY) * q11EdgeS001G014082P07LogP6) / ((1 : Rat) - (q11EdgeS001G014082P07LogY ^ 2))))) = N3.frac (-12483292170319296683748242352675770349336778665556044428545610390832319074345161776559100061284043199019974435809492911478197622830128196311184074045010007096463) (62846856074682366083677095491329897985586392080743971780686724551946137076426232950126697545942144985637057127052980501806506969811873870427445673328640000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G014082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (62846856074682366083677095491329897985586392080743971780686724551946137076426232950126697545942144985637057127052980501806506969811873870427445673328640000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (3068694144271599906429545678287592675077460550817576747103843972262994974434874655767905153610456298126809430031883813564770848135345403829465120768000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-12483292170319296683748242352675770349336778665556044428545610390832319074345161776559100061284043199019974435809492911478197622830128196311184074045010007096463 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 62846856074682366083677095491329897985586392080743971780686724551946137076426232950126697545942144985637057127052980501806506969811873870427445673328640000000000) * (3068694144271599906429545678287592675077460550817576747103843972262994974434874655767905153610456298126809430031883813564770848135345403829465120768000000000000000000000 : Int) = (1517520943598801612964055857150805695169369385739657677396183248148440126760588695586996277892240694709005916116669883193991886590890125984695414144678293737290050250381 : Int) * 62846856074682366083677095491329897985586392080743971780686724551946137076426232950126697545942144985637057127052980501806506969811873870427445673328640000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G014082P07LogY * q11EdgeS001G014082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G014082P07LogY) * q11EdgeS001G014082P07LogP6) / ((1 : Rat) - (q11EdgeS001G014082P07LogY ^ 2))))) + ((q11EdgeS001G014082P07LogK : Rat) * L2.lo)) = N3.frac (1517520943598801612964055857150805695169369385739657677396183248148440126760588695586996277892240694709005916116669883193991886590890125984695414144678293737290050250381) (3068694144271599906429545678287592675077460550817576747103843972262994974434874655767905153610456298126809430031883813564770848135345403829465120768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (52840475468296019215863248447428508811093911350819198655104422648139158939420969770625293695455284082243709274095358631100711129833984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4080964680174179615823188018917525843219895589658699466278358737139359550417287853904331009476762661405003709548894837779643309728043757819964004761600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (314234280373411830418385477456649489927931960403719858903433622759730685382131164750633487729710724928185285635264902509032534849059369352137228366643200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-10495721423278444436081725795850464374682887396241447685072783296124073376355958673263221924198724001853767957588215785551075017181711064 : Int) * 4080964680174179615823188018917525843219895589658699466278358737139359550417287853904331009476762661405003709548894837779643309728043757819964004761600000000000 + (722357362837958336634673548671577015278478442048110653032120644842309452515284402033671314107844379463842737408948755508364092505504104228908529527 : Int) * 52840475468296019215863248447428508811093911350819198655104422648139158939420969770625293695455284082243709274095358631100711129833984375) * (314234280373411830418385477456649489927931960403719858903433622759730685382131164750633487729710724928185285635264902509032534849059369352137228366643200000000000 : Int) = (-62416460851485240384864166179537112020188470467427336462652642913594648792420093227108146508507030612727264144610032775830010005802352911310072738173798121935157 : Int) * 52840475468296019215863248447428508811093911350819198655104422648139158939420969770625293695455284082243709274095358631100711129833984375 * 4080964680174179615823188018917525843219895589658699466278358737139359550417287853904331009476762661405003709548894837779643309728043757819964004761600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G014082P07LogY * q11EdgeS001G014082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G014082P07LogY) * q11EdgeS001G014082P07LogP6) / ((1 : Rat) - (q11EdgeS001G014082P07LogY ^ 2))))) = N3.frac (-62416460851485240384864166179537112020188470467427336462652642913594648792420093227108146508507030612727264144610032775830010005802352911310072738173798121935157) (314234280373411830418385477456649489927931960403719858903433622759730685382131164750633487729710724928185285635264902509032534849059369352137228366643200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (314234280373411830418385477456649489927931960403719858903433622759730685382131164750633487729710724928185285635264902509032534849059369352137228366643200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (901437804329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (314234280373411830418385477456649489927931960403719858903433622759730685382131164750633487729710724928185285635264902509032534849059369352137228366643200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-62416460851485240384864166179537112020188470467427336462652642913594648792420093227108146508507030612727264144610032775830010005802352911310072738173798121935157 : Int) * 901437804329 + (1 : Int) * 314234280373411830418385477456649489927931960403719858903433622759730685382131164750633487729710724928185285635264902509032534849059369352137228366643200000000000) * (314234280373411830418385477456649489927931960403719858903433622759730685382131164750633487729710724928185285635264902509032534849059369352137228366643200000000000 : Int) = (-62416460851136648081696542467722783367659787120521691112913391752968574149877420224251044515022578376604575485721903077576229835092384707352343192752998121935157 : Int) * 314234280373411830418385477456649489927931960403719858903433622759730685382131164750633487729710724928185285635264902509032534849059369352137228366643200000000000 * 901437804329 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G014082P07LogY * q11EdgeS001G014082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G014082P07LogY) * q11EdgeS001G014082P07LogP6) / ((1 : Rat) - (q11EdgeS001G014082P07LogY ^ 2))))) + ((q11EdgeS001G014082P07LogUp - q11EdgeS001G014082P07LogDown) / q11EdgeS001G014082P07LogDown)) = N3.frac (-62416460851136648081696542467722783367659787120521691112913391752968574149877420224251044515022578376604575485721903077576229835092384707352343192752998121935157) (314234280373411830418385477456649489927931960403719858903433622759730685382131164750633487729710724928185285635264902509032534849059369352137228366643200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G014082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (314234280373411830418385477456649489927931960403719858903433622759730685382131164750633487729710724928185285635264902509032534849059369352137228366643200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (3068694144271599906429545678287592675077460550817576747103843972262994974434874655767905153610456298126809430031883813564770848135345403829465120768000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-62416460851136648081696542467722783367659787120521691112913391752968574149877420224251044515022578376604575485721903077576229835092384707352343192752998121935157 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 314234280373411830418385477456649489927931960403719858903433622759730685382131164750633487729710724928185285635264902509032534849059369352137228366643200000000000) * (3068694144271599906429545678287592675077460550817576747103843972262994974434874655767905153610456298126809430031883813564770848135345403829465120768000000000000000000000 : Int) = (1517520943603292192430451399885468587839706218598204362159294499726533301377305710052857473954543124232891953041037775818434694839850293726029493366564146109353480214899 : Int) * 314234280373411830418385477456649489927931960403719858903433622759730685382131164750633487729710724928185285635264902509032534849059369352137228366643200000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G014082P07LogY * q11EdgeS001G014082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G014082P07LogY) * q11EdgeS001G014082P07LogP6) / ((1 : Rat) - (q11EdgeS001G014082P07LogY ^ 2))))) + ((q11EdgeS001G014082P07LogUp - q11EdgeS001G014082P07LogDown) / q11EdgeS001G014082P07LogDown)) + ((q11EdgeS001G014082P07LogK : Rat) * L2.hi)) = N3.frac (1517520943603292192430451399885468587839706218598204362159294499726533301377305710052857473954543124232891953041037775818434694839850293726029493366564146109353480214899) (3068694144271599906429545678287592675077460550817576747103843972262994974434874655767905153610456298126809430031883813564770848135345403829465120768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3068694144271599906429545678287592675077460550817576747103843972262994974434874655767905153610456298126809430031883813564770848135345403829465120768000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (543727020170 : Int) * 3068694144271599906429545678287592675077460550817576747103843972262994974434874655767905153610456298126809430031883813564770848135345403829465120768000000000000000000000 ≤ (1517520943598801612964055857150805695169369385739657677396183248148440126760588695586996277892240694709005916116669883193991886590890125984695414144678293737290050250381 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2564756671615703972655065902977944103264392667838163830099952840650928220745253027951288624988921295561521957833126663371832516297792709643863624382049661845249674182656 rfl
  have hInt115 : (1517520943598801612964055857150805695169369385739657677396183248148440126760588695586996277892240694709005916116669883193991886590890125984695414144678293737290050250381 : Int) * 1099511627776 < ((543727020170 : Int)+1) * 3068694144271599906429545678287592675077460550817576747103843972262994974434874655767905153610456298126809430031883813564770848135345403829465120768000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 503937472655895933774479775309648571813067882979412917003891131612066753689621627816616528621535002565287472198757150192938331837552694185601496385950338154750325817343 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G014082P07LogY * q11EdgeS001G014082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G014082P07LogY) * q11EdgeS001G014082P07LogP6) / ((1 : Rat) - (q11EdgeS001G014082P07LogY ^ 2))))) + ((q11EdgeS001G014082P07LogK : Rat) * L2.lo))) = N3.frac (543727020170) 1099511627776 := root129_rdn_cert (543727020170 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3068694144271599906429545678287592675077460550817576747103843972262994974434874655767905153610456298126809430031883813564770848135345403829465120768000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((543727020173 : Int)-1) * 3068694144271599906429545678287592675077460550817576747103843972262994974434874655767905153610456298126809430031883813564770848135345403829465120768000000000000000000000 < (1517520943603292192430451399885468587839706218598204362159294499726533301377305710052857473954543124232891953041037775818434694839850293726029493366564146109353480214899 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1364812721826548843456142124989589199618580083779799516702140101146867748389486580551904113975465831137285317141255779073125112687340665062786408918742330054209777434623 rfl
  have hInt119 : (1517520943603292192430451399885468587839706218598204362159294499726533301377305710052857473954543124232891953041037775818434694839850293726029493366564146109353480214899 : Int) * 1099511627776 ≤ (543727020173 : Int) * 3068694144271599906429545678287592675077460550817576747103843972262994974434874655767905153610456298126809430031883813564770848135345403829465120768000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1703881422445051062973403553298003475458880467037777230401703871116127226045388075216001039634990466989524112890628034491645735448004738766678711849257669945790222565376 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G014082P07LogY * q11EdgeS001G014082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G014082P07LogY) * q11EdgeS001G014082P07LogP6) / ((1 : Rat) - (q11EdgeS001G014082P07LogY ^ 2))))) + ((q11EdgeS001G014082P07LogUp - q11EdgeS001G014082P07LogDown) / q11EdgeS001G014082P07LogDown)) + ((q11EdgeS001G014082P07LogK : Rat) * L2.hi))) = N3.frac (543727020173) 1099511627776 := root129_rup_cert (543727020173 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G014082P07LogPositive.lo = N3.frac (271863510085) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G014082P07LogPositive.hi = N3.frac (543727020173) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (543727020170 : Int) * 549755813888 = (271863510085 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G014082P07LogY * q11EdgeS001G014082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G014082P07LogY) * q11EdgeS001G014082P07LogP6) / ((1 : Rat) - (q11EdgeS001G014082P07LogY ^ 2))))) + ((q11EdgeS001G014082P07LogK : Rat) * L2.lo))) = q11EdgeS001G014082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (543727020173 : Int) * 1099511627776 = (543727020173 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G014082P07LogY * q11EdgeS001G014082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G014082P07LogY) * q11EdgeS001G014082P07LogP6) / ((1 : Rat) - (q11EdgeS001G014082P07LogY ^ 2))))) + ((q11EdgeS001G014082P07LogUp - q11EdgeS001G014082P07LogDown) / q11EdgeS001G014082P07LogDown)) + ((q11EdgeS001G014082P07LogK : Rat) * L2.hi))) = q11EdgeS001G014082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G014082P07LogValue : QI := ⟨((271863510085 : Rat) / 549755813888), ((543727020173 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G014082P07LogValue_exact : logI q11EdgeS001G014082P07LogArgument = q11EdgeS001G014082P07LogValue := by
  refine q11LogI082_exact q11EdgeS001G014082P07LogArgument q11EdgeS001G014082P07LogK q11EdgeS001G014082P07LogPositive q11EdgeS001G014082P07LogValue q11EdgeS001G014082P07LogK_exact q11EdgeS001G014082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P07LogArgument = N3.frac (4017206299840910355740941862755620889) (2449955513645931154404716974031640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2449955513645931154404716974031640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2449955513645931154404716974031640624 rfl
  have hInt7 : (0 : Int) * 2449955513645931154404716974031640625 < (4017206299840910355740941862755620889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4017206299840910355740941862755620888 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G014082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G014082P07LogPositive.lo = N3.frac (271863510085) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G014082P07LogPositive.hi = N3.frac (543727020173) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G014082P07LogValue.lo = N3.frac (271863510085) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G014082P07LogValue.hi = N3.frac (543727020173) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (271863510085 : Int) * 549755813888 = (271863510085 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G014082P07LogPositive.lo = q11EdgeS001G014082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (543727020173 : Int) * 1099511627776 = (543727020173 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G014082P07LogPositive.hi = q11EdgeS001G014082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G014082P07AtanMagnitude : Rat := ((1998701902060764667 : Rat) / 149656294687500000)
def q11EdgeS001G014082P07AtanReduced : Rat := ((149656294687500000 : Rat) / 1998701902060764667)
def q11EdgeS001G014082P07AtanRatio : Rat := ((149656294687500000 : Rat) / 1998701902060764667)
def q11EdgeS001G014082P07AtanDown : Rat := ((82327852897 : Rat) / 1099511627776)
def q11EdgeS001G014082P07AtanUp : Rat := ((41163926449 : Rat) / 549755813888)
def q11EdgeS001G014082P07AtanIndex : Nat := 0
theorem q11EdgeS001G014082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G014082P07AtanArgument = q11EdgeS001G014082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS001G014082P07AtanArgument = N3.frac (1998701902060764667) (149656294687500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (149656294687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 149656294687499999 rfl
  have hInt5 : (0 : Int) * 149656294687500000 ≤ (1998701902060764667 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1998701902060764667 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G014082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G014082P07AtanMagnitude = N3.frac (1998701902060764667) (149656294687500000) := rfl
  have hInt8 : (149656294687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (149656294687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1998701902060764667 : Int) * 149656294687500000 = (1998701902060764667 : Int) * 149656294687500000 := rfl
  have hBridge11 : q11EdgeS001G014082P07AtanArgument = q11EdgeS001G014082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G014082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS001G014082P07AtanMagnitude = q11EdgeS001G014082P07AtanReduced := by
  have hBridge1 : q11EdgeS001G014082P07AtanMagnitude = N3.frac (1998701902060764667) (149656294687500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (149656294687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 149656294687499999 rfl
  have hInt5 : (1 : Int) * 149656294687500000 < (1998701902060764667 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1849045607373264666 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G014082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (149656294687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1998701902060764667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1998701902060764667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 149656294687500000 * (1998701902060764667 : Int) = (149656294687500000 : Int) * 1 * (1998701902060764667 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G014082P07AtanMagnitude) = N3.frac (149656294687500000) (1998701902060764667) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G014082P07AtanReduced = N3.frac (149656294687500000) (1998701902060764667) := rfl
  have hInt14 : (1998701902060764667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1998701902060764667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (149656294687500000 : Int) * 1998701902060764667 = (149656294687500000 : Int) * 1998701902060764667 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G014082P07AtanMagnitude) = q11EdgeS001G014082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G014082P07AtanIndex_exact : atIdx q11EdgeS001G014082P07AtanReduced = q11EdgeS001G014082P07AtanIndex := by
  have hBridge1 : q11EdgeS001G014082P07AtanReduced = N3.frac (149656294687500000) (1998701902060764667) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1998701902060764667 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1998701902060764666 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (149656294687500000 : Int) * 8 < (1 : Int) * 1998701902060764667 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 801451544560764666 rfl
  have hBridge13 : q11EdgeS001G014082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G014082P07AtanIndex]
theorem q11EdgeS001G014082P07AtanRatio_exact : (q11EdgeS001G014082P07AtanReduced - (q11EdgeS001G014082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS001G014082P07AtanReduced * ((q11EdgeS001G014082P07AtanIndex : Rat) / 4)) = q11EdgeS001G014082P07AtanRatio := by
  have hBridge1 : q11EdgeS001G014082P07AtanReduced = N3.frac (149656294687500000) (1998701902060764667) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G014082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G014082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G014082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G014082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1998701902060764667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1998701902060764667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((149656294687500000 : Int) * 1 - (0 : Int) * 1998701902060764667) * (1998701902060764667 : Int) = (149656294687500000 : Int) * 1998701902060764667 * 1 := rfl
  have hBridge16 : (q11EdgeS001G014082P07AtanReduced - ((q11EdgeS001G014082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (149656294687500000) (1998701902060764667) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1998701902060764667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (149656294687500000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1998701902060764667 * 1 := rfl
  have hBridge22 : (q11EdgeS001G014082P07AtanReduced * ((q11EdgeS001G014082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G014082P07AtanReduced * ((q11EdgeS001G014082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1998701902060764667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1998701902060764667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (149656294687500000 : Int) * 1 * (1998701902060764667 : Int) = (149656294687500000 : Int) * 1998701902060764667 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G014082P07AtanReduced - ((q11EdgeS001G014082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G014082P07AtanReduced * ((q11EdgeS001G014082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (149656294687500000) (1998701902060764667) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G014082P07AtanRatio = N3.frac (149656294687500000) (1998701902060764667) := rfl
  have hInt35 : (1998701902060764667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1998701902060764667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (149656294687500000 : Int) * 1998701902060764667 = (149656294687500000 : Int) * 1998701902060764667 := rfl
  have hBridge38 : ((q11EdgeS001G014082P07AtanReduced - ((q11EdgeS001G014082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G014082P07AtanReduced * ((q11EdgeS001G014082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G014082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G014082P07AtanDown_exact : rdn q11EdgeS001G014082P07AtanRatio = q11EdgeS001G014082P07AtanDown := by
  have hBridge1 : q11EdgeS001G014082P07AtanRatio = N3.frac (149656294687500000) (1998701902060764667) := rfl
  have hInt2 : 0 < (1998701902060764667 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (82327852897 : Int) * 1998701902060764667 ≤ (149656294687500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 965131579888809701 rfl
  have hInt4 : (149656294687500000 : Int) * 1099511627776 < ((82327852897 : Int)+1) * 1998701902060764667 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1033570322171954965 rfl
  have hBridge5 : (rdn q11EdgeS001G014082P07AtanRatio) = N3.frac (82327852897) 1099511627776 := root129_rdn_cert (82327852897 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G014082P07AtanDown = N3.frac (82327852897) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (82327852897 : Int) * 1099511627776 = (82327852897 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G014082P07AtanRatio) = q11EdgeS001G014082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G014082P07AtanUp_exact : rup q11EdgeS001G014082P07AtanRatio = q11EdgeS001G014082P07AtanUp := by
  have hBridge1 : q11EdgeS001G014082P07AtanRatio = N3.frac (149656294687500000) (1998701902060764667) := rfl
  have hInt2 : 0 < (1998701902060764667 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((82327852898 : Int)-1) * 1998701902060764667 < (149656294687500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 965131579888809700 rfl
  have hInt4 : (149656294687500000 : Int) * 1099511627776 ≤ (82327852898 : Int) * 1998701902060764667 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1033570322171954966 rfl
  have hBridge5 : (rup q11EdgeS001G014082P07AtanRatio) = N3.frac (82327852898) 1099511627776 := root129_rup_cert (82327852898 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G014082P07AtanUp = N3.frac (41163926449) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (82327852898 : Int) * 549755813888 = (41163926449 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G014082P07AtanRatio) = q11EdgeS001G014082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G014082P07AtanH0 : Rat := ((8930830393615906969678846772745094659399313464978127940743134971347609907824669377540172520755993799277737739197650337514373 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G014082P07AtanH1 : Rat := ((2458799116772852032439338891552626650135077894153188631897668970587266146717534265076207652884539963 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G014082P07AtanH2 : Rat := ((1219542891179932818757743597600485029526498633691783555965606436388721604613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G014082P07AtanH3 : Rat := ((144060622253551535021419887340141122452024147552959 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G014082P07AtanH4 : Rat := ((13237183137497250280134455 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G014082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G014082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G014082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G014082P07AtanP1 : Rat := ((6777875362630071292609 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G014082P07AtanP2 : Rat := ((45939594431347720425353057432685976098026881 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G014082P07AtanP3 : Rat := ((311372845265449334371157124642721003069539961510476597006098622529 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G014082P07AtanP4 : Rat := ((2110446336516714484393309446381095361035640227503265731989124914952723369050981398588161 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G014082P07AtanP5 : Rat := ((14304342228429531656188960507983771750168627633239478950448846485521611613787309748673751222217739248914202049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G014082P07AtanP6 : Rat := ((96953048768701453963470308802137673763320948911710202050559650311896172441487674886902067324534539210567579888020100822751226355841 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G014082P07AtanH6_exact : hsum (-q11EdgeS001G014082P07AtanDown ^ 2) 6 0 = q11EdgeS001G014082P07AtanH6 := by
  have hBridge1 : q11EdgeS001G014082P07AtanDown = N3.frac (82327852897) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82327852897 : Int) * (82327852897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6777875362630071292609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G014082P07AtanDown * q11EdgeS001G014082P07AtanDown) = N3.frac (6777875362630071292609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P07AtanDown ^ 2) = (q11EdgeS001G014082P07AtanDown * q11EdgeS001G014082P07AtanDown) := pow_two q11EdgeS001G014082P07AtanDown
  have hBridge8 : (q11EdgeS001G014082P07AtanDown ^ 2) = N3.frac (6777875362630071292609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P07AtanDown ^ 2)) = N3.frac (-6777875362630071292609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6777875362630071292609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G014082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G014082P07AtanH5_exact : hsum (-q11EdgeS001G014082P07AtanDown ^ 2) 5 1 = q11EdgeS001G014082P07AtanH5 := by
  have hBridge1 : q11EdgeS001G014082P07AtanDown = N3.frac (82327852897) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82327852897 : Int) * (82327852897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6777875362630071292609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G014082P07AtanDown * q11EdgeS001G014082P07AtanDown) = N3.frac (6777875362630071292609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P07AtanDown ^ 2) = (q11EdgeS001G014082P07AtanDown * q11EdgeS001G014082P07AtanDown) := pow_two q11EdgeS001G014082P07AtanDown
  have hBridge8 : (q11EdgeS001G014082P07AtanDown ^ 2) = N3.frac (6777875362630071292609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P07AtanDown ^ 2)) = N3.frac (-6777875362630071292609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6777875362630071292609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6777875362630071292609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G014082P07AtanDown ^ 2)) * q11EdgeS001G014082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G014082P07AtanDown ^ 2)) * q11EdgeS001G014082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G014082P07AtanDown ^ 2)) * q11EdgeS001G014082P07AtanH6)) = q11EdgeS001G014082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082P07AtanDown ^ 2) 5 0 q11EdgeS001G014082P07AtanH6 q11EdgeS001G014082P07AtanH5 q11EdgeS001G014082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_01203b93aa43ade1 : q11EdgeS001G014082P07AtanH4 = N3.frac (13237183137497250280134455) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G014082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P07AtanH4_exact : hsum (-q11EdgeS001G014082P07AtanDown ^ 2) 4 2 = q11EdgeS001G014082P07AtanH4 := by
  have hBridge1 : q11EdgeS001G014082P07AtanDown = N3.frac (82327852897) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82327852897 : Int) * (82327852897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6777875362630071292609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G014082P07AtanDown * q11EdgeS001G014082P07AtanDown) = N3.frac (6777875362630071292609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P07AtanDown ^ 2) = (q11EdgeS001G014082P07AtanDown * q11EdgeS001G014082P07AtanDown) := pow_two q11EdgeS001G014082P07AtanDown
  have hBridge8 : (q11EdgeS001G014082P07AtanDown ^ 2) = N3.frac (6777875362630071292609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P07AtanDown ^ 2)) = N3.frac (-6777875362630071292609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6777875362630071292609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P07AtanH4 = N3.frac (13237183137497250280134455) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_01203b93aa43ade1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6777875362630071292609 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6777875362630071292609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G014082P07AtanDown ^ 2)) * q11EdgeS001G014082P07AtanH5) = N3.frac (-6777875362630071292609) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6777875362630071292609 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13237183137497250280134455 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G014082P07AtanDown ^ 2)) * q11EdgeS001G014082P07AtanH5)) = N3.frac (13237183137497250280134455) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13237183137497250280134455 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13237183137497250280134455 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G014082P07AtanDown ^ 2)) * q11EdgeS001G014082P07AtanH5)) = q11EdgeS001G014082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082P07AtanDown ^ 2) 4 1 q11EdgeS001G014082P07AtanH5 q11EdgeS001G014082P07AtanH4 q11EdgeS001G014082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_50833786d634548e : q11EdgeS001G014082P07AtanH3 = N3.frac (144060622253551535021419887340141122452024147552959) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G014082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P07AtanH3_exact : hsum (-q11EdgeS001G014082P07AtanDown ^ 2) 3 3 = q11EdgeS001G014082P07AtanH3 := by
  have hBridge1 : q11EdgeS001G014082P07AtanDown = N3.frac (82327852897) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82327852897 : Int) * (82327852897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6777875362630071292609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G014082P07AtanDown * q11EdgeS001G014082P07AtanDown) = N3.frac (6777875362630071292609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P07AtanDown ^ 2) = (q11EdgeS001G014082P07AtanDown * q11EdgeS001G014082P07AtanDown) := pow_two q11EdgeS001G014082P07AtanDown
  have hBridge8 : (q11EdgeS001G014082P07AtanDown ^ 2) = N3.frac (6777875362630071292609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P07AtanDown ^ 2)) = N3.frac (-6777875362630071292609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6777875362630071292609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P07AtanH3 = N3.frac (144060622253551535021419887340141122452024147552959) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_50833786d634548e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082P07AtanH4 = N3.frac (13237183137497250280134455) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_01203b93aa43ade1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6777875362630071292609 : Int) * (13237183137497250280134455 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-89719977458264840106415871252985213416167743095 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082P07AtanDown ^ 2)) * q11EdgeS001G014082P07AtanH4) = N3.frac (-89719977458264840106415871252985213416167743095) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-89719977458264840106415871252985213416167743095 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144060622253551535021419887340141122452024147552959 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G014082P07AtanDown ^ 2)) * q11EdgeS001G014082P07AtanH4)) = N3.frac (144060622253551535021419887340141122452024147552959) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144060622253551535021419887340141122452024147552959 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144060622253551535021419887340141122452024147552959 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G014082P07AtanDown ^ 2)) * q11EdgeS001G014082P07AtanH4)) = q11EdgeS001G014082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082P07AtanDown ^ 2) 3 2 q11EdgeS001G014082P07AtanH4 q11EdgeS001G014082P07AtanH3 q11EdgeS001G014082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b76d7f7d941d295e : q11EdgeS001G014082P07AtanH2 = N3.frac (1219542891179932818757743597600485029526498633691783555965606436388721604613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G014082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P07AtanH2_exact : hsum (-q11EdgeS001G014082P07AtanDown ^ 2) 2 4 = q11EdgeS001G014082P07AtanH2 := by
  have hBridge1 : q11EdgeS001G014082P07AtanDown = N3.frac (82327852897) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82327852897 : Int) * (82327852897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6777875362630071292609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G014082P07AtanDown * q11EdgeS001G014082P07AtanDown) = N3.frac (6777875362630071292609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P07AtanDown ^ 2) = (q11EdgeS001G014082P07AtanDown * q11EdgeS001G014082P07AtanDown) := pow_two q11EdgeS001G014082P07AtanDown
  have hBridge8 : (q11EdgeS001G014082P07AtanDown ^ 2) = N3.frac (6777875362630071292609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P07AtanDown ^ 2)) = N3.frac (-6777875362630071292609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6777875362630071292609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P07AtanH2 = N3.frac (1219542891179932818757743597600485029526498633691783555965606436388721604613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b76d7f7d941d295e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082P07AtanH3 = N3.frac (144060622253551535021419887340141122452024147552959) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_50833786d634548e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6777875362630071292609 : Int) * (144060622253551535021419887340141122452024147552959 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-976424942297504328696314082871500388389541368604076402533332221412780031 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082P07AtanDown ^ 2)) * q11EdgeS001G014082P07AtanH3) = N3.frac (-976424942297504328696314082871500388389541368604076402533332221412780031) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-976424942297504328696314082871500388389541368604076402533332221412780031 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1219542891179932818757743597600485029526498633691783555965606436388721604613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G014082P07AtanDown ^ 2)) * q11EdgeS001G014082P07AtanH3)) = N3.frac (1219542891179932818757743597600485029526498633691783555965606436388721604613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1219542891179932818757743597600485029526498633691783555965606436388721604613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1219542891179932818757743597600485029526498633691783555965606436388721604613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G014082P07AtanDown ^ 2)) * q11EdgeS001G014082P07AtanH3)) = q11EdgeS001G014082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082P07AtanDown ^ 2) 2 3 q11EdgeS001G014082P07AtanH3 q11EdgeS001G014082P07AtanH2 q11EdgeS001G014082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0901b448496ebd58 : q11EdgeS001G014082P07AtanH1 = N3.frac (2458799116772852032439338891552626650135077894153188631897668970587266146717534265076207652884539963) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G014082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P07AtanH1_exact : hsum (-q11EdgeS001G014082P07AtanDown ^ 2) 1 5 = q11EdgeS001G014082P07AtanH1 := by
  have hBridge1 : q11EdgeS001G014082P07AtanDown = N3.frac (82327852897) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82327852897 : Int) * (82327852897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6777875362630071292609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G014082P07AtanDown * q11EdgeS001G014082P07AtanDown) = N3.frac (6777875362630071292609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P07AtanDown ^ 2) = (q11EdgeS001G014082P07AtanDown * q11EdgeS001G014082P07AtanDown) := pow_two q11EdgeS001G014082P07AtanDown
  have hBridge8 : (q11EdgeS001G014082P07AtanDown ^ 2) = N3.frac (6777875362630071292609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P07AtanDown ^ 2)) = N3.frac (-6777875362630071292609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6777875362630071292609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P07AtanH1 = N3.frac (2458799116772852032439338891552626650135077894153188631897668970587266146717534265076207652884539963) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0901b448496ebd58
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082P07AtanH2 = N3.frac (1219542891179932818757743597600485029526498633691783555965606436388721604613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b76d7f7d941d295e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6777875362630071292609 : Int) * (1219542891179932818757743597600485029526498633691783555965606436388721604613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-8265909715799112726911179073206042231045829168745317391164086447397636559105570200313557527205317 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082P07AtanDown ^ 2)) * q11EdgeS001G014082P07AtanH2) = N3.frac (-8265909715799112726911179073206042231045829168745317391164086447397636559105570200313557527205317) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-8265909715799112726911179073206042231045829168745317391164086447397636559105570200313557527205317 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2458799116772852032439338891552626650135077894153188631897668970587266146717534265076207652884539963 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G014082P07AtanDown ^ 2)) * q11EdgeS001G014082P07AtanH2)) = N3.frac (2458799116772852032439338891552626650135077894153188631897668970587266146717534265076207652884539963) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2458799116772852032439338891552626650135077894153188631897668970587266146717534265076207652884539963 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2458799116772852032439338891552626650135077894153188631897668970587266146717534265076207652884539963 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G014082P07AtanDown ^ 2)) * q11EdgeS001G014082P07AtanH2)) = q11EdgeS001G014082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082P07AtanDown ^ 2) 1 4 q11EdgeS001G014082P07AtanH2 q11EdgeS001G014082P07AtanH1 q11EdgeS001G014082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_688402cf43abfe51 : q11EdgeS001G014082P07AtanH0 = N3.frac (8930830393615906969678846772745094659399313464978127940743134971347609907824669377540172520755993799277737739197650337514373) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G014082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P07AtanH0_exact : hsum (-q11EdgeS001G014082P07AtanDown ^ 2) 0 6 = q11EdgeS001G014082P07AtanH0 := by
  have hBridge1 : q11EdgeS001G014082P07AtanDown = N3.frac (82327852897) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82327852897 : Int) * (82327852897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6777875362630071292609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G014082P07AtanDown * q11EdgeS001G014082P07AtanDown) = N3.frac (6777875362630071292609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P07AtanDown ^ 2) = (q11EdgeS001G014082P07AtanDown * q11EdgeS001G014082P07AtanDown) := pow_two q11EdgeS001G014082P07AtanDown
  have hBridge8 : (q11EdgeS001G014082P07AtanDown ^ 2) = N3.frac (6777875362630071292609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P07AtanDown ^ 2)) = N3.frac (-6777875362630071292609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6777875362630071292609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P07AtanH0 = N3.frac (8930830393615906969678846772745094659399313464978127940743134971347609907824669377540172520755993799277737739197650337514373) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_688402cf43abfe51
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082P07AtanH1 = N3.frac (2458799116772852032439338891552626650135077894153188631897668970587266146717534265076207652884539963) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0901b448496ebd58
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6777875362630071292609 : Int) * (2458799116772852032439338891552626650135077894153188631897668970587266146717534265076207652884539963 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-16665433955231293478913158245341485153117107175131531215099699065734102463685361851548628359683786647666751687919727033467 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082P07AtanDown ^ 2)) * q11EdgeS001G014082P07AtanH1) = N3.frac (-16665433955231293478913158245341485153117107175131531215099699065734102463685361851548628359683786647666751687919727033467) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-16665433955231293478913158245341485153117107175131531215099699065734102463685361851548628359683786647666751687919727033467 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8930830393615906969678846772745094659399313464978127940743134971347609907824669377540172520755993799277737739197650337514373 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G014082P07AtanDown ^ 2)) * q11EdgeS001G014082P07AtanH1)) = N3.frac (8930830393615906969678846772745094659399313464978127940743134971347609907824669377540172520755993799277737739197650337514373) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8930830393615906969678846772745094659399313464978127940743134971347609907824669377540172520755993799277737739197650337514373 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8930830393615906969678846772745094659399313464978127940743134971347609907824669377540172520755993799277737739197650337514373 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G014082P07AtanDown ^ 2)) * q11EdgeS001G014082P07AtanH1)) = q11EdgeS001G014082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082P07AtanDown ^ 2) 0 5 q11EdgeS001G014082P07AtanH1 q11EdgeS001G014082P07AtanH0 q11EdgeS001G014082P07AtanH1_exact hBridge33
theorem q11EdgeS001G014082P07AtanP0_exact : (q11EdgeS001G014082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G014082P07AtanP0 := by
  have hBridge1 : q11EdgeS001G014082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G014082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e5a7d5597254bb79 : q11EdgeS001G014082P07AtanP1 = N3.frac (6777875362630071292609) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G014082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P07AtanP1_exact : (q11EdgeS001G014082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G014082P07AtanP1 := by
  have hBridge1 : q11EdgeS001G014082P07AtanP1 = N3.frac (6777875362630071292609) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e5a7d5597254bb79
  have hBridge2 : q11EdgeS001G014082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G014082P07AtanDown = N3.frac (82327852897) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82327852897 : Int) * (82327852897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6777875362630071292609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G014082P07AtanDown * q11EdgeS001G014082P07AtanDown) = N3.frac (6777875362630071292609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P07AtanDown ^ 2) = (q11EdgeS001G014082P07AtanDown * q11EdgeS001G014082P07AtanDown) := pow_two q11EdgeS001G014082P07AtanDown
  have hBridge10 : (q11EdgeS001G014082P07AtanDown ^ 2) = N3.frac (6777875362630071292609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6777875362630071292609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6777875362630071292609 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P07AtanP0 * (q11EdgeS001G014082P07AtanDown ^ 2)) = N3.frac (6777875362630071292609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6777875362630071292609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6777875362630071292609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082P07AtanP0 * (q11EdgeS001G014082P07AtanDown ^ 2)) = q11EdgeS001G014082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P07AtanDown ^ 2) 0 q11EdgeS001G014082P07AtanP0 q11EdgeS001G014082P07AtanP1 q11EdgeS001G014082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3fbe17d9be541a79 : q11EdgeS001G014082P07AtanP2 = N3.frac (45939594431347720425353057432685976098026881) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G014082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P07AtanP2_exact : (q11EdgeS001G014082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G014082P07AtanP2 := by
  have hBridge1 : q11EdgeS001G014082P07AtanP2 = N3.frac (45939594431347720425353057432685976098026881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3fbe17d9be541a79
  have hBridge2 : q11EdgeS001G014082P07AtanP1 = N3.frac (6777875362630071292609) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e5a7d5597254bb79
  have hBridge3 : q11EdgeS001G014082P07AtanDown = N3.frac (82327852897) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82327852897 : Int) * (82327852897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6777875362630071292609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G014082P07AtanDown * q11EdgeS001G014082P07AtanDown) = N3.frac (6777875362630071292609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P07AtanDown ^ 2) = (q11EdgeS001G014082P07AtanDown * q11EdgeS001G014082P07AtanDown) := pow_two q11EdgeS001G014082P07AtanDown
  have hBridge10 : (q11EdgeS001G014082P07AtanDown ^ 2) = N3.frac (6777875362630071292609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6777875362630071292609 : Int) * (6777875362630071292609 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (45939594431347720425353057432685976098026881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P07AtanP1 * (q11EdgeS001G014082P07AtanDown ^ 2)) = N3.frac (45939594431347720425353057432685976098026881) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45939594431347720425353057432685976098026881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (45939594431347720425353057432685976098026881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082P07AtanP1 * (q11EdgeS001G014082P07AtanDown ^ 2)) = q11EdgeS001G014082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P07AtanDown ^ 2) 1 q11EdgeS001G014082P07AtanP1 q11EdgeS001G014082P07AtanP2 q11EdgeS001G014082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_915c841493c95507 : q11EdgeS001G014082P07AtanP3 = N3.frac (311372845265449334371157124642721003069539961510476597006098622529) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G014082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P07AtanP3_exact : (q11EdgeS001G014082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G014082P07AtanP3 := by
  have hBridge1 : q11EdgeS001G014082P07AtanP3 = N3.frac (311372845265449334371157124642721003069539961510476597006098622529) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_915c841493c95507
  have hBridge2 : q11EdgeS001G014082P07AtanP2 = N3.frac (45939594431347720425353057432685976098026881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3fbe17d9be541a79
  have hBridge3 : q11EdgeS001G014082P07AtanDown = N3.frac (82327852897) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82327852897 : Int) * (82327852897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6777875362630071292609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G014082P07AtanDown * q11EdgeS001G014082P07AtanDown) = N3.frac (6777875362630071292609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P07AtanDown ^ 2) = (q11EdgeS001G014082P07AtanDown * q11EdgeS001G014082P07AtanDown) := pow_two q11EdgeS001G014082P07AtanDown
  have hBridge10 : (q11EdgeS001G014082P07AtanDown ^ 2) = N3.frac (6777875362630071292609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (45939594431347720425353057432685976098026881 : Int) * (6777875362630071292609 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (311372845265449334371157124642721003069539961510476597006098622529 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P07AtanP2 * (q11EdgeS001G014082P07AtanDown ^ 2)) = N3.frac (311372845265449334371157124642721003069539961510476597006098622529) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (311372845265449334371157124642721003069539961510476597006098622529 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (311372845265449334371157124642721003069539961510476597006098622529 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082P07AtanP2 * (q11EdgeS001G014082P07AtanDown ^ 2)) = q11EdgeS001G014082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P07AtanDown ^ 2) 2 q11EdgeS001G014082P07AtanP2 q11EdgeS001G014082P07AtanP3 q11EdgeS001G014082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_216fdeb239794161 : q11EdgeS001G014082P07AtanP4 = N3.frac (2110446336516714484393309446381095361035640227503265731989124914952723369050981398588161) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G014082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P07AtanP4_exact : (q11EdgeS001G014082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G014082P07AtanP4 := by
  have hBridge1 : q11EdgeS001G014082P07AtanP4 = N3.frac (2110446336516714484393309446381095361035640227503265731989124914952723369050981398588161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_216fdeb239794161
  have hBridge2 : q11EdgeS001G014082P07AtanP3 = N3.frac (311372845265449334371157124642721003069539961510476597006098622529) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_915c841493c95507
  have hBridge3 : q11EdgeS001G014082P07AtanDown = N3.frac (82327852897) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82327852897 : Int) * (82327852897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6777875362630071292609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G014082P07AtanDown * q11EdgeS001G014082P07AtanDown) = N3.frac (6777875362630071292609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P07AtanDown ^ 2) = (q11EdgeS001G014082P07AtanDown * q11EdgeS001G014082P07AtanDown) := pow_two q11EdgeS001G014082P07AtanDown
  have hBridge10 : (q11EdgeS001G014082P07AtanDown ^ 2) = N3.frac (6777875362630071292609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (311372845265449334371157124642721003069539961510476597006098622529 : Int) * (6777875362630071292609 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2110446336516714484393309446381095361035640227503265731989124914952723369050981398588161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P07AtanP3 * (q11EdgeS001G014082P07AtanDown ^ 2)) = N3.frac (2110446336516714484393309446381095361035640227503265731989124914952723369050981398588161) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2110446336516714484393309446381095361035640227503265731989124914952723369050981398588161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2110446336516714484393309446381095361035640227503265731989124914952723369050981398588161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082P07AtanP3 * (q11EdgeS001G014082P07AtanDown ^ 2)) = q11EdgeS001G014082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P07AtanDown ^ 2) 3 q11EdgeS001G014082P07AtanP3 q11EdgeS001G014082P07AtanP4 q11EdgeS001G014082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_281e213bfbe1f8b6 : q11EdgeS001G014082P07AtanP5 = N3.frac (14304342228429531656188960507983771750168627633239478950448846485521611613787309748673751222217739248914202049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G014082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P07AtanP5_exact : (q11EdgeS001G014082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G014082P07AtanP5 := by
  have hBridge1 : q11EdgeS001G014082P07AtanP5 = N3.frac (14304342228429531656188960507983771750168627633239478950448846485521611613787309748673751222217739248914202049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_281e213bfbe1f8b6
  have hBridge2 : q11EdgeS001G014082P07AtanP4 = N3.frac (2110446336516714484393309446381095361035640227503265731989124914952723369050981398588161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_216fdeb239794161
  have hBridge3 : q11EdgeS001G014082P07AtanDown = N3.frac (82327852897) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82327852897 : Int) * (82327852897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6777875362630071292609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G014082P07AtanDown * q11EdgeS001G014082P07AtanDown) = N3.frac (6777875362630071292609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P07AtanDown ^ 2) = (q11EdgeS001G014082P07AtanDown * q11EdgeS001G014082P07AtanDown) := pow_two q11EdgeS001G014082P07AtanDown
  have hBridge10 : (q11EdgeS001G014082P07AtanDown ^ 2) = N3.frac (6777875362630071292609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2110446336516714484393309446381095361035640227503265731989124914952723369050981398588161 : Int) * (6777875362630071292609 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (14304342228429531656188960507983771750168627633239478950448846485521611613787309748673751222217739248914202049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P07AtanP4 * (q11EdgeS001G014082P07AtanDown ^ 2)) = N3.frac (14304342228429531656188960507983771750168627633239478950448846485521611613787309748673751222217739248914202049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14304342228429531656188960507983771750168627633239478950448846485521611613787309748673751222217739248914202049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (14304342228429531656188960507983771750168627633239478950448846485521611613787309748673751222217739248914202049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082P07AtanP4 * (q11EdgeS001G014082P07AtanDown ^ 2)) = q11EdgeS001G014082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P07AtanDown ^ 2) 4 q11EdgeS001G014082P07AtanP4 q11EdgeS001G014082P07AtanP5 q11EdgeS001G014082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2eba92b179595cc0 : q11EdgeS001G014082P07AtanP6 = N3.frac (96953048768701453963470308802137673763320948911710202050559650311896172441487674886902067324534539210567579888020100822751226355841) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G014082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P07AtanP6_exact : (q11EdgeS001G014082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G014082P07AtanP6 := by
  have hBridge1 : q11EdgeS001G014082P07AtanP6 = N3.frac (96953048768701453963470308802137673763320948911710202050559650311896172441487674886902067324534539210567579888020100822751226355841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2eba92b179595cc0
  have hBridge2 : q11EdgeS001G014082P07AtanP5 = N3.frac (14304342228429531656188960507983771750168627633239478950448846485521611613787309748673751222217739248914202049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_281e213bfbe1f8b6
  have hBridge3 : q11EdgeS001G014082P07AtanDown = N3.frac (82327852897) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82327852897 : Int) * (82327852897 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6777875362630071292609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G014082P07AtanDown * q11EdgeS001G014082P07AtanDown) = N3.frac (6777875362630071292609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P07AtanDown ^ 2) = (q11EdgeS001G014082P07AtanDown * q11EdgeS001G014082P07AtanDown) := pow_two q11EdgeS001G014082P07AtanDown
  have hBridge10 : (q11EdgeS001G014082P07AtanDown ^ 2) = N3.frac (6777875362630071292609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14304342228429531656188960507983771750168627633239478950448846485521611613787309748673751222217739248914202049 : Int) * (6777875362630071292609 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (96953048768701453963470308802137673763320948911710202050559650311896172441487674886902067324534539210567579888020100822751226355841 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P07AtanP5 * (q11EdgeS001G014082P07AtanDown ^ 2)) = N3.frac (96953048768701453963470308802137673763320948911710202050559650311896172441487674886902067324534539210567579888020100822751226355841) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (96953048768701453963470308802137673763320948911710202050559650311896172441487674886902067324534539210567579888020100822751226355841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (96953048768701453963470308802137673763320948911710202050559650311896172441487674886902067324534539210567579888020100822751226355841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082P07AtanP5 * (q11EdgeS001G014082P07AtanDown ^ 2)) = q11EdgeS001G014082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P07AtanDown ^ 2) 5 q11EdgeS001G014082P07AtanP5 q11EdgeS001G014082P07AtanP6 q11EdgeS001G014082P07AtanP5_exact hBridge19
def q11EdgeS001G014082P07AtanSeries : QI := ⟨((11555310940033542929183989764881843047076068962499776010472623221515179925870163470391685508319283980807298263374316732285157164800273548171140646485743286320023 : Rat) / (45045 * 2 ^ 520)), ((11555310940174217407451788666013964823478381337356186782060856924992833581591434833096221378666084006340952683741639780771059470755729286217039539986032446440553 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G014082P07AtanShifted : QI := ⟨((11555310940033542929183989764881843047076068962499776010472623221515179925870163470391685508319283980807298263374316732285157164800273548171140646485743286320023 : Rat) / (45045 * 2 ^ 520)), ((11555310940174217407451788666013964823478381337356186782060856924992833581591434833096221378666084006340952683741639780771059470755729286217039539986032446440553 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G014082P07AtanPositive : QI := ⟨((4411874530457453210467940651956785501484946977341816929656534871763950890904852721553058519811391578452758478378936925553740418005815718279246385728386859708050449980364749307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4411874530460136363220642619723234095824903483662636100899591893595750238517933802542935607444279772874589727003763568535427641188914108403979438809401631182352236265019999749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G014082P07AtanValue : QI := ⟨((1644934315559 : Rat) / 1099511627776), ((1644934315561 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d27f11d93207ade2 : q11EdgeS001G014082P07AtanSeries.lo = N3.frac (11555310940033542929183989764881843047076068962499776010472623221515179925870163470391685508319283980807298263374316732285157164800273548171140646485743286320023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G014082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_da638bf0342f5afb : q11EdgeS001G014082P07AtanSeries.hi = N3.frac (11555310940174217407451788666013964823478381337356186782060856924992833581591434833096221378666084006340952683741639780771059470755729286217039539986032446440553) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G014082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P07AtanSeries_exact : atser q11EdgeS001G014082P07AtanRatio = q11EdgeS001G014082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G014082P07AtanRatio q11EdgeS001G014082P07AtanDown q11EdgeS001G014082P07AtanUp q11EdgeS001G014082P07AtanH0 q11EdgeS001G014082P07AtanP6 q11EdgeS001G014082P07AtanSeries
    q11EdgeS001G014082P07AtanDown_exact q11EdgeS001G014082P07AtanUp_exact q11EdgeS001G014082P07AtanH0_exact q11EdgeS001G014082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P07AtanDown = N3.frac (82327852897) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G014082P07AtanUp = N3.frac (41163926449) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G014082P07AtanH0 = N3.frac (8930830393615906969678846772745094659399313464978127940743134971347609907824669377540172520755993799277737739197650337514373) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_688402cf43abfe51
  have hBridge7 : q11EdgeS001G014082P07AtanP6 = N3.frac (96953048768701453963470308802137673763320948911710202050559650311896172441487674886902067324534539210567579888020100822751226355841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2eba92b179595cc0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (82327852897 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82327852897 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G014082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (82327852897 : Int) * (8930830393615906969678846772745094659399313464978127940743134971347609907824669377540172520755993799277737739197650337514373 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (735256090893666996918957136439161341997366997327510678427946348783722338343929109781787878996801136737981737439609507794925700967188581 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G014082P07AtanDown * q11EdgeS001G014082P07AtanH0) = N3.frac (735256090893666996918957136439161341997366997327510678427946348783722338343929109781787878996801136737981737439609507794925700967188581) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (82327852897 : Int) * (96953048768701453963470308802137673763320948911710202050559650311896172441487674886902067324534539210567579888020100822751226355841 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (7981936336945320279614601194689554684728463476201729755112622647401548253900142637927434510739469903123286224898214593114571634250027224721377 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G014082P07AtanDown * q11EdgeS001G014082P07AtanP6) = N3.frac (7981936336945320279614601194689554684728463476201729755112622647401548253900142637927434510739469903123286224898214593114571634250027224721377) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (7981936336945320279614601194689554684728463476201729755112622647401548253900142637927434510739469903123286224898214593114571634250027224721377 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (7981936336945320279614601194689554684728463476201729755112622647401548253900142637927434510739469903123286224898214593114571634250027224721377 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G014082P07AtanDown * q11EdgeS001G014082P07AtanP6) / (13 : Rat)) = N3.frac (7981936336945320279614601194689554684728463476201729755112622647401548253900142637927434510739469903123286224898214593114571634250027224721377) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((735256090893666996918957136439161341997366997327510678427946348783722338343929109781787878996801136737981737439609507794925700967188581 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (7981936336945320279614601194689554684728463476201729755112622647401548253900142637927434510739469903123286224898214593114571634250027224721377 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11555310940033542929183989764881843047076068962499776010472623221515179925870163470391685508319283980807298263374316732285157164800273548171140646485743286320023 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G014082P07AtanDown * q11EdgeS001G014082P07AtanH0) - ((q11EdgeS001G014082P07AtanDown * q11EdgeS001G014082P07AtanP6) / (13 : Rat))) = N3.frac (11555310940033542929183989764881843047076068962499776010472623221515179925870163470391685508319283980807298263374316732285157164800273548171140646485743286320023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((735256090893666996918957136439161341997366997327510678427946348783722338343929109781787878996801136737981737439609507794925700967188581 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (7981936336945320279614601194689554684728463476201729755112622647401548253900142637927434510739469903123286224898214593114571634250027224721377 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11555310940033598244002804795951380776262348161113741178724513299502382856345109963121085036307764817928457687900745376658695709427403832152565999174410605462633 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G014082P07AtanDown * q11EdgeS001G014082P07AtanH0) + ((q11EdgeS001G014082P07AtanDown * q11EdgeS001G014082P07AtanP6) / (13 : Rat))) = N3.frac (11555310940033598244002804795951380776262348161113741178724513299502382856345109963121085036307764817928457687900745376658695709427403832152565999174410605462633) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((41163926449 : Int) * 1099511627776 - (82327852897 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G014082P07AtanUp - q11EdgeS001G014082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((11555310940033598244002804795951380776262348161113741178724513299502382856345109963121085036307764817928457687900745376658695709427403832152565999174410605462633 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11555310940174217407451788666013964823478381337356186782060856924992833581591434833096221378666084006340952683741639780771059470755729286217039539986032446440553 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G014082P07AtanDown * q11EdgeS001G014082P07AtanH0) + ((q11EdgeS001G014082P07AtanDown * q11EdgeS001G014082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G014082P07AtanUp - q11EdgeS001G014082P07AtanDown)) = N3.frac (11555310940174217407451788666013964823478381337356186782060856924992833581591434833096221378666084006340952683741639780771059470755729286217039539986032446440553) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G014082P07AtanSeries.lo = N3.frac (11555310940033542929183989764881843047076068962499776010472623221515179925870163470391685508319283980807298263374316732285157164800273548171140646485743286320023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d27f11d93207ade2
  have hBridge52 : q11EdgeS001G014082P07AtanSeries.hi = N3.frac (11555310940174217407451788666013964823478381337356186782060856924992833581591434833096221378666084006340952683741639780771059470755729286217039539986032446440553) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_da638bf0342f5afb
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (11555310940033542929183989764881843047076068962499776010472623221515179925870163470391685508319283980807298263374316732285157164800273548171140646485743286320023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11555310940033542929183989764881843047076068962499776010472623221515179925870163470391685508319283980807298263374316732285157164800273548171140646485743286320023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G014082P07AtanDown * q11EdgeS001G014082P07AtanH0) - ((q11EdgeS001G014082P07AtanDown * q11EdgeS001G014082P07AtanP6) / (13 : Rat))) = q11EdgeS001G014082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (11555310940174217407451788666013964823478381337356186782060856924992833581591434833096221378666084006340952683741639780771059470755729286217039539986032446440553 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11555310940174217407451788666013964823478381337356186782060856924992833581591434833096221378666084006340952683741639780771059470755729286217039539986032446440553 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G014082P07AtanDown * q11EdgeS001G014082P07AtanH0) + ((q11EdgeS001G014082P07AtanDown * q11EdgeS001G014082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G014082P07AtanUp - q11EdgeS001G014082P07AtanDown)) = q11EdgeS001G014082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_164f1bdac84710b4 : q11EdgeS001G014082P07AtanShifted.lo = N3.frac (11555310940033542929183989764881843047076068962499776010472623221515179925870163470391685508319283980807298263374316732285157164800273548171140646485743286320023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G014082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c39acf04961cf72d : q11EdgeS001G014082P07AtanShifted.hi = N3.frac (11555310940174217407451788666013964823478381337356186782060856924992833581591434833096221378666084006340952683741639780771059470755729286217039539986032446440553) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G014082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P07AtanShifted_exact : atanS q11EdgeS001G014082P07AtanReduced = q11EdgeS001G014082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G014082P07AtanReduced q11EdgeS001G014082P07AtanRatio q11EdgeS001G014082P07AtanIndex q11EdgeS001G014082P07AtanSeries q11EdgeS001G014082P07AtanShifted
    q11EdgeS001G014082P07AtanIndex_exact q11EdgeS001G014082P07AtanRatio_exact q11EdgeS001G014082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P07AtanSeries.lo = N3.frac (11555310940033542929183989764881843047076068962499776010472623221515179925870163470391685508319283980807298263374316732285157164800273548171140646485743286320023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d27f11d93207ade2
  have hBridge5 : q11EdgeS001G014082P07AtanSeries.hi = N3.frac (11555310940174217407451788666013964823478381337356186782060856924992833581591434833096221378666084006340952683741639780771059470755729286217039539986032446440553) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_da638bf0342f5afb
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (11555310940033542929183989764881843047076068962499776010472623221515179925870163470391685508319283980807298263374316732285157164800273548171140646485743286320023 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11555310940033542929183989764881843047076068962499776010472623221515179925870163470391685508319283980807298263374316732285157164800273548171140646485743286320023 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G014082P07AtanSeries.lo) = N3.frac (11555310940033542929183989764881843047076068962499776010472623221515179925870163470391685508319283980807298263374316732285157164800273548171140646485743286320023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (11555310940174217407451788666013964823478381337356186782060856924992833581591434833096221378666084006340952683741639780771059470755729286217039539986032446440553 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11555310940174217407451788666013964823478381337356186782060856924992833581591434833096221378666084006340952683741639780771059470755729286217039539986032446440553 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G014082P07AtanSeries.hi) = N3.frac (11555310940174217407451788666013964823478381337356186782060856924992833581591434833096221378666084006340952683741639780771059470755729286217039539986032446440553) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G014082P07AtanShifted.lo = N3.frac (11555310940033542929183989764881843047076068962499776010472623221515179925870163470391685508319283980807298263374316732285157164800273548171140646485743286320023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_164f1bdac84710b4
  have hBridge17 : q11EdgeS001G014082P07AtanShifted.hi = N3.frac (11555310940174217407451788666013964823478381337356186782060856924992833581591434833096221378666084006340952683741639780771059470755729286217039539986032446440553) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c39acf04961cf72d
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (11555310940033542929183989764881843047076068962499776010472623221515179925870163470391685508319283980807298263374316732285157164800273548171140646485743286320023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11555310940033542929183989764881843047076068962499776010472623221515179925870163470391685508319283980807298263374316732285157164800273548171140646485743286320023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G014082P07AtanSeries.lo) = q11EdgeS001G014082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (11555310940174217407451788666013964823478381337356186782060856924992833581591434833096221378666084006340952683741639780771059470755729286217039539986032446440553 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11555310940174217407451788666013964823478381337356186782060856924992833581591434833096221378666084006340952683741639780771059470755729286217039539986032446440553 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G014082P07AtanSeries.hi) = q11EdgeS001G014082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G014082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b509abc5f4eea696 : q11EdgeS001G014082P07AtanPositive.lo = N3.frac (4411874530457453210467940651956785501484946977341816929656534871763950890904852721553058519811391578452758478378936925553740418005815718279246385728386859708050449980364749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G014082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_624f7df8d634f313 : q11EdgeS001G014082P07AtanPositive.hi = N3.frac (4411874530460136363220642619723234095824903483662636100899591893595750238517933802542935607444279772874589727003763568535427641188914108403979438809401631182352236265019999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G014082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P07AtanPositive_exact : atanP q11EdgeS001G014082P07AtanMagnitude = q11EdgeS001G014082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G014082P07AtanMagnitude q11EdgeS001G014082P07AtanReduced q11EdgeS001G014082P07AtanShifted q11EdgeS001G014082P07AtanPositive
    q11EdgeS001G014082P07AtanReduced_exact q11EdgeS001G014082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P07AtanMagnitude = N3.frac (1998701902060764667) (149656294687500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (149656294687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 149656294687499999 rfl
  have hInt7 : (1 : Int) * 149656294687500000 < (1998701902060764667 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1849045607373264666 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G014082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G014082P07AtanShifted.lo = N3.frac (11555310940033542929183989764881843047076068962499776010472623221515179925870163470391685508319283980807298263374316732285157164800273548171140646485743286320023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_164f1bdac84710b4
  have hBridge24 : q11EdgeS001G014082P07AtanShifted.hi = N3.frac (11555310940174217407451788666013964823478381337356186782060856924992833581591434833096221378666084006340952683741639780771059470755729286217039539986032446440553) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c39acf04961cf72d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (11555310940174217407451788666013964823478381337356186782060856924992833581591434833096221378666084006340952683741639780771059470755729286217039539986032446440553 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4411874530457453210467940651956785501484946977341816929656534871763950890904852721553058519811391578452758478378936925553740418005815718279246385728386859708050449980364749307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G014082P07AtanShifted.hi) = N3.frac (4411874530457453210467940651956785501484946977341816929656534871763950890904852721553058519811391578452758478378936925553740418005815718279246385728386859708050449980364749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (11555310940033542929183989764881843047076068962499776010472623221515179925870163470391685508319283980807298263374316732285157164800273548171140646485743286320023 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4411874530460136363220642619723234095824903483662636100899591893595750238517933802542935607444279772874589727003763568535427641188914108403979438809401631182352236265019999749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G014082P07AtanShifted.lo) = N3.frac (4411874530460136363220642619723234095824903483662636100899591893595750238517933802542935607444279772874589727003763568535427641188914108403979438809401631182352236265019999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G014082P07AtanPositive.lo = N3.frac (4411874530457453210467940651956785501484946977341816929656534871763950890904852721553058519811391578452758478378936925553740418005815718279246385728386859708050449980364749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b509abc5f4eea696
  have hBridge46 : q11EdgeS001G014082P07AtanPositive.hi = N3.frac (4411874530460136363220642619723234095824903483662636100899591893595750238517933802542935607444279772874589727003763568535427641188914108403979438809401631182352236265019999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_624f7df8d634f313
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4411874530457453210467940651956785501484946977341816929656534871763950890904852721553058519811391578452758478378936925553740418005815718279246385728386859708050449980364749307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4411874530457453210467940651956785501484946977341816929656534871763950890904852721553058519811391578452758478378936925553740418005815718279246385728386859708050449980364749307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G014082P07AtanShifted.hi) = q11EdgeS001G014082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4411874530460136363220642619723234095824903483662636100899591893595750238517933802542935607444279772874589727003763568535427641188914108403979438809401631182352236265019999749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4411874530460136363220642619723234095824903483662636100899591893595750238517933802542935607444279772874589727003763568535427641188914108403979438809401631182352236265019999749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G014082P07AtanShifted.lo) = q11EdgeS001G014082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G014082P07AtanValue_exact : atanI q11EdgeS001G014082P07AtanArgument = q11EdgeS001G014082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G014082P07AtanArgument q11EdgeS001G014082P07AtanMagnitude q11EdgeS001G014082P07AtanPositive q11EdgeS001G014082P07AtanValue
    q11EdgeS001G014082P07AtanMagnitude_exact q11EdgeS001G014082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P07AtanArgument = N3.frac (1998701902060764667) (149656294687500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (149656294687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 149656294687499999 rfl
  have hInt7 : (0 : Int) * 149656294687500000 ≤ (1998701902060764667 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1998701902060764667 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G014082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G014082P07AtanPositive.lo = N3.frac (4411874530457453210467940651956785501484946977341816929656534871763950890904852721553058519811391578452758478378936925553740418005815718279246385728386859708050449980364749307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b509abc5f4eea696
  have hBridge10 : q11EdgeS001G014082P07AtanPositive.hi = N3.frac (4411874530460136363220642619723234095824903483662636100899591893595750238517933802542935607444279772874589727003763568535427641188914108403979438809401631182352236265019999749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_624f7df8d634f313
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1644934315559 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4411874530457453210467940651956785501484946977341816929656534871763950890904852721553058519811391578452758478378936925553740418005815718279246385728386859708050449980364749307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 299699075628644981155950008203427023189557396045217110619938805236864445265119071933133830588631252087490210233469714314194958701592656238599131452521723840112748749737951232 rfl
  have hInt13 : (4411874530457453210467940651956785501484946977341816929656534871763950890904852721553058519811391578452758478378936925553740418005815718279246385728386859708050449980364749307 : Int) * 1099511627776 < ((1644934315559 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2649298523024989229538932589668557053042415423234979958225558388280942491915852234561204195587775803089743603497049153658008867720595494363144539052747114559887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G014082P07AtanPositive.lo) = N3.frac (1644934315559) 1099511627776 := root129_rdn_cert (1644934315559 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1644934315561 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4411874530460136363220642619723234095824903483662636100899591893595750238517933802542935607444279772874589727003763568535427641188914108403979438809401631182352236265019999749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 300859127670006531547244371684121528803504427965935454442911584792697097933593766841893165373463563175960147111475767291906149489727376213618846557461276345878453218101428223 rfl
  have hInt17 : (4411874530460136363220642619723234095824903483662636100899591893595750238517933802542935607444279772874589727003763568535427641188914108403979438809401631182352236265019999749 : Int) * 1099511627776 ≤ (1644934315561 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2648138470983627679147638226187862547428468391314261614402585608725109839247377539652444860802943492001273666619043100680297676932460774388124823947807562054121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G014082P07AtanPositive.hi) = N3.frac (1644934315561) 1099511627776 := root129_rup_cert (1644934315561 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G014082P07AtanValue.lo = N3.frac (1644934315559) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G014082P07AtanValue.hi = N3.frac (1644934315561) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1644934315559 : Int) * 1099511627776 = (1644934315559 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G014082P07AtanPositive.lo) = q11EdgeS001G014082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1644934315561 : Int) * 1099511627776 = (1644934315561 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G014082P07AtanPositive.hi) = q11EdgeS001G014082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G014082P07 : EV := ⟨⟨((-899576456903 : Rat) / 1099511627776), ((-224894114225 : Rat) / 274877906944)⟩, ⟨((271863510085 : Rat) / 1099511627776), ((543727020173 : Rat) / 2199023255552)⟩, ⟨((1644934315559 : Rat) / 1099511627776), ((1644934315561 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G014082P07AtU_exact : edge q11EdgeS001G014082P07U q11EdgeS001G014082Y = q11EdgeS001G014082P07 := by
  refine q11Edge082_exact q11EdgeS001G014082P07U q11EdgeS001G014082Y q11EdgeS001G014082P07LogArgument q11EdgeS001G014082P07AtanArgument q11EdgeS001G014082P07LogValue q11EdgeS001G014082P07AtanValue q11EdgeS001G014082P07
    q11EdgeS001G014082P07LogArgument_exact q11EdgeS001G014082P07AtanArgument_exact q11EdgeS001G014082P07LogValue_exact q11EdgeS001G014082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P07U = N3.frac (1998701902060764667) (1565233373540805625) := rfl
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
  have hInt17 : 0 < (1565233373540805625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1565233373540805624 rfl
  have hInt18 : (0 : Int) * 1565233373540805625 ≤ (1998701902060764667 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1998701902060764667 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G014082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (2504373397665289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2504373397665288 rfl
  have hInt22 : (0 : Int) * 2504373397665289 ≤ (239450071500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 239450071500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G014082P07LogValue.lo = N3.frac (271863510085) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G014082P07LogValue.hi = N3.frac (543727020173) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (271863510085 : Int) * (1099511627776 : Int) = (271863510085 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P07LogValue.lo) = N3.frac (271863510085) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (543727020173 : Int) * (2199023255552 : Int) = (543727020173 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P07LogValue.hi) = N3.frac (543727020173) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G014082P07AtanValue.lo = N3.frac (1644934315559) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G014082P07AtanValue.hi = N3.frac (1644934315561) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((271863510085 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-827648117691 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P07LogValue.lo) - (1 : Rat)) = N3.frac (-827648117691) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1565233373540805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1720992294391171041502167040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1998701902060764667 : Int) * (-827648117691 : Int) * (1720992294391171041502167040000 : Int) = (-1654221867066013310546670423897 : Int) * 1565233373540805625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G014082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P07LogValue.lo) - (1 : Rat))) = N3.frac (-1654221867066013310546670423897) (1720992294391171041502167040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (86049614719558552075108352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (239450071500000 : Int) * (1644934315559 : Int) * (86049614719558552075108352 : Int) = (12308738733543941014640625 : Int) * 2504373397665289 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G014082Y * q11EdgeS001G014082P07AtanValue.lo) = N3.frac (12308738733543941014640625) (86049614719558552075108352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1720992294391171041502167040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (86049614719558552075108352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1720992294391171041502167040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1654221867066013310546670423897 : Int) * 86049614719558552075108352 + (12308738733543941014640625 : Int) * 1720992294391171041502167040000) * (1720992294391171041502167040000 : Int) = (-1408047092395134490253857923897 : Int) * 1720992294391171041502167040000 * 86049614719558552075108352 := rfl
  have hBridge57 : ((q11EdgeS001G014082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082P07AtanValue.lo)) = N3.frac (-1408047092395134490253857923897) (1720992294391171041502167040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((543727020173 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1655296235379 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1655296235379) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1565233373540805625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3441984588782342083004334080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1998701902060764667 : Int) * (-1655296235379 : Int) * (3441984588782342083004334080000 : Int) = (-3308443734126030515387158553793 : Int) * 1565233373540805625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G014082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P07LogValue.hi) - (1 : Rat))) = N3.frac (-3308443734126030515387158553793) (3441984588782342083004334080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (86049614719558552075108352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (239450071500000 : Int) * (1644934315561 : Int) * (86049614719558552075108352 : Int) = (12308738733558906644109375 : Int) * 2504373397665289 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G014082Y * q11EdgeS001G014082P07AtanValue.hi) = N3.frac (12308738733558906644109375) (86049614719558552075108352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3441984588782342083004334080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (86049614719558552075108352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3441984588782342083004334080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3308443734126030515387158553793 : Int) * 86049614719558552075108352 + (12308738733558906644109375 : Int) * 3441984588782342083004334080000) * (3441984588782342083004334080000 : Int) = (-2816094184783674249622783553793 : Int) * 3441984588782342083004334080000 * 86049614719558552075108352 := rfl
  have hBridge77 : ((q11EdgeS001G014082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082P07AtanValue.hi)) = N3.frac (-2816094184783674249622783553793) (3441984588782342083004334080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1720992294391171041502167040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-899576456903 : Int) * 1720992294391171041502167040000 ≤ (-1408047092395134490253857923897 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1136171078116459271840677756928 rfl
  have hInt80 : (-1408047092395134490253857923897 : Int) * 1099511627776 < ((-899576456903 : Int)+1) * 1720992294391171041502167040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 584821216274711769661489283071 rfl
  have hBridge81 : (rdn ((q11EdgeS001G014082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082P07AtanValue.lo))) = N3.frac (-899576456903) 1099511627776 := root129_rdn_cert (-899576456903 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3441984588782342083004334080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-899576456900 : Int)-1) * 3441984588782342083004334080000 < (-2816094184783674249622783553793 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2639356268704801906261997125631 rfl
  have hInt84 : (-2816094184783674249622783553793 : Int) * 1099511627776 ≤ (-899576456900 : Int) * 3441984588782342083004334080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 802628320077540176742336954368 rfl
  have hBridge85 : (rup ((q11EdgeS001G014082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082P07AtanValue.hi))) = N3.frac (-899576456900) 1099511627776 := root129_rup_cert (-899576456900 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G014082P07.g.lo = N3.frac (-899576456903) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-899576456903 : Int) * 1099511627776 = (-899576456903 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G014082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082P07AtanValue.lo))) = q11EdgeS001G014082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G014082P07.g.hi = N3.frac (-224894114225) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-899576456900 : Int) * 274877906944 = (-224894114225 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G014082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082P07AtanValue.hi))) = q11EdgeS001G014082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G014082P07.l.lo = N3.frac (271863510085) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (271863510085 : Int) * 1099511627776 = (271863510085 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P07LogValue.lo) = q11EdgeS001G014082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G014082P07.l.hi = N3.frac (543727020173) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (543727020173 : Int) * 2199023255552 = (543727020173 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P07LogValue.hi) = q11EdgeS001G014082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G014082P07.a.lo = N3.frac (1644934315559) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1644934315559 : Int) * 1099511627776 = (1644934315559 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G014082P07AtanValue.lo = q11EdgeS001G014082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G014082P07.a.hi = N3.frac (1644934315561) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1644934315561 : Int) * 1099511627776 = (1644934315561 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G014082P07AtanValue.hi = q11EdgeS001G014082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G014082P07_exact : edge (q11EdgeS001G014082X - pinnedEdge 7) q11EdgeS001G014082Y = q11EdgeS001G014082P07 := by
  rw [q11EdgeS001G014082P07U_exact]
  exact q11EdgeS001G014082P07AtU_exact

end Li2Lean.P0.Q11Data
end
