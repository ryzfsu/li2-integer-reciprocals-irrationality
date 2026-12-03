/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G023.Coordinates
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
def q11EdgeS004G023082P03U : Rat := ((128960317888410547719 : Rat) / 91297803291524061250)
def q11EdgeS004G023082P03LogArgument : Rat := ((22027599350901880384332925769373576102961 : Rat) / 8335288885857821712511145787693751562500)
def q11EdgeS004G023082P03AtanArgument : Rat := ((128960317888410547719 : Rat) / 73463159209375000000)
theorem q11EdgeS004G023082P03U_exact : q11EdgeS004G023082X - pinnedEdge 3 = q11EdgeS004G023082P03U := by
  have hBridge1 : q11EdgeS004G023082X = N3.frac (744085779782452344001) (365191213166096245000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (365191213166096245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91297803291524061250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((744085779782452344001 : Int) * 32 - (20 : Int) * 365191213166096245000) * (91297803291524061250 : Int) = (128960317888410547719 : Int) * 365191213166096245000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G023082X - pinnedEdge 3) = N3.frac (128960317888410547719) (91297803291524061250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G023082P03U = N3.frac (128960317888410547719) (91297803291524061250) := rfl
  have hInt9 : (91297803291524061250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (91297803291524061250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (128960317888410547719 : Int) * 91297803291524061250 = (128960317888410547719 : Int) * 91297803291524061250 := rfl
  have hBridge12 : (q11EdgeS004G023082X - pinnedEdge 3) = q11EdgeS004G023082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G023082P03LogArgument_exact : q11EdgeS004G023082P03U ^ 2 + q11EdgeS004G023082Y ^ 2 = q11EdgeS004G023082P03LogArgument := by
  have hBridge1 : q11EdgeS004G023082P03U = N3.frac (128960317888410547719) (91297803291524061250) := rfl
  have hInt2 : (91297803291524061250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (91297803291524061250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (8335288885857821712511145787693751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (128960317888410547719 : Int) * (128960317888410547719 : Int) * (8335288885857821712511145787693751562500 : Int) = (16630763589879901509245035144373576102961 : Int) * 91297803291524061250 * 91297803291524061250 := rfl
  have hBridge6 : (q11EdgeS004G023082P03U * q11EdgeS004G023082P03U) = N3.frac (16630763589879901509245035144373576102961) (8335288885857821712511145787693751562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P03U ^ 2) = (q11EdgeS004G023082P03U * q11EdgeS004G023082P03U) := pow_two q11EdgeS004G023082P03U
  have hBridge8 : (q11EdgeS004G023082P03U ^ 2) = N3.frac (16630763589879901509245035144373576102961) (8335288885857821712511145787693751562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082Y = N3.frac (58770527367500000) (73038242633219249) := rfl
  have hInt10 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5334584886949005896007133304124001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58770527367500000 : Int) * (58770527367500000 : Int) * (5334584886949005896007133304124001 : Int) = (3453974887054066480056250000000000 : Int) * 73038242633219249 * 73038242633219249 := rfl
  have hBridge14 : (q11EdgeS004G023082Y * q11EdgeS004G023082Y) = N3.frac (3453974887054066480056250000000000) (5334584886949005896007133304124001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G023082Y ^ 2) = (q11EdgeS004G023082Y * q11EdgeS004G023082Y) := pow_two q11EdgeS004G023082Y
  have hBridge16 : (q11EdgeS004G023082Y ^ 2) = N3.frac (3453974887054066480056250000000000) (5334584886949005896007133304124001) := hBridge15.trans hBridge14
  have hInt17 : (8335288885857821712511145787693751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5334584886949005896007133304124001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8335288885857821712511145787693751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((16630763589879901509245035144373576102961 : Int) * 5334584886949005896007133304124001 + (3453974887054066480056250000000000 : Int) * 8335288885857821712511145787693751562500) * (8335288885857821712511145787693751562500 : Int) = (22027599350901880384332925769373576102961 : Int) * 8335288885857821712511145787693751562500 * 5334584886949005896007133304124001 := rfl
  have hBridge21 : ((q11EdgeS004G023082P03U ^ 2) + (q11EdgeS004G023082Y ^ 2)) = N3.frac (22027599350901880384332925769373576102961) (8335288885857821712511145787693751562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G023082P03LogArgument = N3.frac (22027599350901880384332925769373576102961) (8335288885857821712511145787693751562500) := rfl
  have hInt23 : (8335288885857821712511145787693751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8335288885857821712511145787693751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22027599350901880384332925769373576102961 : Int) * 8335288885857821712511145787693751562500 = (22027599350901880384332925769373576102961 : Int) * 8335288885857821712511145787693751562500 := rfl
  have hBridge26 : ((q11EdgeS004G023082P03U ^ 2) + (q11EdgeS004G023082Y ^ 2)) = q11EdgeS004G023082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G023082P03AtanArgument_exact : q11EdgeS004G023082P03U / q11EdgeS004G023082Y = q11EdgeS004G023082P03AtanArgument := by
  have hBridge1 : q11EdgeS004G023082P03U = N3.frac (128960317888410547719) (91297803291524061250) := rfl
  have hBridge2 : q11EdgeS004G023082Y = N3.frac (58770527367500000) (73038242633219249) := rfl
  have hInt3 : (91297803291524061250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (73463159209375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (58770527367500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (128960317888410547719 : Int) * 73038242633219249 * (73463159209375000000 : Int) = (128960317888410547719 : Int) * 91297803291524061250 * (58770527367500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G023082P03U / q11EdgeS004G023082Y) = N3.frac (128960317888410547719) (73463159209375000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G023082P03AtanArgument = N3.frac (128960317888410547719) (73463159209375000000) := rfl
  have hInt10 : (73463159209375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (73463159209375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (128960317888410547719 : Int) * 73463159209375000000 = (128960317888410547719 : Int) * 73463159209375000000 := rfl
  have hBridge13 : (q11EdgeS004G023082P03U / q11EdgeS004G023082Y) = q11EdgeS004G023082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G023082P03LogK : Int := 1
def q11EdgeS004G023082P03LogDown : Rat := ((1452835165641 : Rat) / 1099511627776)
def q11EdgeS004G023082P03LogUp : Rat := ((726417582821 : Rat) / 549755813888)
def q11EdgeS004G023082P03LogY : Rat := ((353323537865 : Rat) / 2552346793417)
theorem q11EdgeS004G023082P03LogK_exact : logRed q11EdgeS004G023082P03LogArgument = q11EdgeS004G023082P03LogK := by
  have hBridge1 : q11EdgeS004G023082P03LogArgument = N3.frac (22027599350901880384332925769373576102961) (8335288885857821712511145787693751562500) := rfl
  have hInt2 : (8335288885857821712511145787693751562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2556351155943066919638255513124090782641 : Int) * 22027599350901880384332925769373576102961 + (-6755648164620707180365984119149029603384 : Int) * 8335288885857821712511145787693751562500 = 1 := rfl
  have hBridge4 : q11EdgeS004G023082P03LogArgument.num = (22027599350901880384332925769373576102961 : Int) ∧ q11EdgeS004G023082P03LogArgument.den = (8335288885857821712511145787693751562500 : Nat) := N3.canonical hInt2 (2556351155943066919638255513124090782641) (-6755648164620707180365984119149029603384) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 22027599350901880384332925769373576102961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (22027599350901880384332925769373576102961 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 22027599350901880384332925769373576102961 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 8335288885857821712511145787693751562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (8335288885857821712511145787693751562500 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 8335288885857821712511145787693751562500 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (8335288885857821712511145787693751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (33341155543431286850044583150775006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22027599350901880384332925769373576102961 : Int) * 1 * (33341155543431286850044583150775006250000 : Int) = (22027599350901880384332925769373576102961 : Int) * 8335288885857821712511145787693751562500 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G023082P03LogArgument / pow2z (2 : Int)) = N3.frac (22027599350901880384332925769373576102961) (33341155543431286850044583150775006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (33341155543431286850044583150775006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33341155543431286850044583150775006249999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (22027599350901880384332925769373576102961 : Int) * 3 ≤ (4 : Int) * 33341155543431286850044583150775006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67281824121019506247179555294979296691117 rfl
  have hBridge42 : (q11EdgeS004G023082P03LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (33341155543431286850044583150775006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33341155543431286850044583150775006249999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (22027599350901880384332925769373576102961 : Int) * 3 < (2 : Int) * 33341155543431286850044583150775006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 599513034156932547090388993429284191116 rfl
  have hBridge46 : (q11EdgeS004G023082P03LogArgument / pow2z (2 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G023082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G023082P03LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 22027599350901880384332925769373576102961 : Int) - (Nat.log2 8335288885857821712511145787693751562500 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS004G023082P03LogArgument 2 he hBridge42 hBridge46
theorem q11EdgeS004G023082P03LogDown_exact : rdn (q11EdgeS004G023082P03LogArgument / pow2z q11EdgeS004G023082P03LogK) = q11EdgeS004G023082P03LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G023082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G023082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G023082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P03LogArgument = N3.frac (22027599350901880384332925769373576102961) (8335288885857821712511145787693751562500) := rfl
  have hInt10 : (8335288885857821712511145787693751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (16670577771715643425022291575387503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22027599350901880384332925769373576102961 : Int) * 1 * (16670577771715643425022291575387503125000 : Int) = (22027599350901880384332925769373576102961 : Int) * 8335288885857821712511145787693751562500 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P03LogArgument / pow2z q11EdgeS004G023082P03LogK) = N3.frac (22027599350901880384332925769373576102961) (16670577771715643425022291575387503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (16670577771715643425022291575387503125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1452835165641 : Int) * 16670577771715643425022291575387503125000 ≤ (22027599350901880384332925769373576102961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6018014893986155551015887438083555319736 rfl
  have hInt18 : (22027599350901880384332925769373576102961 : Int) * 1099511627776 < ((1452835165641 : Int)+1) * 16670577771715643425022291575387503125000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10652562877729487874006404137303947805263 rfl
  have hBridge19 : (rdn (q11EdgeS004G023082P03LogArgument / pow2z q11EdgeS004G023082P03LogK)) = N3.frac (1452835165641) 1099511627776 := root129_rdn_cert (1452835165641 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G023082P03LogDown = N3.frac (1452835165641) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1452835165641 : Int) * 1099511627776 = (1452835165641 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G023082P03LogArgument / pow2z q11EdgeS004G023082P03LogK)) = q11EdgeS004G023082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G023082P03LogUp_exact : rup (q11EdgeS004G023082P03LogArgument / pow2z q11EdgeS004G023082P03LogK) = q11EdgeS004G023082P03LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G023082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G023082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G023082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P03LogArgument = N3.frac (22027599350901880384332925769373576102961) (8335288885857821712511145787693751562500) := rfl
  have hInt10 : (8335288885857821712511145787693751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (16670577771715643425022291575387503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22027599350901880384332925769373576102961 : Int) * 1 * (16670577771715643425022291575387503125000 : Int) = (22027599350901880384332925769373576102961 : Int) * 8335288885857821712511145787693751562500 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P03LogArgument / pow2z q11EdgeS004G023082P03LogK) = N3.frac (22027599350901880384332925769373576102961) (16670577771715643425022291575387503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (16670577771715643425022291575387503125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1452835165642 : Int)-1) * 16670577771715643425022291575387503125000 < (22027599350901880384332925769373576102961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6018014893986155551015887438083555319735 rfl
  have hInt18 : (22027599350901880384332925769373576102961 : Int) * 1099511627776 ≤ (1452835165642 : Int) * 16670577771715643425022291575387503125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10652562877729487874006404137303947805264 rfl
  have hBridge19 : (rup (q11EdgeS004G023082P03LogArgument / pow2z q11EdgeS004G023082P03LogK)) = N3.frac (1452835165642) 1099511627776 := root129_rup_cert (1452835165642 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G023082P03LogUp = N3.frac (726417582821) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1452835165642 : Int) * 549755813888 = (726417582821 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G023082P03LogArgument / pow2z q11EdgeS004G023082P03LogK)) = q11EdgeS004G023082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G023082P03LogY_exact : logCoordinate q11EdgeS004G023082P03LogDown = q11EdgeS004G023082P03LogY := by
  have hBridge1 : q11EdgeS004G023082P03LogDown = N3.frac (1452835165641) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1452835165641 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (353323537865 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G023082P03LogDown - (1 : Rat)) = N3.frac (353323537865) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1452835165641 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2552346793417 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G023082P03LogDown + (1 : Rat)) = N3.frac (2552346793417) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2552346793417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2552346793417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (353323537865 : Int) * 1099511627776 * (2552346793417 : Int) = (353323537865 : Int) * 1099511627776 * (2552346793417 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G023082P03LogDown - (1 : Rat)) / (q11EdgeS004G023082P03LogDown + (1 : Rat))) = N3.frac (353323537865) (2552346793417) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G023082P03LogDown = ((q11EdgeS004G023082P03LogDown - (1 : Rat)) / (q11EdgeS004G023082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G023082P03LogDown = N3.frac (353323537865) (2552346793417) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G023082P03LogY = N3.frac (353323537865) (2552346793417) := rfl
  have hInt23 : (2552346793417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2552346793417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (353323537865 : Int) * 2552346793417 = (353323537865 : Int) * 2552346793417 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G023082P03LogDown = q11EdgeS004G023082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G023082P03LogH0 : Rat := ((8183281956952831793414922024655614892089703087501933323937377558055277000630652913020711148983867372195797319234097591808483132 : Rat) / 8130739770500734562557842583180546780996840952704841380704874737191983089167279317552821658871660913980067202512307656503825157)
def q11EdgeS004G023082P03LogH1 : Rat := ((420884566098406028571930964368887999056785287219476810437041003441294837309700200646279879592840146311 : Rat) / 1248103772992254925561842176013497626631389042258622090722795991557488639556905913292948081044763527413)
def q11EdgeS004G023082P03LogH2 : Rat := ((194251496159978651510119422750847098535553770327784297964130116534652262154592 : Rat) / 957946676518443544860345667671563810709632200507089879300694171733544133278585)
def q11EdgeS004G023082P03LogH3 : Rat := ((4265001106892574140089342822493227623121424873152079 : Rat) / 29409792836462358586981494039150979000564401071082453)
def q11EdgeS004G023082P03LogH4 : Rat := ((72782753394211423618718804 : Rat) / 644932941232738165379053011)
def q11EdgeS004G023082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G023082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G023082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G023082P03LogP1 : Rat := ((124837522409440088758225 : Rat) / 6514474153866042074535889)
def q11EdgeS004G023082P03LogP2 : Rat := ((15584407001327456343714918519243166022505150625 : Rat) / 42438373501388684829699125597620460318274749020321)
def q11EdgeS004G023082P03LogP3 : Rat := ((1945518758266051346380367543142531233329134920168019659767222832640625 : Rat) / 276463687306910113956809716499729815500615353681699820866001203963504800369)
def q11EdgeS004G023082P03LogP4 : Rat := ((242873741583024239872132504695914642422288978953718677041073464373894824170239304653937890625 : Rat) / 1801015545443369300955039215026692101921196309175500852413847029664485771366386599268323349270943041)
def q11EdgeS004G023082P03LogP5 : Rat := ((30319756157535349682366265533058943230918006507422804781806687634516354105218670175904384742578867505266432119140625 : Rat) / 11732669221501781475552442399971928976907418402171488283845418091186122783791167846396568050319857018730255703480963429298449)
def q11EdgeS004G023082P03LogP6 : Rat := ((3785043238765078334019104235147143873885660027024227691697068894481470454720289646856263667692846671636234315273214639018854477910400390625 : Rat) / 76432170399332972458373364010862004930604660773122875285161604959640057251321558436195913488772774297992643451210033741606309519999188148106542536161)
theorem q11EdgeS004G023082P03LogH6_exact : hsum (q11EdgeS004G023082P03LogY ^ 2) 6 0 = q11EdgeS004G023082P03LogH6 := by
  have hBridge1 : q11EdgeS004G023082P03LogY = N3.frac (353323537865) (2552346793417) := rfl
  have hInt2 : (2552346793417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2552346793417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6514474153866042074535889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (353323537865 : Int) * (353323537865 : Int) * (6514474153866042074535889 : Int) = (124837522409440088758225 : Int) * 2552346793417 * 2552346793417 := rfl
  have hBridge6 : (q11EdgeS004G023082P03LogY * q11EdgeS004G023082P03LogY) = N3.frac (124837522409440088758225) (6514474153866042074535889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P03LogY ^ 2) = (q11EdgeS004G023082P03LogY * q11EdgeS004G023082P03LogY) := pow_two q11EdgeS004G023082P03LogY
  have hBridge8 : (q11EdgeS004G023082P03LogY ^ 2) = N3.frac (124837522409440088758225) (6514474153866042074535889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G023082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G023082P03LogH5_exact : hsum (q11EdgeS004G023082P03LogY ^ 2) 5 1 = q11EdgeS004G023082P03LogH5 := by
  have hBridge1 : q11EdgeS004G023082P03LogY = N3.frac (353323537865) (2552346793417) := rfl
  have hInt2 : (2552346793417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2552346793417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6514474153866042074535889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (353323537865 : Int) * (353323537865 : Int) * (6514474153866042074535889 : Int) = (124837522409440088758225 : Int) * 2552346793417 * 2552346793417 := rfl
  have hBridge6 : (q11EdgeS004G023082P03LogY * q11EdgeS004G023082P03LogY) = N3.frac (124837522409440088758225) (6514474153866042074535889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P03LogY ^ 2) = (q11EdgeS004G023082P03LogY * q11EdgeS004G023082P03LogY) := pow_two q11EdgeS004G023082P03LogY
  have hBridge8 : (q11EdgeS004G023082P03LogY ^ 2) = N3.frac (124837522409440088758225) (6514474153866042074535889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6514474153866042074535889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124837522409440088758225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6514474153866042074535889 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G023082P03LogY ^ 2) * q11EdgeS004G023082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G023082P03LogY ^ 2) * q11EdgeS004G023082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G023082P03LogY ^ 2) * q11EdgeS004G023082P03LogH6)) = q11EdgeS004G023082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082P03LogY ^ 2) 5 0 q11EdgeS004G023082P03LogH6 q11EdgeS004G023082P03LogH5 q11EdgeS004G023082P03LogH6_exact hBridge32
theorem q11EdgeS004G023082P03LogH4_exact : hsum (q11EdgeS004G023082P03LogY ^ 2) 4 2 = q11EdgeS004G023082P03LogH4 := by
  have hBridge1 : q11EdgeS004G023082P03LogY = N3.frac (353323537865) (2552346793417) := rfl
  have hInt2 : (2552346793417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2552346793417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6514474153866042074535889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (353323537865 : Int) * (353323537865 : Int) * (6514474153866042074535889 : Int) = (124837522409440088758225 : Int) * 2552346793417 * 2552346793417 := rfl
  have hBridge6 : (q11EdgeS004G023082P03LogY * q11EdgeS004G023082P03LogY) = N3.frac (124837522409440088758225) (6514474153866042074535889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P03LogY ^ 2) = (q11EdgeS004G023082P03LogY * q11EdgeS004G023082P03LogY) := pow_two q11EdgeS004G023082P03LogY
  have hBridge8 : (q11EdgeS004G023082P03LogY ^ 2) = N3.frac (124837522409440088758225) (6514474153866042074535889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P03LogH4 = N3.frac (72782753394211423618718804) (644932941232738165379053011) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6514474153866042074535889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71659215692526462819894779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124837522409440088758225 : Int) * (1 : Int) * (71659215692526462819894779 : Int) = (124837522409440088758225 : Int) * 6514474153866042074535889 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G023082P03LogY ^ 2) * q11EdgeS004G023082P03LogH5) = N3.frac (124837522409440088758225) (71659215692526462819894779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71659215692526462819894779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (644932941232738165379053011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 71659215692526462819894779 + (124837522409440088758225 : Int) * 9) * (644932941232738165379053011 : Int) = (72782753394211423618718804 : Int) * 9 * 71659215692526462819894779 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G023082P03LogY ^ 2) * q11EdgeS004G023082P03LogH5)) = N3.frac (72782753394211423618718804) (644932941232738165379053011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (644932941232738165379053011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (644932941232738165379053011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (72782753394211423618718804 : Int) * 644932941232738165379053011 = (72782753394211423618718804 : Int) * 644932941232738165379053011 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G023082P03LogY ^ 2) * q11EdgeS004G023082P03LogH5)) = q11EdgeS004G023082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082P03LogY ^ 2) 4 1 q11EdgeS004G023082P03LogH5 q11EdgeS004G023082P03LogH4 q11EdgeS004G023082P03LogH5_exact hBridge32
theorem q11EdgeS004G023082P03LogH3_exact : hsum (q11EdgeS004G023082P03LogY ^ 2) 3 3 = q11EdgeS004G023082P03LogH3 := by
  have hBridge1 : q11EdgeS004G023082P03LogY = N3.frac (353323537865) (2552346793417) := rfl
  have hInt2 : (2552346793417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2552346793417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6514474153866042074535889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (353323537865 : Int) * (353323537865 : Int) * (6514474153866042074535889 : Int) = (124837522409440088758225 : Int) * 2552346793417 * 2552346793417 := rfl
  have hBridge6 : (q11EdgeS004G023082P03LogY * q11EdgeS004G023082P03LogY) = N3.frac (124837522409440088758225) (6514474153866042074535889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P03LogY ^ 2) = (q11EdgeS004G023082P03LogY * q11EdgeS004G023082P03LogY) := pow_two q11EdgeS004G023082P03LogY
  have hBridge8 : (q11EdgeS004G023082P03LogY ^ 2) = N3.frac (124837522409440088758225) (6514474153866042074535889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P03LogH3 = N3.frac (4265001106892574140089342822493227623121424873152079) (29409792836462358586981494039150979000564401071082453) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082P03LogH4 = N3.frac (72782753394211423618718804) (644932941232738165379053011) := rfl
  have hInt19 : (6514474153866042074535889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (644932941232738165379053011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4201398976637479798140213434164425571509200153011779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124837522409440088758225 : Int) * (72782753394211423618718804 : Int) * (4201398976637479798140213434164425571509200153011779 : Int) = (9086018607870620278447055475543150230317817162900 : Int) * 6514474153866042074535889 * 644932941232738165379053011 := rfl
  have hBridge23 : ((q11EdgeS004G023082P03LogY ^ 2) * q11EdgeS004G023082P03LogH4) = N3.frac (9086018607870620278447055475543150230317817162900) (4201398976637479798140213434164425571509200153011779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4201398976637479798140213434164425571509200153011779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29409792836462358586981494039150979000564401071082453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4201398976637479798140213434164425571509200153011779 + (9086018607870620278447055475543150230317817162900 : Int) * 7) * (29409792836462358586981494039150979000564401071082453 : Int) = (4265001106892574140089342822493227623121424873152079 : Int) * 7 * 4201398976637479798140213434164425571509200153011779 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G023082P03LogY ^ 2) * q11EdgeS004G023082P03LogH4)) = N3.frac (4265001106892574140089342822493227623121424873152079) (29409792836462358586981494039150979000564401071082453) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29409792836462358586981494039150979000564401071082453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29409792836462358586981494039150979000564401071082453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4265001106892574140089342822493227623121424873152079 : Int) * 29409792836462358586981494039150979000564401071082453 = (4265001106892574140089342822493227623121424873152079 : Int) * 29409792836462358586981494039150979000564401071082453 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G023082P03LogY ^ 2) * q11EdgeS004G023082P03LogH4)) = q11EdgeS004G023082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082P03LogY ^ 2) 3 2 q11EdgeS004G023082P03LogH4 q11EdgeS004G023082P03LogH3 q11EdgeS004G023082P03LogH4_exact hBridge32
theorem q11EdgeS004G023082P03LogH2_exact : hsum (q11EdgeS004G023082P03LogY ^ 2) 2 4 = q11EdgeS004G023082P03LogH2 := by
  have hBridge1 : q11EdgeS004G023082P03LogY = N3.frac (353323537865) (2552346793417) := rfl
  have hInt2 : (2552346793417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2552346793417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6514474153866042074535889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (353323537865 : Int) * (353323537865 : Int) * (6514474153866042074535889 : Int) = (124837522409440088758225 : Int) * 2552346793417 * 2552346793417 := rfl
  have hBridge6 : (q11EdgeS004G023082P03LogY * q11EdgeS004G023082P03LogY) = N3.frac (124837522409440088758225) (6514474153866042074535889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P03LogY ^ 2) = (q11EdgeS004G023082P03LogY * q11EdgeS004G023082P03LogY) := pow_two q11EdgeS004G023082P03LogY
  have hBridge8 : (q11EdgeS004G023082P03LogY ^ 2) = N3.frac (124837522409440088758225) (6514474153866042074535889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P03LogH2 = N3.frac (194251496159978651510119422750847098535553770327784297964130116534652262154592) (957946676518443544860345667671563810709632200507089879300694171733544133278585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082P03LogH3 = N3.frac (4265001106892574140089342822493227623121424873152079) (29409792836462358586981494039150979000564401071082453) := rfl
  have hInt19 : (6514474153866042074535889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29409792836462358586981494039150979000564401071082453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (191589335303688708972069133534312762141926440101417975860138834346708826655717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124837522409440088758225 : Int) * (4265001106892574140089342822493227623121424873152079 : Int) * (191589335303688708972069133534312762141926440101417975860138834346708826655717 : Int) = (532432171257988507610057843306867278725466045273264420798256437588687099775 : Int) * 6514474153866042074535889 * 29409792836462358586981494039150979000564401071082453 := rfl
  have hBridge23 : ((q11EdgeS004G023082P03LogY ^ 2) * q11EdgeS004G023082P03LogH3) = N3.frac (532432171257988507610057843306867278725466045273264420798256437588687099775) (191589335303688708972069133534312762141926440101417975860138834346708826655717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (191589335303688708972069133534312762141926440101417975860138834346708826655717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (957946676518443544860345667671563810709632200507089879300694171733544133278585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 191589335303688708972069133534312762141926440101417975860138834346708826655717 + (532432171257988507610057843306867278725466045273264420798256437588687099775 : Int) * 5) * (957946676518443544860345667671563810709632200507089879300694171733544133278585 : Int) = (194251496159978651510119422750847098535553770327784297964130116534652262154592 : Int) * 5 * 191589335303688708972069133534312762141926440101417975860138834346708826655717 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G023082P03LogY ^ 2) * q11EdgeS004G023082P03LogH3)) = N3.frac (194251496159978651510119422750847098535553770327784297964130116534652262154592) (957946676518443544860345667671563810709632200507089879300694171733544133278585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (957946676518443544860345667671563810709632200507089879300694171733544133278585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (957946676518443544860345667671563810709632200507089879300694171733544133278585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (194251496159978651510119422750847098535553770327784297964130116534652262154592 : Int) * 957946676518443544860345667671563810709632200507089879300694171733544133278585 = (194251496159978651510119422750847098535553770327784297964130116534652262154592 : Int) * 957946676518443544860345667671563810709632200507089879300694171733544133278585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G023082P03LogY ^ 2) * q11EdgeS004G023082P03LogH3)) = q11EdgeS004G023082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082P03LogY ^ 2) 2 3 q11EdgeS004G023082P03LogH3 q11EdgeS004G023082P03LogH2 q11EdgeS004G023082P03LogH3_exact hBridge32
theorem q11EdgeS004G023082P03LogH1_exact : hsum (q11EdgeS004G023082P03LogY ^ 2) 1 5 = q11EdgeS004G023082P03LogH1 := by
  have hBridge1 : q11EdgeS004G023082P03LogY = N3.frac (353323537865) (2552346793417) := rfl
  have hInt2 : (2552346793417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2552346793417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6514474153866042074535889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (353323537865 : Int) * (353323537865 : Int) * (6514474153866042074535889 : Int) = (124837522409440088758225 : Int) * 2552346793417 * 2552346793417 := rfl
  have hBridge6 : (q11EdgeS004G023082P03LogY * q11EdgeS004G023082P03LogY) = N3.frac (124837522409440088758225) (6514474153866042074535889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P03LogY ^ 2) = (q11EdgeS004G023082P03LogY * q11EdgeS004G023082P03LogY) := pow_two q11EdgeS004G023082P03LogY
  have hBridge8 : (q11EdgeS004G023082P03LogY ^ 2) = N3.frac (124837522409440088758225) (6514474153866042074535889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P03LogH1 = N3.frac (420884566098406028571930964368887999056785287219476810437041003441294837309700200646279879592840146311) (1248103772992254925561842176013497626631389042258622090722795991557488639556905913292948081044763527413) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082P03LogH2 = N3.frac (194251496159978651510119422750847098535553770327784297964130116534652262154592) (957946676518443544860345667671563810709632200507089879300694171733544133278585) := rfl
  have hInt19 : (6514474153866042074535889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (957946676518443544860345667671563810709632200507089879300694171733544133278585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1248103772992254925561842176013497626631389042258622090722795991557488639556905913292948081044763527413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124837522409440088758225 : Int) * (194251496159978651510119422750847098535553770327784297964130116534652262154592 : Int) * (1248103772992254925561842176013497626631389042258622090722795991557488639556905913292948081044763527413 : Int) = (4849975100987720051316905697722123512988939799936113529442339588798624124064896215297185911252303840 : Int) * 6514474153866042074535889 * 957946676518443544860345667671563810709632200507089879300694171733544133278585 := rfl
  have hBridge23 : ((q11EdgeS004G023082P03LogY ^ 2) * q11EdgeS004G023082P03LogH2) = N3.frac (4849975100987720051316905697722123512988939799936113529442339588798624124064896215297185911252303840) (1248103772992254925561842176013497626631389042258622090722795991557488639556905913292948081044763527413) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1248103772992254925561842176013497626631389042258622090722795991557488639556905913292948081044763527413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1248103772992254925561842176013497626631389042258622090722795991557488639556905913292948081044763527413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1248103772992254925561842176013497626631389042258622090722795991557488639556905913292948081044763527413 + (4849975100987720051316905697722123512988939799936113529442339588798624124064896215297185911252303840 : Int) * 3) * (1248103772992254925561842176013497626631389042258622090722795991557488639556905913292948081044763527413 : Int) = (420884566098406028571930964368887999056785287219476810437041003441294837309700200646279879592840146311 : Int) * 3 * 1248103772992254925561842176013497626631389042258622090722795991557488639556905913292948081044763527413 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G023082P03LogY ^ 2) * q11EdgeS004G023082P03LogH2)) = N3.frac (420884566098406028571930964368887999056785287219476810437041003441294837309700200646279879592840146311) (1248103772992254925561842176013497626631389042258622090722795991557488639556905913292948081044763527413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1248103772992254925561842176013497626631389042258622090722795991557488639556905913292948081044763527413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1248103772992254925561842176013497626631389042258622090722795991557488639556905913292948081044763527413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (420884566098406028571930964368887999056785287219476810437041003441294837309700200646279879592840146311 : Int) * 1248103772992254925561842176013497626631389042258622090722795991557488639556905913292948081044763527413 = (420884566098406028571930964368887999056785287219476810437041003441294837309700200646279879592840146311 : Int) * 1248103772992254925561842176013497626631389042258622090722795991557488639556905913292948081044763527413 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G023082P03LogY ^ 2) * q11EdgeS004G023082P03LogH2)) = q11EdgeS004G023082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082P03LogY ^ 2) 1 4 q11EdgeS004G023082P03LogH2 q11EdgeS004G023082P03LogH1 q11EdgeS004G023082P03LogH2_exact hBridge32
theorem q11EdgeS004G023082P03LogH0_exact : hsum (q11EdgeS004G023082P03LogY ^ 2) 0 6 = q11EdgeS004G023082P03LogH0 := by
  have hBridge1 : q11EdgeS004G023082P03LogY = N3.frac (353323537865) (2552346793417) := rfl
  have hInt2 : (2552346793417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2552346793417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6514474153866042074535889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (353323537865 : Int) * (353323537865 : Int) * (6514474153866042074535889 : Int) = (124837522409440088758225 : Int) * 2552346793417 * 2552346793417 := rfl
  have hBridge6 : (q11EdgeS004G023082P03LogY * q11EdgeS004G023082P03LogY) = N3.frac (124837522409440088758225) (6514474153866042074535889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P03LogY ^ 2) = (q11EdgeS004G023082P03LogY * q11EdgeS004G023082P03LogY) := pow_two q11EdgeS004G023082P03LogY
  have hBridge8 : (q11EdgeS004G023082P03LogY ^ 2) = N3.frac (124837522409440088758225) (6514474153866042074535889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G023082P03LogH0 = N3.frac (8183281956952831793414922024655614892089703087501933323937377558055277000630652913020711148983867372195797319234097591808483132) (8130739770500734562557842583180546780996840952704841380704874737191983089167279317552821658871660913980067202512307656503825157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G023082P03LogH1 = N3.frac (420884566098406028571930964368887999056785287219476810437041003441294837309700200646279879592840146311) (1248103772992254925561842176013497626631389042258622090722795991557488639556905913292948081044763527413) := rfl
  have hInt19 : (6514474153866042074535889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1248103772992254925561842176013497626631389042258622090722795991557488639556905913292948081044763527413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8130739770500734562557842583180546780996840952704841380704874737191983089167279317552821658871660913980067202512307656503825157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124837522409440088758225 : Int) * (420884566098406028571930964368887999056785287219476810437041003441294837309700200646279879592840146311 : Int) * (8130739770500734562557842583180546780996840952704841380704874737191983089167279317552821658871660913980067202512307656503825157 : Int) = (52542186452097230857079441475068111092862134797091943232502820863293911463373595467889490112206458215730116721789935304657975 : Int) * 6514474153866042074535889 * 1248103772992254925561842176013497626631389042258622090722795991557488639556905913292948081044763527413 := rfl
  have hBridge23 : ((q11EdgeS004G023082P03LogY ^ 2) * q11EdgeS004G023082P03LogH1) = N3.frac (52542186452097230857079441475068111092862134797091943232502820863293911463373595467889490112206458215730116721789935304657975) (8130739770500734562557842583180546780996840952704841380704874737191983089167279317552821658871660913980067202512307656503825157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8130739770500734562557842583180546780996840952704841380704874737191983089167279317552821658871660913980067202512307656503825157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8130739770500734562557842583180546780996840952704841380704874737191983089167279317552821658871660913980067202512307656503825157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8130739770500734562557842583180546780996840952704841380704874737191983089167279317552821658871660913980067202512307656503825157 + (52542186452097230857079441475068111092862134797091943232502820863293911463373595467889490112206458215730116721789935304657975 : Int) * 1) * (8130739770500734562557842583180546780996840952704841380704874737191983089167279317552821658871660913980067202512307656503825157 : Int) = (8183281956952831793414922024655614892089703087501933323937377558055277000630652913020711148983867372195797319234097591808483132 : Int) * 1 * 8130739770500734562557842583180546780996840952704841380704874737191983089167279317552821658871660913980067202512307656503825157 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G023082P03LogY ^ 2) * q11EdgeS004G023082P03LogH1)) = N3.frac (8183281956952831793414922024655614892089703087501933323937377558055277000630652913020711148983867372195797319234097591808483132) (8130739770500734562557842583180546780996840952704841380704874737191983089167279317552821658871660913980067202512307656503825157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8130739770500734562557842583180546780996840952704841380704874737191983089167279317552821658871660913980067202512307656503825157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8130739770500734562557842583180546780996840952704841380704874737191983089167279317552821658871660913980067202512307656503825157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8183281956952831793414922024655614892089703087501933323937377558055277000630652913020711148983867372195797319234097591808483132 : Int) * 8130739770500734562557842583180546780996840952704841380704874737191983089167279317552821658871660913980067202512307656503825157 = (8183281956952831793414922024655614892089703087501933323937377558055277000630652913020711148983867372195797319234097591808483132 : Int) * 8130739770500734562557842583180546780996840952704841380704874737191983089167279317552821658871660913980067202512307656503825157 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G023082P03LogY ^ 2) * q11EdgeS004G023082P03LogH1)) = q11EdgeS004G023082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G023082P03LogY ^ 2) 0 5 q11EdgeS004G023082P03LogH1 q11EdgeS004G023082P03LogH0 q11EdgeS004G023082P03LogH1_exact hBridge32
theorem q11EdgeS004G023082P03LogP0_exact : (q11EdgeS004G023082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G023082P03LogP0 := by
  have hBridge1 : q11EdgeS004G023082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G023082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G023082P03LogP1_exact : (q11EdgeS004G023082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G023082P03LogP1 := by
  have hBridge1 : q11EdgeS004G023082P03LogP1 = N3.frac (124837522409440088758225) (6514474153866042074535889) := rfl
  have hBridge2 : q11EdgeS004G023082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G023082P03LogY = N3.frac (353323537865) (2552346793417) := rfl
  have hInt4 : (2552346793417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2552346793417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6514474153866042074535889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (353323537865 : Int) * (353323537865 : Int) * (6514474153866042074535889 : Int) = (124837522409440088758225 : Int) * 2552346793417 * 2552346793417 := rfl
  have hBridge8 : (q11EdgeS004G023082P03LogY * q11EdgeS004G023082P03LogY) = N3.frac (124837522409440088758225) (6514474153866042074535889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P03LogY ^ 2) = (q11EdgeS004G023082P03LogY * q11EdgeS004G023082P03LogY) := pow_two q11EdgeS004G023082P03LogY
  have hBridge10 : (q11EdgeS004G023082P03LogY ^ 2) = N3.frac (124837522409440088758225) (6514474153866042074535889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6514474153866042074535889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6514474153866042074535889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (124837522409440088758225 : Int) * (6514474153866042074535889 : Int) = (124837522409440088758225 : Int) * 1 * 6514474153866042074535889 := rfl
  have hBridge15 : (q11EdgeS004G023082P03LogP0 * (q11EdgeS004G023082P03LogY ^ 2)) = N3.frac (124837522409440088758225) (6514474153866042074535889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6514474153866042074535889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6514474153866042074535889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (124837522409440088758225 : Int) * 6514474153866042074535889 = (124837522409440088758225 : Int) * 6514474153866042074535889 := rfl
  have hBridge19 : (q11EdgeS004G023082P03LogP0 * (q11EdgeS004G023082P03LogY ^ 2)) = q11EdgeS004G023082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P03LogY ^ 2) 0 q11EdgeS004G023082P03LogP0 q11EdgeS004G023082P03LogP1 q11EdgeS004G023082P03LogP0_exact hBridge19
theorem q11EdgeS004G023082P03LogP2_exact : (q11EdgeS004G023082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G023082P03LogP2 := by
  have hBridge1 : q11EdgeS004G023082P03LogP2 = N3.frac (15584407001327456343714918519243166022505150625) (42438373501388684829699125597620460318274749020321) := rfl
  have hBridge2 : q11EdgeS004G023082P03LogP1 = N3.frac (124837522409440088758225) (6514474153866042074535889) := rfl
  have hBridge3 : q11EdgeS004G023082P03LogY = N3.frac (353323537865) (2552346793417) := rfl
  have hInt4 : (2552346793417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2552346793417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6514474153866042074535889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (353323537865 : Int) * (353323537865 : Int) * (6514474153866042074535889 : Int) = (124837522409440088758225 : Int) * 2552346793417 * 2552346793417 := rfl
  have hBridge8 : (q11EdgeS004G023082P03LogY * q11EdgeS004G023082P03LogY) = N3.frac (124837522409440088758225) (6514474153866042074535889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P03LogY ^ 2) = (q11EdgeS004G023082P03LogY * q11EdgeS004G023082P03LogY) := pow_two q11EdgeS004G023082P03LogY
  have hBridge10 : (q11EdgeS004G023082P03LogY ^ 2) = N3.frac (124837522409440088758225) (6514474153866042074535889) := hBridge9.trans hBridge8
  have hInt11 : (6514474153866042074535889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6514474153866042074535889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42438373501388684829699125597620460318274749020321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (124837522409440088758225 : Int) * (124837522409440088758225 : Int) * (42438373501388684829699125597620460318274749020321 : Int) = (15584407001327456343714918519243166022505150625 : Int) * 6514474153866042074535889 * 6514474153866042074535889 := rfl
  have hBridge15 : (q11EdgeS004G023082P03LogP1 * (q11EdgeS004G023082P03LogY ^ 2)) = N3.frac (15584407001327456343714918519243166022505150625) (42438373501388684829699125597620460318274749020321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42438373501388684829699125597620460318274749020321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42438373501388684829699125597620460318274749020321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15584407001327456343714918519243166022505150625 : Int) * 42438373501388684829699125597620460318274749020321 = (15584407001327456343714918519243166022505150625 : Int) * 42438373501388684829699125597620460318274749020321 := rfl
  have hBridge19 : (q11EdgeS004G023082P03LogP1 * (q11EdgeS004G023082P03LogY ^ 2)) = q11EdgeS004G023082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P03LogY ^ 2) 1 q11EdgeS004G023082P03LogP1 q11EdgeS004G023082P03LogP2 q11EdgeS004G023082P03LogP1_exact hBridge19
theorem q11EdgeS004G023082P03LogP3_exact : (q11EdgeS004G023082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G023082P03LogP3 := by
  have hBridge1 : q11EdgeS004G023082P03LogP3 = N3.frac (1945518758266051346380367543142531233329134920168019659767222832640625) (276463687306910113956809716499729815500615353681699820866001203963504800369) := rfl
  have hBridge2 : q11EdgeS004G023082P03LogP2 = N3.frac (15584407001327456343714918519243166022505150625) (42438373501388684829699125597620460318274749020321) := rfl
  have hBridge3 : q11EdgeS004G023082P03LogY = N3.frac (353323537865) (2552346793417) := rfl
  have hInt4 : (2552346793417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2552346793417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6514474153866042074535889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (353323537865 : Int) * (353323537865 : Int) * (6514474153866042074535889 : Int) = (124837522409440088758225 : Int) * 2552346793417 * 2552346793417 := rfl
  have hBridge8 : (q11EdgeS004G023082P03LogY * q11EdgeS004G023082P03LogY) = N3.frac (124837522409440088758225) (6514474153866042074535889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P03LogY ^ 2) = (q11EdgeS004G023082P03LogY * q11EdgeS004G023082P03LogY) := pow_two q11EdgeS004G023082P03LogY
  have hBridge10 : (q11EdgeS004G023082P03LogY ^ 2) = N3.frac (124837522409440088758225) (6514474153866042074535889) := hBridge9.trans hBridge8
  have hInt11 : (42438373501388684829699125597620460318274749020321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6514474153866042074535889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (276463687306910113956809716499729815500615353681699820866001203963504800369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15584407001327456343714918519243166022505150625 : Int) * (124837522409440088758225 : Int) * (276463687306910113956809716499729815500615353681699820866001203963504800369 : Int) = (1945518758266051346380367543142531233329134920168019659767222832640625 : Int) * 42438373501388684829699125597620460318274749020321 * 6514474153866042074535889 := rfl
  have hBridge15 : (q11EdgeS004G023082P03LogP2 * (q11EdgeS004G023082P03LogY ^ 2)) = N3.frac (1945518758266051346380367543142531233329134920168019659767222832640625) (276463687306910113956809716499729815500615353681699820866001203963504800369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (276463687306910113956809716499729815500615353681699820866001203963504800369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (276463687306910113956809716499729815500615353681699820866001203963504800369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1945518758266051346380367543142531233329134920168019659767222832640625 : Int) * 276463687306910113956809716499729815500615353681699820866001203963504800369 = (1945518758266051346380367543142531233329134920168019659767222832640625 : Int) * 276463687306910113956809716499729815500615353681699820866001203963504800369 := rfl
  have hBridge19 : (q11EdgeS004G023082P03LogP2 * (q11EdgeS004G023082P03LogY ^ 2)) = q11EdgeS004G023082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P03LogY ^ 2) 2 q11EdgeS004G023082P03LogP2 q11EdgeS004G023082P03LogP3 q11EdgeS004G023082P03LogP2_exact hBridge19
theorem q11EdgeS004G023082P03LogP4_exact : (q11EdgeS004G023082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G023082P03LogP4 := by
  have hBridge1 : q11EdgeS004G023082P03LogP4 = N3.frac (242873741583024239872132504695914642422288978953718677041073464373894824170239304653937890625) (1801015545443369300955039215026692101921196309175500852413847029664485771366386599268323349270943041) := rfl
  have hBridge2 : q11EdgeS004G023082P03LogP3 = N3.frac (1945518758266051346380367543142531233329134920168019659767222832640625) (276463687306910113956809716499729815500615353681699820866001203963504800369) := rfl
  have hBridge3 : q11EdgeS004G023082P03LogY = N3.frac (353323537865) (2552346793417) := rfl
  have hInt4 : (2552346793417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2552346793417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6514474153866042074535889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (353323537865 : Int) * (353323537865 : Int) * (6514474153866042074535889 : Int) = (124837522409440088758225 : Int) * 2552346793417 * 2552346793417 := rfl
  have hBridge8 : (q11EdgeS004G023082P03LogY * q11EdgeS004G023082P03LogY) = N3.frac (124837522409440088758225) (6514474153866042074535889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P03LogY ^ 2) = (q11EdgeS004G023082P03LogY * q11EdgeS004G023082P03LogY) := pow_two q11EdgeS004G023082P03LogY
  have hBridge10 : (q11EdgeS004G023082P03LogY ^ 2) = N3.frac (124837522409440088758225) (6514474153866042074535889) := hBridge9.trans hBridge8
  have hInt11 : (276463687306910113956809716499729815500615353681699820866001203963504800369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6514474153866042074535889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1801015545443369300955039215026692101921196309175500852413847029664485771366386599268323349270943041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1945518758266051346380367543142531233329134920168019659767222832640625 : Int) * (124837522409440088758225 : Int) * (1801015545443369300955039215026692101921196309175500852413847029664485771366386599268323349270943041 : Int) = (242873741583024239872132504695914642422288978953718677041073464373894824170239304653937890625 : Int) * 276463687306910113956809716499729815500615353681699820866001203963504800369 * 6514474153866042074535889 := rfl
  have hBridge15 : (q11EdgeS004G023082P03LogP3 * (q11EdgeS004G023082P03LogY ^ 2)) = N3.frac (242873741583024239872132504695914642422288978953718677041073464373894824170239304653937890625) (1801015545443369300955039215026692101921196309175500852413847029664485771366386599268323349270943041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1801015545443369300955039215026692101921196309175500852413847029664485771366386599268323349270943041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1801015545443369300955039215026692101921196309175500852413847029664485771366386599268323349270943041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (242873741583024239872132504695914642422288978953718677041073464373894824170239304653937890625 : Int) * 1801015545443369300955039215026692101921196309175500852413847029664485771366386599268323349270943041 = (242873741583024239872132504695914642422288978953718677041073464373894824170239304653937890625 : Int) * 1801015545443369300955039215026692101921196309175500852413847029664485771366386599268323349270943041 := rfl
  have hBridge19 : (q11EdgeS004G023082P03LogP3 * (q11EdgeS004G023082P03LogY ^ 2)) = q11EdgeS004G023082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P03LogY ^ 2) 3 q11EdgeS004G023082P03LogP3 q11EdgeS004G023082P03LogP4 q11EdgeS004G023082P03LogP3_exact hBridge19
theorem q11EdgeS004G023082P03LogP5_exact : (q11EdgeS004G023082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G023082P03LogP5 := by
  have hBridge1 : q11EdgeS004G023082P03LogP5 = N3.frac (30319756157535349682366265533058943230918006507422804781806687634516354105218670175904384742578867505266432119140625) (11732669221501781475552442399971928976907418402171488283845418091186122783791167846396568050319857018730255703480963429298449) := rfl
  have hBridge2 : q11EdgeS004G023082P03LogP4 = N3.frac (242873741583024239872132504695914642422288978953718677041073464373894824170239304653937890625) (1801015545443369300955039215026692101921196309175500852413847029664485771366386599268323349270943041) := rfl
  have hBridge3 : q11EdgeS004G023082P03LogY = N3.frac (353323537865) (2552346793417) := rfl
  have hInt4 : (2552346793417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2552346793417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6514474153866042074535889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (353323537865 : Int) * (353323537865 : Int) * (6514474153866042074535889 : Int) = (124837522409440088758225 : Int) * 2552346793417 * 2552346793417 := rfl
  have hBridge8 : (q11EdgeS004G023082P03LogY * q11EdgeS004G023082P03LogY) = N3.frac (124837522409440088758225) (6514474153866042074535889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P03LogY ^ 2) = (q11EdgeS004G023082P03LogY * q11EdgeS004G023082P03LogY) := pow_two q11EdgeS004G023082P03LogY
  have hBridge10 : (q11EdgeS004G023082P03LogY ^ 2) = N3.frac (124837522409440088758225) (6514474153866042074535889) := hBridge9.trans hBridge8
  have hInt11 : (1801015545443369300955039215026692101921196309175500852413847029664485771366386599268323349270943041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6514474153866042074535889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11732669221501781475552442399971928976907418402171488283845418091186122783791167846396568050319857018730255703480963429298449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (242873741583024239872132504695914642422288978953718677041073464373894824170239304653937890625 : Int) * (124837522409440088758225 : Int) * (11732669221501781475552442399971928976907418402171488283845418091186122783791167846396568050319857018730255703480963429298449 : Int) = (30319756157535349682366265533058943230918006507422804781806687634516354105218670175904384742578867505266432119140625 : Int) * 1801015545443369300955039215026692101921196309175500852413847029664485771366386599268323349270943041 * 6514474153866042074535889 := rfl
  have hBridge15 : (q11EdgeS004G023082P03LogP4 * (q11EdgeS004G023082P03LogY ^ 2)) = N3.frac (30319756157535349682366265533058943230918006507422804781806687634516354105218670175904384742578867505266432119140625) (11732669221501781475552442399971928976907418402171488283845418091186122783791167846396568050319857018730255703480963429298449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11732669221501781475552442399971928976907418402171488283845418091186122783791167846396568050319857018730255703480963429298449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11732669221501781475552442399971928976907418402171488283845418091186122783791167846396568050319857018730255703480963429298449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30319756157535349682366265533058943230918006507422804781806687634516354105218670175904384742578867505266432119140625 : Int) * 11732669221501781475552442399971928976907418402171488283845418091186122783791167846396568050319857018730255703480963429298449 = (30319756157535349682366265533058943230918006507422804781806687634516354105218670175904384742578867505266432119140625 : Int) * 11732669221501781475552442399971928976907418402171488283845418091186122783791167846396568050319857018730255703480963429298449 := rfl
  have hBridge19 : (q11EdgeS004G023082P03LogP4 * (q11EdgeS004G023082P03LogY ^ 2)) = q11EdgeS004G023082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P03LogY ^ 2) 4 q11EdgeS004G023082P03LogP4 q11EdgeS004G023082P03LogP5 q11EdgeS004G023082P03LogP4_exact hBridge19
theorem q11EdgeS004G023082P03LogP6_exact : (q11EdgeS004G023082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G023082P03LogP6 := by
  have hBridge1 : q11EdgeS004G023082P03LogP6 = N3.frac (3785043238765078334019104235147143873885660027024227691697068894481470454720289646856263667692846671636234315273214639018854477910400390625) (76432170399332972458373364010862004930604660773122875285161604959640057251321558436195913488772774297992643451210033741606309519999188148106542536161) := rfl
  have hBridge2 : q11EdgeS004G023082P03LogP5 = N3.frac (30319756157535349682366265533058943230918006507422804781806687634516354105218670175904384742578867505266432119140625) (11732669221501781475552442399971928976907418402171488283845418091186122783791167846396568050319857018730255703480963429298449) := rfl
  have hBridge3 : q11EdgeS004G023082P03LogY = N3.frac (353323537865) (2552346793417) := rfl
  have hInt4 : (2552346793417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2552346793417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6514474153866042074535889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (353323537865 : Int) * (353323537865 : Int) * (6514474153866042074535889 : Int) = (124837522409440088758225 : Int) * 2552346793417 * 2552346793417 := rfl
  have hBridge8 : (q11EdgeS004G023082P03LogY * q11EdgeS004G023082P03LogY) = N3.frac (124837522409440088758225) (6514474153866042074535889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P03LogY ^ 2) = (q11EdgeS004G023082P03LogY * q11EdgeS004G023082P03LogY) := pow_two q11EdgeS004G023082P03LogY
  have hBridge10 : (q11EdgeS004G023082P03LogY ^ 2) = N3.frac (124837522409440088758225) (6514474153866042074535889) := hBridge9.trans hBridge8
  have hInt11 : (11732669221501781475552442399971928976907418402171488283845418091186122783791167846396568050319857018730255703480963429298449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6514474153866042074535889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (76432170399332972458373364010862004930604660773122875285161604959640057251321558436195913488772774297992643451210033741606309519999188148106542536161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30319756157535349682366265533058943230918006507422804781806687634516354105218670175904384742578867505266432119140625 : Int) * (124837522409440088758225 : Int) * (76432170399332972458373364010862004930604660773122875285161604959640057251321558436195913488772774297992643451210033741606309519999188148106542536161 : Int) = (3785043238765078334019104235147143873885660027024227691697068894481470454720289646856263667692846671636234315273214639018854477910400390625 : Int) * 11732669221501781475552442399971928976907418402171488283845418091186122783791167846396568050319857018730255703480963429298449 * 6514474153866042074535889 := rfl
  have hBridge15 : (q11EdgeS004G023082P03LogP5 * (q11EdgeS004G023082P03LogY ^ 2)) = N3.frac (3785043238765078334019104235147143873885660027024227691697068894481470454720289646856263667692846671636234315273214639018854477910400390625) (76432170399332972458373364010862004930604660773122875285161604959640057251321558436195913488772774297992643451210033741606309519999188148106542536161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (76432170399332972458373364010862004930604660773122875285161604959640057251321558436195913488772774297992643451210033741606309519999188148106542536161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (76432170399332972458373364010862004930604660773122875285161604959640057251321558436195913488772774297992643451210033741606309519999188148106542536161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3785043238765078334019104235147143873885660027024227691697068894481470454720289646856263667692846671636234315273214639018854477910400390625 : Int) * 76432170399332972458373364010862004930604660773122875285161604959640057251321558436195913488772774297992643451210033741606309519999188148106542536161 = (3785043238765078334019104235147143873885660027024227691697068894481470454720289646856263667692846671636234315273214639018854477910400390625 : Int) * 76432170399332972458373364010862004930604660773122875285161604959640057251321558436195913488772774297992643451210033741606309519999188148106542536161 := rfl
  have hBridge19 : (q11EdgeS004G023082P03LogP5 * (q11EdgeS004G023082P03LogY ^ 2)) = q11EdgeS004G023082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P03LogY ^ 2) 5 q11EdgeS004G023082P03LogP5 q11EdgeS004G023082P03LogP6 q11EdgeS004G023082P03LogP5_exact hBridge19
def q11EdgeS004G023082P03LogPositive : QI := ⟨((1068503209725 : Rat) / 1099511627776), ((1068503209757 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G023082P03LogPositive_exact : logPos q11EdgeS004G023082P03LogArgument q11EdgeS004G023082P03LogK = q11EdgeS004G023082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G023082P03LogArgument q11EdgeS004G023082P03LogK q11EdgeS004G023082P03LogDown q11EdgeS004G023082P03LogUp q11EdgeS004G023082P03LogY q11EdgeS004G023082P03LogH0 q11EdgeS004G023082P03LogP6 q11EdgeS004G023082P03LogPositive
    q11EdgeS004G023082P03LogDown_exact q11EdgeS004G023082P03LogUp_exact q11EdgeS004G023082P03LogY_exact q11EdgeS004G023082P03LogH0_exact q11EdgeS004G023082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082P03LogDown = N3.frac (1452835165641) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G023082P03LogUp = N3.frac (726417582821) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G023082P03LogY = N3.frac (353323537865) (2552346793417) := rfl
  have hBridge7 : q11EdgeS004G023082P03LogH0 = N3.frac (8183281956952831793414922024655614892089703087501933323937377558055277000630652913020711148983867372195797319234097591808483132) (8130739770500734562557842583180546780996840952704841380704874737191983089167279317552821658871660913980067202512307656503825157) := rfl
  have hBridge8 : q11EdgeS004G023082P03LogP6 = N3.frac (3785043238765078334019104235147143873885660027024227691697068894481470454720289646856263667692846671636234315273214639018854477910400390625) (76432170399332972458373364010862004930604660773122875285161604959640057251321558436195913488772774297992643451210033741606309519999188148106542536161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1452835165641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1452835165640 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G023082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2552346793417 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2552346793416 rfl
  have hInt15 : (0 : Int) * 2552346793417 ≤ (353323537865 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 353323537865 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G023082P03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2552346793417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8130739770500734562557842583180546780996840952704841380704874737191983089167279317552821658871660913980067202512307656503825157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (20752467581345624349187573706766324673650048356442949250893697970692608628355395354873928444541550364129955991386458013554516024463766591469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (353323537865 : Int) * (8183281956952831793414922024655614892089703087501933323937377558055277000630652913020711148983867372195797319234097591808483132 : Int) * (20752467581345624349187573706766324673650048356442949250893697970692608628355395354873928444541550364129955991386458013554516024463766591469 : Int) = (2891346132377395164179613059634430611910114097813596747040893330522344899095388123393345787177229119754159842316274173278449903717415793180 : Int) * 2552346793417 * 8130739770500734562557842583180546780996840952704841380704874737191983089167279317552821658871660913980067202512307656503825157 := rfl
  have hBridge21 : (q11EdgeS004G023082P03LogY * q11EdgeS004G023082P03LogH0) = N3.frac (2891346132377395164179613059634430611910114097813596747040893330522344899095388123393345787177229119754159842316274173278449903717415793180) (20752467581345624349187573706766324673650048356442949250893697970692608628355395354873928444541550364129955991386458013554516024463766591469) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (20752467581345624349187573706766324673650048356442949250893697970692608628355395354873928444541550364129955991386458013554516024463766591469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (20752467581345624349187573706766324673650048356442949250893697970692608628355395354873928444541550364129955991386458013554516024463766591469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (2891346132377395164179613059634430611910114097813596747040893330522344899095388123393345787177229119754159842316274173278449903717415793180 : Int) * (20752467581345624349187573706766324673650048356442949250893697970692608628355395354873928444541550364129955991386458013554516024463766591469 : Int) = (5782692264754790328359226119268861223820228195627193494081786661044689798190776246786691574354458239508319684632548346556899807434831586360 : Int) * 1 * 20752467581345624349187573706766324673650048356442949250893697970692608628355395354873928444541550364129955991386458013554516024463766591469 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G023082P03LogY * q11EdgeS004G023082P03LogH0)) = N3.frac (5782692264754790328359226119268861223820228195627193494081786661044689798190776246786691574354458239508319684632548346556899807434831586360) (20752467581345624349187573706766324673650048356442949250893697970692608628355395354873928444541550364129955991386458013554516024463766591469) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2552346793417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (76432170399332972458373364010862004930604660773122875285161604959640057251321558436195913488772774297992643451210033741606309519999188148106542536161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (195081405032639256649808431144886948242708449531195214871413421899382583827916878560187824780668327910012596732551313908965238842185128302263004322249043119252137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (353323537865 : Int) * (3785043238765078334019104235147143873885660027024227691697068894481470454720289646856263667692846671636234315273214639018854477910400390625 : Int) * (195081405032639256649808431144886948242708449531195214871413421899382583827916878560187824780668327910012596732551313908965238842185128302263004322249043119252137 : Int) = (1337344868092475390589490092860393752371442785238811636099710867648837515749243027024786554204497288175504256598448000329650536574900158494302978515625 : Int) * 2552346793417 * 76432170399332972458373364010862004930604660773122875285161604959640057251321558436195913488772774297992643451210033741606309519999188148106542536161 := rfl
  have hBridge31 : (q11EdgeS004G023082P03LogY * q11EdgeS004G023082P03LogP6) = N3.frac (1337344868092475390589490092860393752371442785238811636099710867648837515749243027024786554204497288175504256598448000329650536574900158494302978515625) (195081405032639256649808431144886948242708449531195214871413421899382583827916878560187824780668327910012596732551313908965238842185128302263004322249043119252137) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2552346793417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2552346793417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6514474153866042074535889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (353323537865 : Int) * (353323537865 : Int) * (6514474153866042074535889 : Int) = (124837522409440088758225 : Int) * 2552346793417 * 2552346793417 := rfl
  have hBridge36 : (q11EdgeS004G023082P03LogY * q11EdgeS004G023082P03LogY) = N3.frac (124837522409440088758225) (6514474153866042074535889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G023082P03LogY ^ 2) = (q11EdgeS004G023082P03LogY * q11EdgeS004G023082P03LogY) := pow_two q11EdgeS004G023082P03LogY
  have hBridge38 : (q11EdgeS004G023082P03LogY ^ 2) = N3.frac (124837522409440088758225) (6514474153866042074535889) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6514474153866042074535889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6514474153866042074535889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6514474153866042074535889 - (124837522409440088758225 : Int) * 1) * (6514474153866042074535889 : Int) = (6389636631456601985777664 : Int) * 1 * 6514474153866042074535889 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G023082P03LogY ^ 2)) = N3.frac (6389636631456601985777664) (6514474153866042074535889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (195081405032639256649808431144886948242708449531195214871413421899382583827916878560187824780668327910012596732551313908965238842185128302263004322249043119252137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6514474153866042074535889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (191343040477462614026787105403823237514752361543277099251214446483210724006265531182114855955226735258231555913587306676409650552069094591950444497588773518835712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6389636631456601985777664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1337344868092475390589490092860393752371442785238811636099710867648837515749243027024786554204497288175504256598448000329650536574900158494302978515625 : Int) * 6514474153866042074535889 * (191343040477462614026787105403823237514752361543277099251214446483210724006265531182114855955226735258231555913587306676409650552069094591950444497588773518835712 : Int) = (1337344868092475390589490092860393752371442785238811636099710867648837515749243027024786554204497288175504256598448000329650536574900158494302978515625 : Int) * 195081405032639256649808431144886948242708449531195214871413421899382583827916878560187824780668327910012596732551313908965238842185128302263004322249043119252137 * (6389636631456601985777664 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G023082P03LogY * q11EdgeS004G023082P03LogP6) / ((1 : Rat) - (q11EdgeS004G023082P03LogY ^ 2))) = N3.frac (1337344868092475390589490092860393752371442785238811636099710867648837515749243027024786554204497288175504256598448000329650536574900158494302978515625) (191343040477462614026787105403823237514752361543277099251214446483210724006265531182114855955226735258231555913587306676409650552069094591950444497588773518835712) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (191343040477462614026787105403823237514752361543277099251214446483210724006265531182114855955226735258231555913587306676409650552069094591950444497588773518835712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (95671520238731307013393552701911618757376180771638549625607223241605362003132765591057427977613367629115777956793653338204825276034547295975222248794386759417856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1337344868092475390589490092860393752371442785238811636099710867648837515749243027024786554204497288175504256598448000329650536574900158494302978515625 : Int) * (95671520238731307013393552701911618757376180771638549625607223241605362003132765591057427977613367629115777956793653338204825276034547295975222248794386759417856 : Int) = (1337344868092475390589490092860393752371442785238811636099710867648837515749243027024786554204497288175504256598448000329650536574900158494302978515625 : Int) * 1 * 191343040477462614026787105403823237514752361543277099251214446483210724006265531182114855955226735258231555913587306676409650552069094591950444497588773518835712 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G023082P03LogY * q11EdgeS004G023082P03LogP6) / ((1 : Rat) - (q11EdgeS004G023082P03LogY ^ 2)))) = N3.frac (1337344868092475390589490092860393752371442785238811636099710867648837515749243027024786554204497288175504256598448000329650536574900158494302978515625) (95671520238731307013393552701911618757376180771638549625607223241605362003132765591057427977613367629115777956793653338204825276034547295975222248794386759417856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G023082P03LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G023082P03LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G023082P03LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G023082P03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((726417582821 : Int) * 1099511627776 - (1452835165641 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G023082P03LogUp - q11EdgeS004G023082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1452835165641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1452835165641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1452835165641 : Int) = (1 : Int) * 1099511627776 * (1452835165641 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G023082P03LogUp - q11EdgeS004G023082P03LogDown) / q11EdgeS004G023082P03LogDown) = N3.frac (1) (1452835165641) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (20752467581345624349187573706766324673650048356442949250893697970692608628355395354873928444541550364129955991386458013554516024463766591469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (95671520238731307013393552701911618757376180771638549625607223241605362003132765591057427977613367629115777956793653338204825276034547295975222248794386759417856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (22100121175146931920093910674141583932953897758248504963515268568810838622723668851534265862828687922325744708019333921125314638763980425370276339471503341425524736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((5782692264754790328359226119268861223820228195627193494081786661044689798190776246786691574354458239508319684632548346556899807434831586360 : Int) * 95671520238731307013393552701911618757376180771638549625607223241605362003132765591057427977613367629115777956793653338204825276034547295975222248794386759417856 - (1337344868092475390589490092860393752371442785238811636099710867648837515749243027024786554204497288175504256598448000329650536574900158494302978515625 : Int) * 20752467581345624349187573706766324673650048356442949250893697970692608628355395354873928444541550364129955991386458013554516024463766591469) * (22100121175146931920093910674141583932953897758248504963515268568810838622723668851534265862828687922325744708019333921125314638763980425370276339471503341425524736 : Int) = (6158217053577397883143438807783525174951312016845445840201025273434197790525273118917050863588639574134807347835523232463299049466997475121095187634761977858734465 : Int) * 20752467581345624349187573706766324673650048356442949250893697970692608628355395354873928444541550364129955991386458013554516024463766591469 * 95671520238731307013393552701911618757376180771638549625607223241605362003132765591057427977613367629115777956793653338204825276034547295975222248794386759417856 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G023082P03LogY * q11EdgeS004G023082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G023082P03LogY * q11EdgeS004G023082P03LogP6) / ((1 : Rat) - (q11EdgeS004G023082P03LogY ^ 2))))) = N3.frac (6158217053577397883143438807783525174951312016845445840201025273434197790525273118917050863588639574134807347835523232463299049466997475121095187634761977858734465) (22100121175146931920093910674141583932953897758248504963515268568810838622723668851534265862828687922325744708019333921125314638763980425370276339471503341425524736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G023082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (22100121175146931920093910674141583932953897758248504963515268568810838622723668851534265862828687922325744708019333921125314638763980425370276339471503341425524736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (10538158977101770362898784005232612577893208388447048646695741924672526656495890069739468509115547143137810091027895889818818396932592594800127191291572256768000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((6158217053577397883143438807783525174951312016845445840201025273434197790525273118917050863588639574134807347835523232463299049466997475121095187634761977858734465 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 22100121175146931920093910674141583932953897758248504963515268568810838622723668851534265862828687922325744708019333921125314638763980425370276339471503341425524736) * (10538158977101770362898784005232612577893208388447048646695741924672526656495890069739468509115547143137810091027895889818818396932592594800127191291572256768000000000000000000000 : Int) = (10240961902696437367810898194871846070738498494237930706937922642050401635202363915899336243696408731620076404156621889193768297015060124767245907725643096460618583940176640587381 : Int) * 22100121175146931920093910674141583932953897758248504963515268568810838622723668851534265862828687922325744708019333921125314638763980425370276339471503341425524736 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G023082P03LogY * q11EdgeS004G023082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G023082P03LogY * q11EdgeS004G023082P03LogP6) / ((1 : Rat) - (q11EdgeS004G023082P03LogY ^ 2))))) + ((q11EdgeS004G023082P03LogK : Rat) * L2.lo)) = N3.frac (10240961902696437367810898194871846070738498494237930706937922642050401635202363915899336243696408731620076404156621889193768297015060124767245907725643096460618583940176640587381) (10538158977101770362898784005232612577893208388447048646695741924672526656495890069739468509115547143137810091027895889818818396932592594800127191291572256768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (20752467581345624349187573706766324673650048356442949250893697970692608628355395354873928444541550364129955991386458013554516024463766591469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (95671520238731307013393552701911618757376180771638549625607223241605362003132765591057427977613367629115777956793653338204825276034547295975222248794386759417856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (22100121175146931920093910674141583932953897758248504963515268568810838622723668851534265862828687922325744708019333921125314638763980425370276339471503341425524736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((5782692264754790328359226119268861223820228195627193494081786661044689798190776246786691574354458239508319684632548346556899807434831586360 : Int) * 95671520238731307013393552701911618757376180771638549625607223241605362003132765591057427977613367629115777956793653338204825276034547295975222248794386759417856 + (1337344868092475390589490092860393752371442785238811636099710867648837515749243027024786554204497288175504256598448000329650536574900158494302978515625 : Int) * 20752467581345624349187573706766324673650048356442949250893697970692608628355395354873928444541550364129955991386458013554516024463766591469) * (22100121175146931920093910674141583932953897758248504963515268568810838622723668851534265862828687922325744708019333921125314638763980425370276339471503341425524736 : Int) = (6158217054195251212202162438235869597852813930441052406981356249312264211379036051193201142074090962177285094972606199011782025619296023018699060859129953932953215 : Int) * 20752467581345624349187573706766324673650048356442949250893697970692608628355395354873928444541550364129955991386458013554516024463766591469 * 95671520238731307013393552701911618757376180771638549625607223241605362003132765591057427977613367629115777956793653338204825276034547295975222248794386759417856 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G023082P03LogY * q11EdgeS004G023082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G023082P03LogY * q11EdgeS004G023082P03LogP6) / ((1 : Rat) - (q11EdgeS004G023082P03LogY ^ 2))))) = N3.frac (6158217054195251212202162438235869597852813930441052406981356249312264211379036051193201142074090962177285094972606199011782025619296023018699060859129953932953215) (22100121175146931920093910674141583932953897758248504963515268568810838622723668851534265862828687922325744708019333921125314638763980425370276339471503341425524736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (22100121175146931920093910674141583932953897758248504963515268568810838622723668851534265862828687922325744708019333921125314638763980425370276339471503341425524736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1452835165641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (22100121175146931920093910674141583932953897758248504963515268568810838622723668851534265862828687922325744708019333921125314638763980425370276339471503341425524736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((6158217054195251212202162438235869597852813930441052406981356249312264211379036051193201142074090962177285094972606199011782025619296023018699060859129953932953215 : Int) * 1452835165641 + (1 : Int) * 22100121175146931920093910674141583932953897758248504963515268568810838622723668851534265862828687922325744708019333921125314638763980425370276339471503341425524736) * (22100121175146931920093910674141583932953897758248504963515268568810838622723668851534265862828687922325744708019333921125314638763980425370276339471503341425524736 : Int) = (6158217054210462931809318436316289764379133010272509658077205383037683071164700276563264304325070603670166180161227007967843737809673626609215082354142092189648511 : Int) * 22100121175146931920093910674141583932953897758248504963515268568810838622723668851534265862828687922325744708019333921125314638763980425370276339471503341425524736 * 1452835165641 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G023082P03LogY * q11EdgeS004G023082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G023082P03LogY * q11EdgeS004G023082P03LogP6) / ((1 : Rat) - (q11EdgeS004G023082P03LogY ^ 2))))) + ((q11EdgeS004G023082P03LogUp - q11EdgeS004G023082P03LogDown) / q11EdgeS004G023082P03LogDown)) = N3.frac (6158217054210462931809318436316289764379133010272509658077205383037683071164700276563264304325070603670166180161227007967843737809673626609215082354142092189648511) (22100121175146931920093910674141583932953897758248504963515268568810838622723668851534265862828687922325744708019333921125314638763980425370276339471503341425524736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G023082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (22100121175146931920093910674141583932953897758248504963515268568810838622723668851534265862828687922325744708019333921125314638763980425370276339471503341425524736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (10538158977101770362898784005232612577893208388447048646695741924672526656495890069739468509115547143137810091027895889818818396932592594800127191291572256768000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((6158217054210462931809318436316289764379133010272509658077205383037683071164700276563264304325070603670166180161227007967843737809673626609215082354142092189648511 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 22100121175146931920093910674141583932953897758248504963515268568810838622723668851534265862828687922325744708019333921125314638763980425370276339471503341425524736) * (10538158977101770362898784005232612577893208388447048646695741924672526656495890069739468509115547143137810091027895889818818396932592594800127191291572256768000000000000000000000 : Int) = (10240961902998306306584997425498863817352914094109187250006395507804402196727204474053930798291952926026057991656494317814521791778766086666643380754848463909560922091856396437899 : Int) * 22100121175146931920093910674141583932953897758248504963515268568810838622723668851534265862828687922325744708019333921125314638763980425370276339471503341425524736 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G023082P03LogY * q11EdgeS004G023082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G023082P03LogY * q11EdgeS004G023082P03LogP6) / ((1 : Rat) - (q11EdgeS004G023082P03LogY ^ 2))))) + ((q11EdgeS004G023082P03LogUp - q11EdgeS004G023082P03LogDown) / q11EdgeS004G023082P03LogDown)) + ((q11EdgeS004G023082P03LogK : Rat) * L2.hi)) = N3.frac (10240961902998306306584997425498863817352914094109187250006395507804402196727204474053930798291952926026057991656494317814521791778766086666643380754848463909560922091856396437899) (10538158977101770362898784005232612577893208388447048646695741924672526656495890069739468509115547143137810091027895889818818396932592594800127191291572256768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (10538158977101770362898784005232612577893208388447048646695741924672526656495890069739468509115547143137810091027895889818818396932592594800127191291572256768000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1068503209725 : Int) * 10538158977101770362898784005232612577893208388447048646695741924672526656495890069739468509115547143137810091027895889818818396932592594800127191291572256768000000000000000000000 ≤ (10240961902696437367810898194871846070738498494237930706937922642050401635202363915899336243696408731620076404156621889193768297015060124767245907725643096460618583940176640587381 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 197563140564735105625794225496380495706061029591978741959786164442231546228563759069240326705638464935003052250078697057917759641952398602510307461868839139709897202592074694656 rfl
  have hInt114 : (10240961902696437367810898194871846070738498494237930706937922642050401635202363915899336243696408731620076404156621889193768297015060124767245907725643096460618583940176640587381 : Int) * 1099511627776 < ((1068503209725 : Int)+1) * 10538158977101770362898784005232612577893208388447048646695741924672526656495890069739468509115547143137810091027895889818818396932592594800127191291572256768000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10340595836537035257272989779736232082187147358855069904735955760230295110267326310670228182409908678202807038777817192760900637290640196197616883829703417628290102797407925305343 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G023082P03LogY * q11EdgeS004G023082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G023082P03LogY * q11EdgeS004G023082P03LogP6) / ((1 : Rat) - (q11EdgeS004G023082P03LogY ^ 2))))) + ((q11EdgeS004G023082P03LogK : Rat) * L2.lo))) = N3.frac (1068503209725) 1099511627776 := root129_rdn_cert (1068503209725 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (10538158977101770362898784005232612577893208388447048646695741924672526656495890069739468509115547143137810091027895889818818396932592594800127191291572256768000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1068503209757 : Int)-1) * 10538158977101770362898784005232612577893208388447048646695741924672526656495890069739468509115547143137810091027895889818818396932592594800127191291572256768000000000000000000000 < (10240961902998306306584997425498863817352914094109187250006395507804402196727204474053930798291952926026057991656494317814521791778766086666643380754848463909560922091856396437899 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5423043096933380870625005767740999822429378691440721146060469485789383950278620973798215051991085690732198415532351715957582108973934283761218529005923670048545441071897587482623 rfl
  have hInt118 : (10240961902998306306584997425498863817352914094109187250006395507804402196727204474053930798291952926026057991656494317814521791778766086666643380754848463909560922091856396437899 : Int) * 1099511627776 ≤ (1068503209757 : Int) * 10538158977101770362898784005232612577893208388447048646695741924672526656495890069739468509115547143137810091027895889818818396932592594800127191291572256768000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5115115880168389492273778237491612755463829697006327500635272438883142706217269095941253457124461452405611675495544173861236287958658311038908662285648586719454558928102412517376 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G023082P03LogY * q11EdgeS004G023082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G023082P03LogY * q11EdgeS004G023082P03LogP6) / ((1 : Rat) - (q11EdgeS004G023082P03LogY ^ 2))))) + ((q11EdgeS004G023082P03LogUp - q11EdgeS004G023082P03LogDown) / q11EdgeS004G023082P03LogDown)) + ((q11EdgeS004G023082P03LogK : Rat) * L2.hi))) = N3.frac (1068503209757) 1099511627776 := root129_rup_cert (1068503209757 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G023082P03LogPositive.lo = N3.frac (1068503209725) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G023082P03LogPositive.hi = N3.frac (1068503209757) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1068503209725 : Int) * 1099511627776 = (1068503209725 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G023082P03LogY * q11EdgeS004G023082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G023082P03LogY * q11EdgeS004G023082P03LogP6) / ((1 : Rat) - (q11EdgeS004G023082P03LogY ^ 2))))) + ((q11EdgeS004G023082P03LogK : Rat) * L2.lo))) = q11EdgeS004G023082P03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1068503209757 : Int) * 1099511627776 = (1068503209757 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G023082P03LogY * q11EdgeS004G023082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G023082P03LogY * q11EdgeS004G023082P03LogP6) / ((1 : Rat) - (q11EdgeS004G023082P03LogY ^ 2))))) + ((q11EdgeS004G023082P03LogUp - q11EdgeS004G023082P03LogDown) / q11EdgeS004G023082P03LogDown)) + ((q11EdgeS004G023082P03LogK : Rat) * L2.hi))) = q11EdgeS004G023082P03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G023082P03LogValue : QI := ⟨((1068503209725 : Rat) / 1099511627776), ((1068503209757 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G023082P03LogValue_exact : logI q11EdgeS004G023082P03LogArgument = q11EdgeS004G023082P03LogValue := by
  refine q11LogI082_exact q11EdgeS004G023082P03LogArgument q11EdgeS004G023082P03LogK q11EdgeS004G023082P03LogPositive q11EdgeS004G023082P03LogValue q11EdgeS004G023082P03LogK_exact q11EdgeS004G023082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082P03LogArgument = N3.frac (22027599350901880384332925769373576102961) (8335288885857821712511145787693751562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8335288885857821712511145787693751562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8335288885857821712511145787693751562499 rfl
  have hInt7 : (0 : Int) * 8335288885857821712511145787693751562500 < (22027599350901880384332925769373576102961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22027599350901880384332925769373576102960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G023082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G023082P03LogPositive.lo = N3.frac (1068503209725) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G023082P03LogPositive.hi = N3.frac (1068503209757) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G023082P03LogValue.lo = N3.frac (1068503209725) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G023082P03LogValue.hi = N3.frac (1068503209757) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1068503209725 : Int) * 1099511627776 = (1068503209725 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G023082P03LogPositive.lo = q11EdgeS004G023082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1068503209757 : Int) * 1099511627776 = (1068503209757 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G023082P03LogPositive.hi = q11EdgeS004G023082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G023082P03AtanMagnitude : Rat := ((128960317888410547719 : Rat) / 73463159209375000000)
def q11EdgeS004G023082P03AtanReduced : Rat := ((73463159209375000000 : Rat) / 128960317888410547719)
def q11EdgeS004G023082P03AtanRatio : Rat := ((17966000530339452281 : Rat) / 331383794986196095438)
def q11EdgeS004G023082P03AtanDown : Rat := ((14902529021 : Rat) / 274877906944)
def q11EdgeS004G023082P03AtanUp : Rat := ((59610116085 : Rat) / 1099511627776)
def q11EdgeS004G023082P03AtanIndex : Nat := 2
theorem q11EdgeS004G023082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G023082P03AtanArgument = q11EdgeS004G023082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G023082P03AtanArgument = N3.frac (128960317888410547719) (73463159209375000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (73463159209375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73463159209374999999 rfl
  have hInt5 : (0 : Int) * 73463159209375000000 ≤ (128960317888410547719 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 128960317888410547719 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G023082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G023082P03AtanMagnitude = N3.frac (128960317888410547719) (73463159209375000000) := rfl
  have hInt8 : (73463159209375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (73463159209375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (128960317888410547719 : Int) * 73463159209375000000 = (128960317888410547719 : Int) * 73463159209375000000 := rfl
  have hBridge11 : q11EdgeS004G023082P03AtanArgument = q11EdgeS004G023082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G023082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G023082P03AtanMagnitude = q11EdgeS004G023082P03AtanReduced := by
  have hBridge1 : q11EdgeS004G023082P03AtanMagnitude = N3.frac (128960317888410547719) (73463159209375000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (73463159209375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73463159209374999999 rfl
  have hInt5 : (1 : Int) * 73463159209375000000 < (128960317888410547719 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55497158679035547718 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G023082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (73463159209375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (128960317888410547719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (128960317888410547719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 73463159209375000000 * (128960317888410547719 : Int) = (73463159209375000000 : Int) * 1 * (128960317888410547719 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G023082P03AtanMagnitude) = N3.frac (73463159209375000000) (128960317888410547719) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G023082P03AtanReduced = N3.frac (73463159209375000000) (128960317888410547719) := rfl
  have hInt14 : (128960317888410547719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (128960317888410547719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (73463159209375000000 : Int) * 128960317888410547719 = (73463159209375000000 : Int) * 128960317888410547719 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G023082P03AtanMagnitude) = q11EdgeS004G023082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G023082P03AtanIndex_exact : atIdx q11EdgeS004G023082P03AtanReduced = q11EdgeS004G023082P03AtanIndex := by
  have hBridge1 : q11EdgeS004G023082P03AtanReduced = N3.frac (73463159209375000000) (128960317888410547719) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (128960317888410547719 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128960317888410547718 rfl
  have hInt12 : (1 : Int) * 128960317888410547719 ≤ (73463159209375000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 458744955786589452281 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G023082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (128960317888410547719 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128960317888410547718 rfl
  have hInt24 : (3 : Int) * 128960317888410547719 ≤ (73463159209375000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200824320009768356843 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G023082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (128960317888410547719 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128960317888410547718 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (73463159209375000000 : Int) * 8 < (5 : Int) * 128960317888410547719 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57096315767052738594 rfl
  have hBridge37 : q11EdgeS004G023082P03AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G023082P03AtanIndex]
theorem q11EdgeS004G023082P03AtanRatio_exact : (q11EdgeS004G023082P03AtanReduced - (q11EdgeS004G023082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G023082P03AtanReduced * ((q11EdgeS004G023082P03AtanIndex : Rat) / 4)) = q11EdgeS004G023082P03AtanRatio := by
  have hBridge1 : q11EdgeS004G023082P03AtanReduced = N3.frac (73463159209375000000) (128960317888410547719) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G023082P03AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G023082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G023082P03AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G023082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (128960317888410547719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (257920635776821095438 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((73463159209375000000 : Int) * 2 - (1 : Int) * 128960317888410547719) * (257920635776821095438 : Int) = (17966000530339452281 : Int) * 128960317888410547719 * 2 := rfl
  have hBridge16 : (q11EdgeS004G023082P03AtanReduced - ((q11EdgeS004G023082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (17966000530339452281) (257920635776821095438) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (128960317888410547719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (128960317888410547719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (73463159209375000000 : Int) * (1 : Int) * (128960317888410547719 : Int) = (36731579604687500000 : Int) * 128960317888410547719 * 2 := rfl
  have hBridge22 : (q11EdgeS004G023082P03AtanReduced * ((q11EdgeS004G023082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (36731579604687500000) (128960317888410547719) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (128960317888410547719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (128960317888410547719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 128960317888410547719 + (36731579604687500000 : Int) * 1) * (128960317888410547719 : Int) = (165691897493098047719 : Int) * 1 * 128960317888410547719 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G023082P03AtanReduced * ((q11EdgeS004G023082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (165691897493098047719) (128960317888410547719) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (257920635776821095438 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (128960317888410547719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (331383794986196095438 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (165691897493098047719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (17966000530339452281 : Int) * 128960317888410547719 * (331383794986196095438 : Int) = (17966000530339452281 : Int) * 257920635776821095438 * (165691897493098047719 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G023082P03AtanReduced - ((q11EdgeS004G023082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G023082P03AtanReduced * ((q11EdgeS004G023082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (17966000530339452281) (331383794986196095438) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G023082P03AtanRatio = N3.frac (17966000530339452281) (331383794986196095438) := rfl
  have hInt35 : (331383794986196095438 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (331383794986196095438 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (17966000530339452281 : Int) * 331383794986196095438 = (17966000530339452281 : Int) * 331383794986196095438 := rfl
  have hBridge38 : ((q11EdgeS004G023082P03AtanReduced - ((q11EdgeS004G023082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G023082P03AtanReduced * ((q11EdgeS004G023082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G023082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G023082P03AtanDown_exact : rdn q11EdgeS004G023082P03AtanRatio = q11EdgeS004G023082P03AtanDown := by
  have hBridge1 : q11EdgeS004G023082P03AtanRatio = N3.frac (17966000530339452281) (331383794986196095438) := rfl
  have hInt2 : 0 < (331383794986196095438 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (59610116084 : Int) * 331383794986196095438 ≤ (17966000530339452281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 254404024667863332264 rfl
  have hInt4 : (17966000530339452281 : Int) * 1099511627776 < ((59610116084 : Int)+1) * 331383794986196095438 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76979770318332763173 rfl
  have hBridge5 : (rdn q11EdgeS004G023082P03AtanRatio) = N3.frac (59610116084) 1099511627776 := root129_rdn_cert (59610116084 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G023082P03AtanDown = N3.frac (14902529021) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (59610116084 : Int) * 274877906944 = (14902529021 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G023082P03AtanRatio) = q11EdgeS004G023082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G023082P03AtanUp_exact : rup q11EdgeS004G023082P03AtanRatio = q11EdgeS004G023082P03AtanUp := by
  have hBridge1 : q11EdgeS004G023082P03AtanRatio = N3.frac (17966000530339452281) (331383794986196095438) := rfl
  have hInt2 : 0 < (331383794986196095438 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((59610116085 : Int)-1) * 331383794986196095438 < (17966000530339452281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254404024667863332263 rfl
  have hInt4 : (17966000530339452281 : Int) * 1099511627776 ≤ (59610116085 : Int) * 331383794986196095438 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76979770318332763174 rfl
  have hBridge5 : (rup q11EdgeS004G023082P03AtanRatio) = N3.frac (59610116085) 1099511627776 := root129_rup_cert (59610116085 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G023082P03AtanUp = N3.frac (59610116085) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (59610116085 : Int) * 1099511627776 = (59610116085 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G023082P03AtanRatio) = q11EdgeS004G023082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G023082P03AtanH0 : Rat := ((8524651403849458707770158938294905776811176952455190790452764706024304767941285471718478790723590326790052736293086733 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS004G023082P03AtanH1 : Rat := ((37578175506606604657192628824137030015016776305025534388743931776018669628758160286301779667227 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS004G023082P03AtanH2 : Rat := ((298305717707762722928314604502682274492239299403103019910118446212564733 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS004G023082P03AtanH3 : Rat := ((563901110783522613016304558422663898013962806255 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G023082P03AtanH4 : Rat := ((829137732644061832644527 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G023082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G023082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G023082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G023082P03AtanP1 : Rat := ((222085371221747218441 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G023082P03AtanP2 : Rat := ((49321912110701267600546882108320570470481 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G023082P03AtanP3 : Rat := ((10953675160471480903977211476233701477803653597222484449340121 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G023082P03AtanP4 : Rat := ((2432651014255740370020019590809814134307719355859151315604621167534440409692371361 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G023082P03AtanP5 : Rat := ((540256203553945984804461193121277214205176972236803799987413421316589815690234304496211736798959468201 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G023082P03AtanP6 : Rat := ((119982999521129922932841347349391220972974543023138598030072029618941994659652314268026467171144438366328650867672340294641 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G023082P03AtanH6_exact : hsum (-q11EdgeS004G023082P03AtanDown ^ 2) 6 0 = q11EdgeS004G023082P03AtanH6 := by
  have hBridge1 : q11EdgeS004G023082P03AtanDown = N3.frac (14902529021) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14902529021 : Int) * (14902529021 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (222085371221747218441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G023082P03AtanDown * q11EdgeS004G023082P03AtanDown) = N3.frac (222085371221747218441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P03AtanDown ^ 2) = (q11EdgeS004G023082P03AtanDown * q11EdgeS004G023082P03AtanDown) := pow_two q11EdgeS004G023082P03AtanDown
  have hBridge8 : (q11EdgeS004G023082P03AtanDown ^ 2) = N3.frac (222085371221747218441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P03AtanDown ^ 2)) = N3.frac (-222085371221747218441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (222085371221747218441) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G023082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G023082P03AtanH5_exact : hsum (-q11EdgeS004G023082P03AtanDown ^ 2) 5 1 = q11EdgeS004G023082P03AtanH5 := by
  have hBridge1 : q11EdgeS004G023082P03AtanDown = N3.frac (14902529021) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14902529021 : Int) * (14902529021 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (222085371221747218441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G023082P03AtanDown * q11EdgeS004G023082P03AtanDown) = N3.frac (222085371221747218441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P03AtanDown ^ 2) = (q11EdgeS004G023082P03AtanDown * q11EdgeS004G023082P03AtanDown) := pow_two q11EdgeS004G023082P03AtanDown
  have hBridge8 : (q11EdgeS004G023082P03AtanDown ^ 2) = N3.frac (222085371221747218441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P03AtanDown ^ 2)) = N3.frac (-222085371221747218441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (222085371221747218441) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-222085371221747218441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G023082P03AtanDown ^ 2)) * q11EdgeS004G023082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G023082P03AtanDown ^ 2)) * q11EdgeS004G023082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G023082P03AtanDown ^ 2)) * q11EdgeS004G023082P03AtanH6)) = q11EdgeS004G023082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082P03AtanDown ^ 2) 5 0 q11EdgeS004G023082P03AtanH6 q11EdgeS004G023082P03AtanH5 q11EdgeS004G023082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b83ddaa12091421d : q11EdgeS004G023082P03AtanH4 = N3.frac (829137732644061832644527) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G023082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P03AtanH4_exact : hsum (-q11EdgeS004G023082P03AtanDown ^ 2) 4 2 = q11EdgeS004G023082P03AtanH4 := by
  have hBridge1 : q11EdgeS004G023082P03AtanDown = N3.frac (14902529021) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14902529021 : Int) * (14902529021 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (222085371221747218441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G023082P03AtanDown * q11EdgeS004G023082P03AtanDown) = N3.frac (222085371221747218441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P03AtanDown ^ 2) = (q11EdgeS004G023082P03AtanDown * q11EdgeS004G023082P03AtanDown) := pow_two q11EdgeS004G023082P03AtanDown
  have hBridge8 : (q11EdgeS004G023082P03AtanDown ^ 2) = N3.frac (222085371221747218441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P03AtanDown ^ 2)) = N3.frac (-222085371221747218441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (222085371221747218441) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P03AtanH4 = N3.frac (829137732644061832644527) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b83ddaa12091421d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-222085371221747218441 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-222085371221747218441 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G023082P03AtanDown ^ 2)) * q11EdgeS004G023082P03AtanH5) = N3.frac (-222085371221747218441) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-222085371221747218441 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829137732644061832644527 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G023082P03AtanDown ^ 2)) * q11EdgeS004G023082P03AtanH5)) = N3.frac (829137732644061832644527) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829137732644061832644527 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829137732644061832644527 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G023082P03AtanDown ^ 2)) * q11EdgeS004G023082P03AtanH5)) = q11EdgeS004G023082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082P03AtanDown ^ 2) 4 1 q11EdgeS004G023082P03AtanH5 q11EdgeS004G023082P03AtanH4 q11EdgeS004G023082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2e2f5ead16f242c9 : q11EdgeS004G023082P03AtanH3 = N3.frac (563901110783522613016304558422663898013962806255) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G023082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P03AtanH3_exact : hsum (-q11EdgeS004G023082P03AtanDown ^ 2) 3 3 = q11EdgeS004G023082P03AtanH3 := by
  have hBridge1 : q11EdgeS004G023082P03AtanDown = N3.frac (14902529021) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14902529021 : Int) * (14902529021 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (222085371221747218441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G023082P03AtanDown * q11EdgeS004G023082P03AtanDown) = N3.frac (222085371221747218441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P03AtanDown ^ 2) = (q11EdgeS004G023082P03AtanDown * q11EdgeS004G023082P03AtanDown) := pow_two q11EdgeS004G023082P03AtanDown
  have hBridge8 : (q11EdgeS004G023082P03AtanDown ^ 2) = N3.frac (222085371221747218441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P03AtanDown ^ 2)) = N3.frac (-222085371221747218441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (222085371221747218441) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P03AtanH3 = N3.frac (563901110783522613016304558422663898013962806255) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_2e2f5ead16f242c9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082P03AtanH4 = N3.frac (829137732644061832644527) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b83ddaa12091421d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-222085371221747218441 : Int) * (829137732644061832644527 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-184139361148214268968097925619453713372122407 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082P03AtanDown ^ 2)) * q11EdgeS004G023082P03AtanH4) = N3.frac (-184139361148214268968097925619453713372122407) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-184139361148214268968097925619453713372122407 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563901110783522613016304558422663898013962806255 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G023082P03AtanDown ^ 2)) * q11EdgeS004G023082P03AtanH4)) = N3.frac (563901110783522613016304558422663898013962806255) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563901110783522613016304558422663898013962806255 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563901110783522613016304558422663898013962806255 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G023082P03AtanDown ^ 2)) * q11EdgeS004G023082P03AtanH4)) = q11EdgeS004G023082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082P03AtanDown ^ 2) 3 2 q11EdgeS004G023082P03AtanH4 q11EdgeS004G023082P03AtanH3 q11EdgeS004G023082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0056c1b07664162d : q11EdgeS004G023082P03AtanH2 = N3.frac (298305717707762722928314604502682274492239299403103019910118446212564733) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G023082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P03AtanH2_exact : hsum (-q11EdgeS004G023082P03AtanDown ^ 2) 2 4 = q11EdgeS004G023082P03AtanH2 := by
  have hBridge1 : q11EdgeS004G023082P03AtanDown = N3.frac (14902529021) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14902529021 : Int) * (14902529021 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (222085371221747218441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G023082P03AtanDown * q11EdgeS004G023082P03AtanDown) = N3.frac (222085371221747218441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P03AtanDown ^ 2) = (q11EdgeS004G023082P03AtanDown * q11EdgeS004G023082P03AtanDown) := pow_two q11EdgeS004G023082P03AtanDown
  have hBridge8 : (q11EdgeS004G023082P03AtanDown ^ 2) = N3.frac (222085371221747218441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P03AtanDown ^ 2)) = N3.frac (-222085371221747218441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (222085371221747218441) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P03AtanH2 = N3.frac (298305717707762722928314604502682274492239299403103019910118446212564733) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0056c1b07664162d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082P03AtanH3 = N3.frac (563901110783522613016304558422663898013962806255) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_2e2f5ead16f242c9
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-222085371221747218441 : Int) * (563901110783522613016304558422663898013962806255 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-125234187520714222990651756438278083409871590805369552071676846148455 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082P03AtanDown ^ 2)) * q11EdgeS004G023082P03AtanH3) = N3.frac (-125234187520714222990651756438278083409871590805369552071676846148455) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-125234187520714222990651756438278083409871590805369552071676846148455 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298305717707762722928314604502682274492239299403103019910118446212564733 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G023082P03AtanDown ^ 2)) * q11EdgeS004G023082P03AtanH3)) = N3.frac (298305717707762722928314604502682274492239299403103019910118446212564733) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298305717707762722928314604502682274492239299403103019910118446212564733 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298305717707762722928314604502682274492239299403103019910118446212564733 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G023082P03AtanDown ^ 2)) * q11EdgeS004G023082P03AtanH3)) = q11EdgeS004G023082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082P03AtanDown ^ 2) 2 3 q11EdgeS004G023082P03AtanH3 q11EdgeS004G023082P03AtanH2 q11EdgeS004G023082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_54d14b86f189bf7c : q11EdgeS004G023082P03AtanH1 = N3.frac (37578175506606604657192628824137030015016776305025534388743931776018669628758160286301779667227) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G023082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P03AtanH1_exact : hsum (-q11EdgeS004G023082P03AtanDown ^ 2) 1 5 = q11EdgeS004G023082P03AtanH1 := by
  have hBridge1 : q11EdgeS004G023082P03AtanDown = N3.frac (14902529021) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14902529021 : Int) * (14902529021 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (222085371221747218441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G023082P03AtanDown * q11EdgeS004G023082P03AtanDown) = N3.frac (222085371221747218441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P03AtanDown ^ 2) = (q11EdgeS004G023082P03AtanDown * q11EdgeS004G023082P03AtanDown) := pow_two q11EdgeS004G023082P03AtanDown
  have hBridge8 : (q11EdgeS004G023082P03AtanDown ^ 2) = N3.frac (222085371221747218441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P03AtanDown ^ 2)) = N3.frac (-222085371221747218441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (222085371221747218441) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P03AtanH1 = N3.frac (37578175506606604657192628824137030015016776305025534388743931776018669628758160286301779667227) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_54d14b86f189bf7c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082P03AtanH2 = N3.frac (298305717707762722928314604502682274492239299403103019910118446212564733) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0056c1b07664162d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-222085371221747218441 : Int) * (298305717707762722928314604502682274492239299403103019910118446212564733 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-66249336054698217048247497668278401214359609920967523011943728050296790868302043967403841253 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082P03AtanDown ^ 2)) * q11EdgeS004G023082P03AtanH2) = N3.frac (-66249336054698217048247497668278401214359609920967523011943728050296790868302043967403841253) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-66249336054698217048247497668278401214359609920967523011943728050296790868302043967403841253 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37578175506606604657192628824137030015016776305025534388743931776018669628758160286301779667227 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G023082P03AtanDown ^ 2)) * q11EdgeS004G023082P03AtanH2)) = N3.frac (37578175506606604657192628824137030015016776305025534388743931776018669628758160286301779667227) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37578175506606604657192628824137030015016776305025534388743931776018669628758160286301779667227 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37578175506606604657192628824137030015016776305025534388743931776018669628758160286301779667227 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G023082P03AtanDown ^ 2)) * q11EdgeS004G023082P03AtanH2)) = q11EdgeS004G023082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082P03AtanDown ^ 2) 1 4 q11EdgeS004G023082P03AtanH2 q11EdgeS004G023082P03AtanH1 q11EdgeS004G023082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_66df9435de4ba000 : q11EdgeS004G023082P03AtanH0 = N3.frac (8524651403849458707770158938294905776811176952455190790452764706024304767941285471718478790723590326790052736293086733) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G023082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P03AtanH0_exact : hsum (-q11EdgeS004G023082P03AtanDown ^ 2) 0 6 = q11EdgeS004G023082P03AtanH0 := by
  have hBridge1 : q11EdgeS004G023082P03AtanDown = N3.frac (14902529021) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14902529021 : Int) * (14902529021 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (222085371221747218441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G023082P03AtanDown * q11EdgeS004G023082P03AtanDown) = N3.frac (222085371221747218441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G023082P03AtanDown ^ 2) = (q11EdgeS004G023082P03AtanDown * q11EdgeS004G023082P03AtanDown) := pow_two q11EdgeS004G023082P03AtanDown
  have hBridge8 : (q11EdgeS004G023082P03AtanDown ^ 2) = N3.frac (222085371221747218441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G023082P03AtanDown ^ 2)) = N3.frac (-222085371221747218441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (222085371221747218441) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G023082P03AtanH0 = N3.frac (8524651403849458707770158938294905776811176952455190790452764706024304767941285471718478790723590326790052736293086733) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_66df9435de4ba000
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G023082P03AtanH1 = N3.frac (37578175506606604657192628824137030015016776305025534388743931776018669628758160286301779667227) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_54d14b86f189bf7c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-222085371221747218441 : Int) * (37578175506606604657192628824137030015016776305025534388743931776018669628758160286301779667227 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-8345563057220696639020683392445587851404083304982503574787584332659353198579201315923245099924216672132637857733107 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G023082P03AtanDown ^ 2)) * q11EdgeS004G023082P03AtanH1) = N3.frac (-8345563057220696639020683392445587851404083304982503574787584332659353198579201315923245099924216672132637857733107) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-8345563057220696639020683392445587851404083304982503574787584332659353198579201315923245099924216672132637857733107 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8524651403849458707770158938294905776811176952455190790452764706024304767941285471718478790723590326790052736293086733 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G023082P03AtanDown ^ 2)) * q11EdgeS004G023082P03AtanH1)) = N3.frac (8524651403849458707770158938294905776811176952455190790452764706024304767941285471718478790723590326790052736293086733) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8524651403849458707770158938294905776811176952455190790452764706024304767941285471718478790723590326790052736293086733 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8524651403849458707770158938294905776811176952455190790452764706024304767941285471718478790723590326790052736293086733 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G023082P03AtanDown ^ 2)) * q11EdgeS004G023082P03AtanH1)) = q11EdgeS004G023082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G023082P03AtanDown ^ 2) 0 5 q11EdgeS004G023082P03AtanH1 q11EdgeS004G023082P03AtanH0 q11EdgeS004G023082P03AtanH1_exact hBridge33
theorem q11EdgeS004G023082P03AtanP0_exact : (q11EdgeS004G023082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G023082P03AtanP0 := by
  have hBridge1 : q11EdgeS004G023082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G023082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_50731c6780d67233 : q11EdgeS004G023082P03AtanP1 = N3.frac (222085371221747218441) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G023082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P03AtanP1_exact : (q11EdgeS004G023082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G023082P03AtanP1 := by
  have hBridge1 : q11EdgeS004G023082P03AtanP1 = N3.frac (222085371221747218441) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_50731c6780d67233
  have hBridge2 : q11EdgeS004G023082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G023082P03AtanDown = N3.frac (14902529021) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14902529021 : Int) * (14902529021 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (222085371221747218441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G023082P03AtanDown * q11EdgeS004G023082P03AtanDown) = N3.frac (222085371221747218441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P03AtanDown ^ 2) = (q11EdgeS004G023082P03AtanDown * q11EdgeS004G023082P03AtanDown) := pow_two q11EdgeS004G023082P03AtanDown
  have hBridge10 : (q11EdgeS004G023082P03AtanDown ^ 2) = N3.frac (222085371221747218441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (222085371221747218441 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (222085371221747218441 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P03AtanP0 * (q11EdgeS004G023082P03AtanDown ^ 2)) = N3.frac (222085371221747218441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (222085371221747218441 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (222085371221747218441 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082P03AtanP0 * (q11EdgeS004G023082P03AtanDown ^ 2)) = q11EdgeS004G023082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P03AtanDown ^ 2) 0 q11EdgeS004G023082P03AtanP0 q11EdgeS004G023082P03AtanP1 q11EdgeS004G023082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ca1b67434a009e8b : q11EdgeS004G023082P03AtanP2 = N3.frac (49321912110701267600546882108320570470481) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G023082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P03AtanP2_exact : (q11EdgeS004G023082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G023082P03AtanP2 := by
  have hBridge1 : q11EdgeS004G023082P03AtanP2 = N3.frac (49321912110701267600546882108320570470481) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ca1b67434a009e8b
  have hBridge2 : q11EdgeS004G023082P03AtanP1 = N3.frac (222085371221747218441) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_50731c6780d67233
  have hBridge3 : q11EdgeS004G023082P03AtanDown = N3.frac (14902529021) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14902529021 : Int) * (14902529021 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (222085371221747218441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G023082P03AtanDown * q11EdgeS004G023082P03AtanDown) = N3.frac (222085371221747218441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P03AtanDown ^ 2) = (q11EdgeS004G023082P03AtanDown * q11EdgeS004G023082P03AtanDown) := pow_two q11EdgeS004G023082P03AtanDown
  have hBridge10 : (q11EdgeS004G023082P03AtanDown ^ 2) = N3.frac (222085371221747218441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (222085371221747218441 : Int) * (222085371221747218441 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (49321912110701267600546882108320570470481 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P03AtanP1 * (q11EdgeS004G023082P03AtanDown ^ 2)) = N3.frac (49321912110701267600546882108320570470481) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49321912110701267600546882108320570470481 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (49321912110701267600546882108320570470481 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082P03AtanP1 * (q11EdgeS004G023082P03AtanDown ^ 2)) = q11EdgeS004G023082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P03AtanDown ^ 2) 1 q11EdgeS004G023082P03AtanP1 q11EdgeS004G023082P03AtanP2 q11EdgeS004G023082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ab444523417f79a3 : q11EdgeS004G023082P03AtanP3 = N3.frac (10953675160471480903977211476233701477803653597222484449340121) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G023082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P03AtanP3_exact : (q11EdgeS004G023082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G023082P03AtanP3 := by
  have hBridge1 : q11EdgeS004G023082P03AtanP3 = N3.frac (10953675160471480903977211476233701477803653597222484449340121) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ab444523417f79a3
  have hBridge2 : q11EdgeS004G023082P03AtanP2 = N3.frac (49321912110701267600546882108320570470481) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ca1b67434a009e8b
  have hBridge3 : q11EdgeS004G023082P03AtanDown = N3.frac (14902529021) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14902529021 : Int) * (14902529021 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (222085371221747218441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G023082P03AtanDown * q11EdgeS004G023082P03AtanDown) = N3.frac (222085371221747218441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P03AtanDown ^ 2) = (q11EdgeS004G023082P03AtanDown * q11EdgeS004G023082P03AtanDown) := pow_two q11EdgeS004G023082P03AtanDown
  have hBridge10 : (q11EdgeS004G023082P03AtanDown ^ 2) = N3.frac (222085371221747218441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (49321912110701267600546882108320570470481 : Int) * (222085371221747218441 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (10953675160471480903977211476233701477803653597222484449340121 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P03AtanP2 * (q11EdgeS004G023082P03AtanDown ^ 2)) = N3.frac (10953675160471480903977211476233701477803653597222484449340121) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10953675160471480903977211476233701477803653597222484449340121 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (10953675160471480903977211476233701477803653597222484449340121 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082P03AtanP2 * (q11EdgeS004G023082P03AtanDown ^ 2)) = q11EdgeS004G023082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P03AtanDown ^ 2) 2 q11EdgeS004G023082P03AtanP2 q11EdgeS004G023082P03AtanP3 q11EdgeS004G023082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_562f596a38d9cbde : q11EdgeS004G023082P03AtanP4 = N3.frac (2432651014255740370020019590809814134307719355859151315604621167534440409692371361) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G023082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P03AtanP4_exact : (q11EdgeS004G023082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G023082P03AtanP4 := by
  have hBridge1 : q11EdgeS004G023082P03AtanP4 = N3.frac (2432651014255740370020019590809814134307719355859151315604621167534440409692371361) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_562f596a38d9cbde
  have hBridge2 : q11EdgeS004G023082P03AtanP3 = N3.frac (10953675160471480903977211476233701477803653597222484449340121) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ab444523417f79a3
  have hBridge3 : q11EdgeS004G023082P03AtanDown = N3.frac (14902529021) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14902529021 : Int) * (14902529021 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (222085371221747218441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G023082P03AtanDown * q11EdgeS004G023082P03AtanDown) = N3.frac (222085371221747218441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P03AtanDown ^ 2) = (q11EdgeS004G023082P03AtanDown * q11EdgeS004G023082P03AtanDown) := pow_two q11EdgeS004G023082P03AtanDown
  have hBridge10 : (q11EdgeS004G023082P03AtanDown ^ 2) = N3.frac (222085371221747218441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10953675160471480903977211476233701477803653597222484449340121 : Int) * (222085371221747218441 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (2432651014255740370020019590809814134307719355859151315604621167534440409692371361 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P03AtanP3 * (q11EdgeS004G023082P03AtanDown ^ 2)) = N3.frac (2432651014255740370020019590809814134307719355859151315604621167534440409692371361) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2432651014255740370020019590809814134307719355859151315604621167534440409692371361 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (2432651014255740370020019590809814134307719355859151315604621167534440409692371361 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082P03AtanP3 * (q11EdgeS004G023082P03AtanDown ^ 2)) = q11EdgeS004G023082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P03AtanDown ^ 2) 3 q11EdgeS004G023082P03AtanP3 q11EdgeS004G023082P03AtanP4 q11EdgeS004G023082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c86a6eea12dd8a12 : q11EdgeS004G023082P03AtanP5 = N3.frac (540256203553945984804461193121277214205176972236803799987413421316589815690234304496211736798959468201) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G023082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P03AtanP5_exact : (q11EdgeS004G023082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G023082P03AtanP5 := by
  have hBridge1 : q11EdgeS004G023082P03AtanP5 = N3.frac (540256203553945984804461193121277214205176972236803799987413421316589815690234304496211736798959468201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c86a6eea12dd8a12
  have hBridge2 : q11EdgeS004G023082P03AtanP4 = N3.frac (2432651014255740370020019590809814134307719355859151315604621167534440409692371361) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_562f596a38d9cbde
  have hBridge3 : q11EdgeS004G023082P03AtanDown = N3.frac (14902529021) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14902529021 : Int) * (14902529021 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (222085371221747218441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G023082P03AtanDown * q11EdgeS004G023082P03AtanDown) = N3.frac (222085371221747218441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P03AtanDown ^ 2) = (q11EdgeS004G023082P03AtanDown * q11EdgeS004G023082P03AtanDown) := pow_two q11EdgeS004G023082P03AtanDown
  have hBridge10 : (q11EdgeS004G023082P03AtanDown ^ 2) = N3.frac (222085371221747218441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2432651014255740370020019590809814134307719355859151315604621167534440409692371361 : Int) * (222085371221747218441 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (540256203553945984804461193121277214205176972236803799987413421316589815690234304496211736798959468201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P03AtanP4 * (q11EdgeS004G023082P03AtanDown ^ 2)) = N3.frac (540256203553945984804461193121277214205176972236803799987413421316589815690234304496211736798959468201) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (540256203553945984804461193121277214205176972236803799987413421316589815690234304496211736798959468201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (540256203553945984804461193121277214205176972236803799987413421316589815690234304496211736798959468201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082P03AtanP4 * (q11EdgeS004G023082P03AtanDown ^ 2)) = q11EdgeS004G023082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P03AtanDown ^ 2) 4 q11EdgeS004G023082P03AtanP4 q11EdgeS004G023082P03AtanP5 q11EdgeS004G023082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ac41a4899d46a23b : q11EdgeS004G023082P03AtanP6 = N3.frac (119982999521129922932841347349391220972974543023138598030072029618941994659652314268026467171144438366328650867672340294641) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G023082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P03AtanP6_exact : (q11EdgeS004G023082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G023082P03AtanP6 := by
  have hBridge1 : q11EdgeS004G023082P03AtanP6 = N3.frac (119982999521129922932841347349391220972974543023138598030072029618941994659652314268026467171144438366328650867672340294641) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_ac41a4899d46a23b
  have hBridge2 : q11EdgeS004G023082P03AtanP5 = N3.frac (540256203553945984804461193121277214205176972236803799987413421316589815690234304496211736798959468201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c86a6eea12dd8a12
  have hBridge3 : q11EdgeS004G023082P03AtanDown = N3.frac (14902529021) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14902529021 : Int) * (14902529021 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (222085371221747218441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G023082P03AtanDown * q11EdgeS004G023082P03AtanDown) = N3.frac (222085371221747218441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G023082P03AtanDown ^ 2) = (q11EdgeS004G023082P03AtanDown * q11EdgeS004G023082P03AtanDown) := pow_two q11EdgeS004G023082P03AtanDown
  have hBridge10 : (q11EdgeS004G023082P03AtanDown ^ 2) = N3.frac (222085371221747218441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (540256203553945984804461193121277214205176972236803799987413421316589815690234304496211736798959468201 : Int) * (222085371221747218441 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (119982999521129922932841347349391220972974543023138598030072029618941994659652314268026467171144438366328650867672340294641 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G023082P03AtanP5 * (q11EdgeS004G023082P03AtanDown ^ 2)) = N3.frac (119982999521129922932841347349391220972974543023138598030072029618941994659652314268026467171144438366328650867672340294641) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (119982999521129922932841347349391220972974543023138598030072029618941994659652314268026467171144438366328650867672340294641 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (119982999521129922932841347349391220972974543023138598030072029618941994659652314268026467171144438366328650867672340294641 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G023082P03AtanP5 * (q11EdgeS004G023082P03AtanDown ^ 2)) = q11EdgeS004G023082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G023082P03AtanDown ^ 2) 5 q11EdgeS004G023082P03AtanP5 q11EdgeS004G023082P03AtanP6 q11EdgeS004G023082P03AtanP5_exact hBridge19
def q11EdgeS004G023082P03AtanSeries : QI := ⟨((124784208185186551297936264169723519476694782424825453042567091596813515628865344935599973415744538328419255480445234499223908968873756444333556169332459 : Rat) / (45045 * 2 ^ 494)), ((124784208187281952510621000826906064077838930077718472468837846875432517417704061494933027867435871847803170127929547658634924648213486658611746194696469 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS004G023082P03AtanShifted : QI := ⟨((113771816495203609868136400154498684930068872628825117441142953939808489002369671161551566740055188669721017341056369576202542569306663247135958331447542144047733871867 : Rat) / (4295825958251953125 * 2 ^ 494)), ((22754363299080688580053302389434181724940652972009845169934580321265562389189950262464900924330998659095696850292012577412220046383852678111454404798807602024604380929 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS004G023082P03AtanPositive : QI := ⟨((46271907145492764279983096462036164895527942097434115490427014614010401019115401628482339510851713870464263592483037509593363047556560604423334954707009525630797205759 : Rat) / (859165191650390625 * 2 ^ 494)), ((231359535727663654433144181317298234657138040587269945050059127012636512613301234584171548482539126652753153532291498013832360432523245050915531075960243031820069694213 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G023082P03AtanValue : QI := ⟨((289442768385 : Rat) / 274877906944), ((578885536771 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_a18035e903627102 : q11EdgeS004G023082P03AtanSeries.lo = N3.frac (124784208185186551297936264169723519476694782424825453042567091596813515628865344935599973415744538328419255480445234499223908968873756444333556169332459) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G023082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f63d30f982c3a2a2 : q11EdgeS004G023082P03AtanSeries.hi = N3.frac (124784208187281952510621000826906064077838930077718472468837846875432517417704061494933027867435871847803170127929547658634924648213486658611746194696469) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G023082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P03AtanSeries_exact : atser q11EdgeS004G023082P03AtanRatio = q11EdgeS004G023082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G023082P03AtanRatio q11EdgeS004G023082P03AtanDown q11EdgeS004G023082P03AtanUp q11EdgeS004G023082P03AtanH0 q11EdgeS004G023082P03AtanP6 q11EdgeS004G023082P03AtanSeries
    q11EdgeS004G023082P03AtanDown_exact q11EdgeS004G023082P03AtanUp_exact q11EdgeS004G023082P03AtanH0_exact q11EdgeS004G023082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082P03AtanDown = N3.frac (14902529021) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G023082P03AtanUp = N3.frac (59610116085) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G023082P03AtanH0 = N3.frac (8524651403849458707770158938294905776811176952455190790452764706024304767941285471718478790723590326790052736293086733) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_66df9435de4ba000
  have hBridge7 : q11EdgeS004G023082P03AtanP6 = N3.frac (119982999521129922932841347349391220972974543023138598030072029618941994659652314268026467171144438366328650867672340294641) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_ac41a4899d46a23b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (14902529021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14902529021 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G023082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (14902529021 : Int) * (8524651403849458707770158938294905776811176952455190790452764706024304767941285471718478790723590326790052736293086733 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (127038864939774949507685951775722381595389113371129817956814255761211735335593677166330304920731290434303634676728185000202578393 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G023082P03AtanDown * q11EdgeS004G023082P03AtanH0) = N3.frac (127038864939774949507685951775722381595389113371129817956814255761211735335593677166330304920731290434303634676728185000202578393) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (14902529021 : Int) * (119982999521129922932841347349391220972974543023138598030072029618941994659652314268026467171144438366328650867672340294641 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (1788050132390267779218161612863044097232376984096536031648401852116654646731095631149076799414083766536958548779263881959875193276461 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G023082P03AtanDown * q11EdgeS004G023082P03AtanP6) = N3.frac (1788050132390267779218161612863044097232376984096536031648401852116654646731095631149076799414083766536958548779263881959875193276461) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1788050132390267779218161612863044097232376984096536031648401852116654646731095631149076799414083766536958548779263881959875193276461 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (1788050132390267779218161612863044097232376984096536031648401852116654646731095631149076799414083766536958548779263881959875193276461 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G023082P03AtanDown * q11EdgeS004G023082P03AtanP6) / (13 : Rat)) = N3.frac (1788050132390267779218161612863044097232376984096536031648401852116654646731095631149076799414083766536958548779263881959875193276461) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((127038864939774949507685951775722381595389113371129817956814255761211735335593677166330304920731290434303634676728185000202578393 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (1788050132390267779218161612863044097232376984096536031648401852116654646731095631149076799414083766536958548779263881959875193276461 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (124784208185186551297936264169723519476694782424825453042567091596813515628865344935599973415744538328419255480445234499223908968873756444333556169332459 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G023082P03AtanDown * q11EdgeS004G023082P03AtanH0) - ((q11EdgeS004G023082P03AtanDown * q11EdgeS004G023082P03AtanP6) / (13 : Rat))) = N3.frac (124784208185186551297936264169723519476694782424825453042567091596813515628865344935599973415744538328419255480445234499223908968873756444333556169332459) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((127038864939774949507685951775722381595389113371129817956814255761211735335593677166330304920731290434303634676728185000202578393 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (1788050132390267779218161612863044097232376984096536031648401852116654646731095631149076799414083766536958548779263881959875193276461 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (124784208185186563689123681634279229458554759565721046862939591385808214952290180104016675262237262191521475420045736600346652009172458426268645575207189 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G023082P03AtanDown * q11EdgeS004G023082P03AtanH0) + ((q11EdgeS004G023082P03AtanDown * q11EdgeS004G023082P03AtanP6) / (13 : Rat))) = N3.frac (124784208185186563689123681634279229458554759565721046862939591385808214952290180104016675262237262191521475420045736600346652009172458426268645575207189) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((59610116085 : Int) * 274877906944 - (14902529021 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS004G023082P03AtanUp - q11EdgeS004G023082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((124784208185186563689123681634279229458554759565721046862939591385808214952290180104016675262237262191521475420045736600346652009172458426268645575207189 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (124784208187281952510621000826906064077838930077718472468837846875432517417704061494933027867435871847803170127929547658634924648213486658611746194696469 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G023082P03AtanDown * q11EdgeS004G023082P03AtanH0) + ((q11EdgeS004G023082P03AtanDown * q11EdgeS004G023082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G023082P03AtanUp - q11EdgeS004G023082P03AtanDown)) = N3.frac (124784208187281952510621000826906064077838930077718472468837846875432517417704061494933027867435871847803170127929547658634924648213486658611746194696469) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G023082P03AtanSeries.lo = N3.frac (124784208185186551297936264169723519476694782424825453042567091596813515628865344935599973415744538328419255480445234499223908968873756444333556169332459) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a18035e903627102
  have hBridge52 : q11EdgeS004G023082P03AtanSeries.hi = N3.frac (124784208187281952510621000826906064077838930077718472468837846875432517417704061494933027867435871847803170127929547658634924648213486658611746194696469) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f63d30f982c3a2a2
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (124784208185186551297936264169723519476694782424825453042567091596813515628865344935599973415744538328419255480445234499223908968873756444333556169332459 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (124784208185186551297936264169723519476694782424825453042567091596813515628865344935599973415744538328419255480445234499223908968873756444333556169332459 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G023082P03AtanDown * q11EdgeS004G023082P03AtanH0) - ((q11EdgeS004G023082P03AtanDown * q11EdgeS004G023082P03AtanP6) / (13 : Rat))) = q11EdgeS004G023082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (124784208187281952510621000826906064077838930077718472468837846875432517417704061494933027867435871847803170127929547658634924648213486658611746194696469 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (124784208187281952510621000826906064077838930077718472468837846875432517417704061494933027867435871847803170127929547658634924648213486658611746194696469 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G023082P03AtanDown * q11EdgeS004G023082P03AtanH0) + ((q11EdgeS004G023082P03AtanDown * q11EdgeS004G023082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G023082P03AtanUp - q11EdgeS004G023082P03AtanDown)) = q11EdgeS004G023082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_706159d1b18b9633 : q11EdgeS004G023082P03AtanShifted.lo = N3.frac (113771816495203609868136400154498684930068872628825117441142953939808489002369671161551566740055188669721017341056369576202542569306663247135958331447542144047733871867) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G023082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ea64aaccf5ba5274 : q11EdgeS004G023082P03AtanShifted.hi = N3.frac (22754363299080688580053302389434181724940652972009845169934580321265562389189950262464900924330998659095696850292012577412220046383852678111454404798807602024604380929) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G023082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P03AtanShifted_exact : atanS q11EdgeS004G023082P03AtanReduced = q11EdgeS004G023082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G023082P03AtanReduced q11EdgeS004G023082P03AtanRatio q11EdgeS004G023082P03AtanIndex q11EdgeS004G023082P03AtanSeries q11EdgeS004G023082P03AtanShifted
    q11EdgeS004G023082P03AtanIndex_exact q11EdgeS004G023082P03AtanRatio_exact q11EdgeS004G023082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G023082P03AtanSeries.lo = N3.frac (124784208185186551297936264169723519476694782424825453042567091596813515628865344935599973415744538328419255480445234499223908968873756444333556169332459) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a18035e903627102
  have hBridge9 : q11EdgeS004G023082P03AtanSeries.hi = N3.frac (124784208187281952510621000826906064077838930077718472468837846875432517417704061494933027867435871847803170127929547658634924648213486658611746194696469) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f63d30f982c3a2a2
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (124784208185186551297936264169723519476694782424825453042567091596813515628865344935599973415744538328419255480445234499223908968873756444333556169332459 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (113771816495203609868136400154498684930068872628825117441142953939808489002369671161551566740055188669721017341056369576202542569306663247135958331447542144047733871867 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G023082P03AtanSeries.lo) = N3.frac (113771816495203609868136400154498684930068872628825117441142953939808489002369671161551566740055188669721017341056369576202542569306663247135958331447542144047733871867) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (124784208187281952510621000826906064077838930077718472468837846875432517417704061494933027867435871847803170127929547658634924648213486658611746194696469 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (22754363299080688580053302389434181724940652972009845169934580321265562389189950262464900924330998659095696850292012577412220046383852678111454404798807602024604380929 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G023082P03AtanSeries.hi) = N3.frac (22754363299080688580053302389434181724940652972009845169934580321265562389189950262464900924330998659095696850292012577412220046383852678111454404798807602024604380929) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G023082P03AtanShifted.lo = N3.frac (113771816495203609868136400154498684930068872628825117441142953939808489002369671161551566740055188669721017341056369576202542569306663247135958331447542144047733871867) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_706159d1b18b9633
  have hBridge21 : q11EdgeS004G023082P03AtanShifted.hi = N3.frac (22754363299080688580053302389434181724940652972009845169934580321265562389189950262464900924330998659095696850292012577412220046383852678111454404798807602024604380929) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ea64aaccf5ba5274
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (113771816495203609868136400154498684930068872628825117441142953939808489002369671161551566740055188669721017341056369576202542569306663247135958331447542144047733871867 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (113771816495203609868136400154498684930068872628825117441142953939808489002369671161551566740055188669721017341056369576202542569306663247135958331447542144047733871867 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G023082P03AtanSeries.lo) = q11EdgeS004G023082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (22754363299080688580053302389434181724940652972009845169934580321265562389189950262464900924330998659095696850292012577412220046383852678111454404798807602024604380929 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (22754363299080688580053302389434181724940652972009845169934580321265562389189950262464900924330998659095696850292012577412220046383852678111454404798807602024604380929 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G023082P03AtanSeries.hi) = q11EdgeS004G023082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G023082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_bf5d104978442a70 : q11EdgeS004G023082P03AtanPositive.lo = N3.frac (46271907145492764279983096462036164895527942097434115490427014614010401019115401628482339510851713870464263592483037509593363047556560604423334954707009525630797205759) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G023082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_353ce2de871c5b37 : q11EdgeS004G023082P03AtanPositive.hi = N3.frac (231359535727663654433144181317298234657138040587269945050059127012636512613301234584171548482539126652753153532291498013832360432523245050915531075960243031820069694213) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G023082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G023082P03AtanPositive_exact : atanP q11EdgeS004G023082P03AtanMagnitude = q11EdgeS004G023082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G023082P03AtanMagnitude q11EdgeS004G023082P03AtanReduced q11EdgeS004G023082P03AtanShifted q11EdgeS004G023082P03AtanPositive
    q11EdgeS004G023082P03AtanReduced_exact q11EdgeS004G023082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082P03AtanMagnitude = N3.frac (128960317888410547719) (73463159209375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (73463159209375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73463159209374999999 rfl
  have hInt7 : (1 : Int) * 73463159209375000000 < (128960317888410547719 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55497158679035547718 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G023082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G023082P03AtanShifted.lo = N3.frac (113771816495203609868136400154498684930068872628825117441142953939808489002369671161551566740055188669721017341056369576202542569306663247135958331447542144047733871867) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_706159d1b18b9633
  have hBridge24 : q11EdgeS004G023082P03AtanShifted.hi = N3.frac (22754363299080688580053302389434181724940652972009845169934580321265562389189950262464900924330998659095696850292012577412220046383852678111454404798807602024604380929) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ea64aaccf5ba5274
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) - (22754363299080688580053302389434181724940652972009845169934580321265562389189950262464900924330998659095696850292012577412220046383852678111454404798807602024604380929 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (46271907145492764279983096462036164895527942097434115490427014614010401019115401628482339510851713870464263592483037509593363047556560604423334954707009525630797205759 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G023082P03AtanShifted.hi) = N3.frac (46271907145492764279983096462036164895527942097434115490427014614010401019115401628482339510851713870464263592483037509593363047556560604423334954707009525630797205759) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (113771816495203609868136400154498684930068872628825117441142953939808489002369671161551566740055188669721017341056369576202542569306663247135958331447542144047733871867 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (231359535727663654433144181317298234657138040587269945050059127012636512613301234584171548482539126652753153532291498013832360432523245050915531075960243031820069694213 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G023082P03AtanShifted.lo) = N3.frac (231359535727663654433144181317298234657138040587269945050059127012636512613301234584171548482539126652753153532291498013832360432523245050915531075960243031820069694213) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G023082P03AtanPositive.lo = N3.frac (46271907145492764279983096462036164895527942097434115490427014614010401019115401628482339510851713870464263592483037509593363047556560604423334954707009525630797205759) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bf5d104978442a70
  have hBridge46 : q11EdgeS004G023082P03AtanPositive.hi = N3.frac (231359535727663654433144181317298234657138040587269945050059127012636512613301234584171548482539126652753153532291498013832360432523245050915531075960243031820069694213) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_353ce2de871c5b37
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (46271907145492764279983096462036164895527942097434115490427014614010401019115401628482339510851713870464263592483037509593363047556560604423334954707009525630797205759 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (46271907145492764279983096462036164895527942097434115490427014614010401019115401628482339510851713870464263592483037509593363047556560604423334954707009525630797205759 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G023082P03AtanShifted.hi) = q11EdgeS004G023082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (231359535727663654433144181317298234657138040587269945050059127012636512613301234584171548482539126652753153532291498013832360432523245050915531075960243031820069694213 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (231359535727663654433144181317298234657138040587269945050059127012636512613301234584171548482539126652753153532291498013832360432523245050915531075960243031820069694213 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G023082P03AtanShifted.lo) = q11EdgeS004G023082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G023082P03AtanValue_exact : atanI q11EdgeS004G023082P03AtanArgument = q11EdgeS004G023082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G023082P03AtanArgument q11EdgeS004G023082P03AtanMagnitude q11EdgeS004G023082P03AtanPositive q11EdgeS004G023082P03AtanValue
    q11EdgeS004G023082P03AtanMagnitude_exact q11EdgeS004G023082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082P03AtanArgument = N3.frac (128960317888410547719) (73463159209375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (73463159209375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73463159209374999999 rfl
  have hInt7 : (0 : Int) * 73463159209375000000 ≤ (128960317888410547719 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 128960317888410547719 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G023082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G023082P03AtanPositive.lo = N3.frac (46271907145492764279983096462036164895527942097434115490427014614010401019115401628482339510851713870464263592483037509593363047556560604423334954707009525630797205759) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bf5d104978442a70
  have hBridge10 : q11EdgeS004G023082P03AtanPositive.hi = N3.frac (231359535727663654433144181317298234657138040587269945050059127012636512613301234584171548482539126652753153532291498013832360432523245050915531075960243031820069694213) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_353ce2de871c5b37
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1157771073540 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (46271907145492764279983096462036164895527942097434115490427014614010401019115401628482339510851713870464263592483037509593363047556560604423334954707009525630797205759 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 19804832457270713555466889639692382887645858789544262665614594073818223605811408071541382439138020486288483564458394410827136973613648874132702859455428900630491561984 rfl
  have hInt13 : (46271907145492764279983096462036164895527942097434115490427014614010401019115401628482339510851713870464263592483037509593363047556560604423334954707009525630797205759 : Int) * 1099511627776 < ((1157771073540 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 24138656120536745839090625115317984688118392253063120300151257565658298261418698915433363939766665713991017720655281004274567421534332629499122446144571099369508438015 rfl
  have hBridge14 : (rdn q11EdgeS004G023082P03AtanPositive.lo) = N3.frac (1157771073540) 1099511627776 := root129_rdn_cert (1157771073540 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1157771073542 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (231359535727663654433144181317298234657138040587269945050059127012636512613301234584171548482539126652753153532291498013832360432523245050915531075960243031820069694213 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 99025463046018612998965550433091347993440725676352027335166017423981894742700661659693370511414466596323622701694076801385491794722700019147522529046193429902197260287 rfl
  have hInt17 : (231359535727663654433144181317298234657138040587269945050059127012636512613301234584171548482539126652753153532291498013832360432523245050915531075960243031820069694213 : Int) * 1099511627776 ≤ (1157771073542 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 120691979843018683973822023341960489885380529536684887493663240773400714593449873275180361383108964405073883723874300274123030181017207499011603998953806570097802739712 rfl
  have hBridge18 : (rup q11EdgeS004G023082P03AtanPositive.hi) = N3.frac (1157771073542) 1099511627776 := root129_rup_cert (1157771073542 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G023082P03AtanValue.lo = N3.frac (289442768385) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G023082P03AtanValue.hi = N3.frac (578885536771) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1157771073540 : Int) * 274877906944 = (289442768385 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G023082P03AtanPositive.lo) = q11EdgeS004G023082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1157771073542 : Int) * 549755813888 = (578885536771 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G023082P03AtanPositive.hi) = q11EdgeS004G023082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G023082P03 : EV := ⟨⟨((133162113661 : Rat) / 1099511627776), ((66581056843 : Rat) / 549755813888)⟩, ⟨((1068503209725 : Rat) / 2199023255552), ((1068503209757 : Rat) / 2199023255552)⟩, ⟨((289442768385 : Rat) / 274877906944), ((578885536771 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G023082P03AtU_exact : edge q11EdgeS004G023082P03U q11EdgeS004G023082Y = q11EdgeS004G023082P03 := by
  refine q11Edge082_exact q11EdgeS004G023082P03U q11EdgeS004G023082Y q11EdgeS004G023082P03LogArgument q11EdgeS004G023082P03AtanArgument q11EdgeS004G023082P03LogValue q11EdgeS004G023082P03AtanValue q11EdgeS004G023082P03
    q11EdgeS004G023082P03LogArgument_exact q11EdgeS004G023082P03AtanArgument_exact q11EdgeS004G023082P03LogValue_exact q11EdgeS004G023082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G023082P03U = N3.frac (128960317888410547719) (91297803291524061250) := rfl
  have hBridge5 : q11EdgeS004G023082Y = N3.frac (58770527367500000) (73038242633219249) := rfl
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
  have hInt17 : 0 < (91297803291524061250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91297803291524061249 rfl
  have hInt18 : (0 : Int) * 91297803291524061250 ≤ (128960317888410547719 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 128960317888410547719 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G023082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (73038242633219249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73038242633219248 rfl
  have hInt22 : (0 : Int) * 73038242633219249 ≤ (58770527367500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58770527367500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G023082P03LogValue.lo = N3.frac (1068503209725) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G023082P03LogValue.hi = N3.frac (1068503209757) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1068503209725 : Int) * (2199023255552 : Int) = (1068503209725 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P03LogValue.lo) = N3.frac (1068503209725) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1068503209757 : Int) * (2199023255552 : Int) = (1068503209757 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P03LogValue.hi) = N3.frac (1068503209757) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G023082P03AtanValue.lo = N3.frac (289442768385) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G023082P03AtanValue.hi = N3.frac (578885536771) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1068503209725 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1130520045827 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P03LogValue.lo) - (1 : Rat)) = N3.frac (-1130520045827) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (91297803291524061250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (200765992618873342497715650560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (128960317888410547719 : Int) * (-1130520045827 : Int) * (200765992618873342497715650560000 : Int) = (-145792224489070380279474050318613 : Int) * 91297803291524061250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G023082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P03LogValue.lo) - (1 : Rat))) = N3.frac (-145792224489070380279474050318613) (200765992618873342497715650560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (627393726933979195305361408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (58770527367500000 : Int) * (289442768385 : Int) * (627393726933979195305361408 : Int) = (531584504396737696140234375 : Int) * 73038242633219249 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G023082Y * q11EdgeS004G023082P03AtanValue.lo) = N3.frac (531584504396737696140234375) (627393726933979195305361408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (200765992618873342497715650560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (627393726933979195305361408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (200765992618873342497715650560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-145792224489070380279474050318613 : Int) * 627393726933979195305361408 + (531584504396737696140234375 : Int) * 200765992618873342497715650560000) * (200765992618873342497715650560000 : Int) = (24314816917885682485400949681387 : Int) * 200765992618873342497715650560000 * 627393726933979195305361408 := rfl
  have hBridge57 : ((q11EdgeS004G023082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082P03AtanValue.lo)) = N3.frac (24314816917885682485400949681387) (200765992618873342497715650560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1068503209757 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1130520045795 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P03LogValue.hi) - (1 : Rat)) = N3.frac (-1130520045795) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (91297803291524061250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (40153198523774668499543130112000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (128960317888410547719 : Int) * (-1130520045795 : Int) * (40153198523774668499543130112000 : Int) = (-29158444896988730021408982558321 : Int) * 91297803291524061250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G023082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P03LogValue.hi) - (1 : Rat))) = N3.frac (-29158444896988730021408982558321) (40153198523774668499543130112000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (73038242633219249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1254787453867958390610722816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (58770527367500000 : Int) * (578885536771 : Int) * (1254787453867958390610722816 : Int) = (1063169008795311971260703125 : Int) * 73038242633219249 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G023082Y * q11EdgeS004G023082P03AtanValue.hi) = N3.frac (1063169008795311971260703125) (1254787453867958390610722816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (40153198523774668499543130112000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1254787453867958390610722816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (40153198523774668499543130112000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-29158444896988730021408982558321 : Int) * 1254787453867958390610722816 + (1063169008795311971260703125 : Int) * 40153198523774668499543130112000) * (40153198523774668499543130112000 : Int) = (4862963384461253058933517441679 : Int) * 40153198523774668499543130112000 * 1254787453867958390610722816 := rfl
  have hBridge77 : ((q11EdgeS004G023082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082P03AtanValue.hi)) = N3.frac (4862963384461253058933517441679) (40153198523774668499543130112000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (200765992618873342497715650560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (133162113661 : Int) * 200765992618873342497715650560000 ≤ (24314816917885682485400949681387 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82010990364098447468810639245312 rfl
  have hInt80 : (24314816917885682485400949681387 : Int) * 1099511627776 < ((133162113661 : Int)+1) * 200765992618873342497715650560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118755002254774895028905011314687 rfl
  have hBridge81 : (rdn ((q11EdgeS004G023082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082P03AtanValue.lo))) = N3.frac (133162113661) 1099511627776 := root129_rdn_cert (133162113661 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (40153198523774668499543130112000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((133162113686 : Int)-1) * 40153198523774668499543130112000 < (4862963384461253058933517441679 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24821873569300358330873653755903 rfl
  have hInt84 : (4862963384461253058933517441679 : Int) * 1099511627776 ≤ (133162113686 : Int) * 40153198523774668499543130112000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15331324954474310168669476356096 rfl
  have hBridge85 : (rup ((q11EdgeS004G023082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082P03AtanValue.hi))) = N3.frac (133162113686) 1099511627776 := root129_rup_cert (133162113686 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G023082P03.g.lo = N3.frac (133162113661) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (133162113661 : Int) * 1099511627776 = (133162113661 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G023082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082P03AtanValue.lo))) = q11EdgeS004G023082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G023082P03.g.hi = N3.frac (66581056843) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (133162113686 : Int) * 549755813888 = (66581056843 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G023082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G023082Y * q11EdgeS004G023082P03AtanValue.hi))) = q11EdgeS004G023082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G023082P03.l.lo = N3.frac (1068503209725) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1068503209725 : Int) * 2199023255552 = (1068503209725 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P03LogValue.lo) = q11EdgeS004G023082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G023082P03.l.hi = N3.frac (1068503209757) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1068503209757 : Int) * 2199023255552 = (1068503209757 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G023082P03LogValue.hi) = q11EdgeS004G023082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G023082P03.a.lo = N3.frac (289442768385) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (289442768385 : Int) * 274877906944 = (289442768385 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G023082P03AtanValue.lo = q11EdgeS004G023082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G023082P03.a.hi = N3.frac (578885536771) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (578885536771 : Int) * 549755813888 = (578885536771 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G023082P03AtanValue.hi = q11EdgeS004G023082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G023082P03_exact : edge (q11EdgeS004G023082X - pinnedEdge 3) q11EdgeS004G023082Y = q11EdgeS004G023082P03 := by
  rw [q11EdgeS004G023082P03U_exact]
  exact q11EdgeS004G023082P03AtU_exact

end Li2Lean.P0.Q11Data
end
