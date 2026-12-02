/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G017.Coordinates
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
def q11EdgeS004G017082P07U : Rat := ((43300718565076540867 : Rat) / 44358899729394180625)
def q11EdgeS004G017082P07LogArgument : Rat := ((2959907299381496341726792206464321111689 : Rat) / 1967711985202447111080134479615125390625)
def q11EdgeS004G017082P07AtanArgument : Rat := ((43300718565076540867 : Rat) / 32938656182812500000)
theorem q11EdgeS004G017082P07U_exact : q11EdgeS004G017082X - pinnedEdge 7 = q11EdgeS004G017082P07U := by
  have hBridge1 : q11EdgeS004G017082X = N3.frac (745635846085159952561) (354871197835153445000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (354871197835153445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44358899729394180625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((745635846085159952561 : Int) * 32 - (36 : Int) * 354871197835153445000) * (44358899729394180625 : Int) = (43300718565076540867 : Int) * 354871197835153445000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G017082X - pinnedEdge 7) = N3.frac (43300718565076540867) (44358899729394180625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G017082P07U = N3.frac (43300718565076540867) (44358899729394180625) := rfl
  have hInt9 : (44358899729394180625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (44358899729394180625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (43300718565076540867 : Int) * 44358899729394180625 = (43300718565076540867 : Int) * 44358899729394180625 := rfl
  have hBridge12 : (q11EdgeS004G017082X - pinnedEdge 7) = q11EdgeS004G017082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G017082P07LogArgument_exact : q11EdgeS004G017082P07U ^ 2 + q11EdgeS004G017082Y ^ 2 = q11EdgeS004G017082P07LogArgument := by
  have hBridge1 : q11EdgeS004G017082P07U = N3.frac (43300718565076540867) (44358899729394180625) := rfl
  have hInt2 : (44358899729394180625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (44358899729394180625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1967711985202447111080134479615125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43300718565076540867 : Int) * (43300718565076540867 : Int) * (1967711985202447111080134479615125390625 : Int) = (1874952228251964208306382050214321111689 : Int) * 44358899729394180625 * 44358899729394180625 := rfl
  have hBridge6 : (q11EdgeS004G017082P07U * q11EdgeS004G017082P07U) = N3.frac (1874952228251964208306382050214321111689) (1967711985202447111080134479615125390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P07U ^ 2) = (q11EdgeS004G017082P07U * q11EdgeS004G017082P07U) := pow_two q11EdgeS004G017082P07U
  have hBridge8 : (q11EdgeS004G017082P07U ^ 2) = N3.frac (1874952228251964208306382050214321111689) (1967711985202447111080134479615125390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082Y = N3.frac (52701849892500000) (70974239567030689) := rfl
  have hInt10 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5037342682118264604365144267814721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52701849892500000 : Int) * (52701849892500000 : Int) * (5037342682118264604365144267814721 : Int) = (2777484982091602261556250000000000 : Int) * 70974239567030689 * 70974239567030689 := rfl
  have hBridge14 : (q11EdgeS004G017082Y * q11EdgeS004G017082Y) = N3.frac (2777484982091602261556250000000000) (5037342682118264604365144267814721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G017082Y ^ 2) = (q11EdgeS004G017082Y * q11EdgeS004G017082Y) := pow_two q11EdgeS004G017082Y
  have hBridge16 : (q11EdgeS004G017082Y ^ 2) = N3.frac (2777484982091602261556250000000000) (5037342682118264604365144267814721) := hBridge15.trans hBridge14
  have hInt17 : (1967711985202447111080134479615125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5037342682118264604365144267814721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1967711985202447111080134479615125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1874952228251964208306382050214321111689 : Int) * 5037342682118264604365144267814721 + (2777484982091602261556250000000000 : Int) * 1967711985202447111080134479615125390625) * (1967711985202447111080134479615125390625 : Int) = (2959907299381496341726792206464321111689 : Int) * 1967711985202447111080134479615125390625 * 5037342682118264604365144267814721 := rfl
  have hBridge21 : ((q11EdgeS004G017082P07U ^ 2) + (q11EdgeS004G017082Y ^ 2)) = N3.frac (2959907299381496341726792206464321111689) (1967711985202447111080134479615125390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G017082P07LogArgument = N3.frac (2959907299381496341726792206464321111689) (1967711985202447111080134479615125390625) := rfl
  have hInt23 : (1967711985202447111080134479615125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1967711985202447111080134479615125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2959907299381496341726792206464321111689 : Int) * 1967711985202447111080134479615125390625 = (2959907299381496341726792206464321111689 : Int) * 1967711985202447111080134479615125390625 := rfl
  have hBridge26 : ((q11EdgeS004G017082P07U ^ 2) + (q11EdgeS004G017082Y ^ 2)) = q11EdgeS004G017082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G017082P07AtanArgument_exact : q11EdgeS004G017082P07U / q11EdgeS004G017082Y = q11EdgeS004G017082P07AtanArgument := by
  have hBridge1 : q11EdgeS004G017082P07U = N3.frac (43300718565076540867) (44358899729394180625) := rfl
  have hBridge2 : q11EdgeS004G017082Y = N3.frac (52701849892500000) (70974239567030689) := rfl
  have hInt3 : (44358899729394180625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32938656182812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52701849892500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43300718565076540867 : Int) * 70974239567030689 * (32938656182812500000 : Int) = (43300718565076540867 : Int) * 44358899729394180625 * (52701849892500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G017082P07U / q11EdgeS004G017082Y) = N3.frac (43300718565076540867) (32938656182812500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G017082P07AtanArgument = N3.frac (43300718565076540867) (32938656182812500000) := rfl
  have hInt10 : (32938656182812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (32938656182812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (43300718565076540867 : Int) * 32938656182812500000 = (43300718565076540867 : Int) * 32938656182812500000 := rfl
  have hBridge13 : (q11EdgeS004G017082P07U / q11EdgeS004G017082Y) = q11EdgeS004G017082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G017082P07LogK : Int := 1
def q11EdgeS004G017082P07LogDown : Rat := ((413481815083 : Rat) / 549755813888)
def q11EdgeS004G017082P07LogUp : Rat := ((826963630167 : Rat) / 1099511627776)
def q11EdgeS004G017082P07LogY : Rat := ((-136273998805 : Rat) / 963237628971)
theorem q11EdgeS004G017082P07LogK_exact : logRed q11EdgeS004G017082P07LogArgument = q11EdgeS004G017082P07LogK := by
  have hBridge1 : q11EdgeS004G017082P07LogArgument = N3.frac (2959907299381496341726792206464321111689) (1967711985202447111080134479615125390625) := rfl
  have hInt2 : (1967711985202447111080134479615125390625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (735642549483012177517907724648307016334 : Int) * 2959907299381496341726792206464321111689 + (-1106581536487595834281076677448986129757 : Int) * 1967711985202447111080134479615125390625 = 1 := rfl
  have hBridge4 : q11EdgeS004G017082P07LogArgument.num = (2959907299381496341726792206464321111689 : Int) ∧ q11EdgeS004G017082P07LogArgument.den = (1967711985202447111080134479615125390625 : Nat) := N3.canonical hInt2 (735642549483012177517907724648307016334) (-1106581536487595834281076677448986129757) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 131 ≤ 2959907299381496341726792206464321111689 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2959907299381496341726792206464321111689 : Nat) < 2 ^ (131 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2959907299381496341726792206464321111689 = 131 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 1967711985202447111080134479615125390625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1967711985202447111080134479615125390625 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1967711985202447111080134479615125390625 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1967711985202447111080134479615125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3935423970404894222160268959230250781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2959907299381496341726792206464321111689 : Int) * 1 * (3935423970404894222160268959230250781250 : Int) = (2959907299381496341726792206464321111689 : Int) * 1967711985202447111080134479615125390625 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G017082P07LogArgument / pow2z (1 : Int)) = N3.frac (2959907299381496341726792206464321111689) (3935423970404894222160268959230250781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3935423970404894222160268959230250781250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3935423970404894222160268959230250781249 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (2959907299381496341726792206464321111689 : Int) * 3 ≤ (4 : Int) * 3935423970404894222160268959230250781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6861973983475087863460699217528039789933 rfl
  have hBridge42 : (q11EdgeS004G017082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3935423970404894222160268959230250781250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3935423970404894222160268959230250781249 rfl
  have hInt45 : (2 : Int) * 3935423970404894222160268959230250781250 ≤ (2959907299381496341726792206464321111689 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1008873957334700580859838700932461772567 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G017082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (131 : Int) - 130 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G017082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G017082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2959907299381496341726792206464321111689 : Int) - (Nat.log2 1967711985202447111080134479615125390625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G017082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G017082P07LogDown_exact : rdn (q11EdgeS004G017082P07LogArgument / pow2z q11EdgeS004G017082P07LogK) = q11EdgeS004G017082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G017082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G017082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G017082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P07LogArgument = N3.frac (2959907299381496341726792206464321111689) (1967711985202447111080134479615125390625) := rfl
  have hInt10 : (1967711985202447111080134479615125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3935423970404894222160268959230250781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2959907299381496341726792206464321111689 : Int) * 1 * (3935423970404894222160268959230250781250 : Int) = (2959907299381496341726792206464321111689 : Int) * 1967711985202447111080134479615125390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P07LogArgument / pow2z q11EdgeS004G017082P07LogK) = N3.frac (2959907299381496341726792206464321111689) (3935423970404894222160268959230250781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3935423970404894222160268959230250781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (826963630166 : Int) * 3935423970404894222160268959230250781250 ≤ (2959907299381496341726792206464321111689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 688925895719548420521536074876723486164 rfl
  have hInt18 : (2959907299381496341726792206464321111689 : Int) * 1099511627776 < ((826963630166 : Int)+1) * 3935423970404894222160268959230250781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3246498074685345801638732884353527295085 rfl
  have hBridge19 : (rdn (q11EdgeS004G017082P07LogArgument / pow2z q11EdgeS004G017082P07LogK)) = N3.frac (826963630166) 1099511627776 := root129_rdn_cert (826963630166 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G017082P07LogDown = N3.frac (413481815083) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826963630166 : Int) * 549755813888 = (413481815083 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G017082P07LogArgument / pow2z q11EdgeS004G017082P07LogK)) = q11EdgeS004G017082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G017082P07LogUp_exact : rup (q11EdgeS004G017082P07LogArgument / pow2z q11EdgeS004G017082P07LogK) = q11EdgeS004G017082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G017082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G017082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G017082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P07LogArgument = N3.frac (2959907299381496341726792206464321111689) (1967711985202447111080134479615125390625) := rfl
  have hInt10 : (1967711985202447111080134479615125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3935423970404894222160268959230250781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2959907299381496341726792206464321111689 : Int) * 1 * (3935423970404894222160268959230250781250 : Int) = (2959907299381496341726792206464321111689 : Int) * 1967711985202447111080134479615125390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P07LogArgument / pow2z q11EdgeS004G017082P07LogK) = N3.frac (2959907299381496341726792206464321111689) (3935423970404894222160268959230250781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3935423970404894222160268959230250781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((826963630167 : Int)-1) * 3935423970404894222160268959230250781250 < (2959907299381496341726792206464321111689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 688925895719548420521536074876723486163 rfl
  have hInt18 : (2959907299381496341726792206464321111689 : Int) * 1099511627776 ≤ (826963630167 : Int) * 3935423970404894222160268959230250781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3246498074685345801638732884353527295086 rfl
  have hBridge19 : (rup (q11EdgeS004G017082P07LogArgument / pow2z q11EdgeS004G017082P07LogK)) = N3.frac (826963630167) 1099511627776 := root129_rup_cert (826963630167 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G017082P07LogUp = N3.frac (826963630167) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826963630167 : Int) * 1099511627776 = (826963630167 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G017082P07LogArgument / pow2z q11EdgeS004G017082P07LogK)) = q11EdgeS004G017082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G017082P07LogY_exact : logCoordinate q11EdgeS004G017082P07LogDown = q11EdgeS004G017082P07LogY := by
  have hBridge1 : q11EdgeS004G017082P07LogDown = N3.frac (413481815083) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((413481815083 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-136273998805 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G017082P07LogDown - (1 : Rat)) = N3.frac (-136273998805) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((413481815083 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (963237628971 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G017082P07LogDown + (1 : Rat)) = N3.frac (963237628971) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (963237628971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (963237628971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-136273998805 : Int) * 549755813888 * (963237628971 : Int) = (-136273998805 : Int) * 549755813888 * (963237628971 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G017082P07LogDown - (1 : Rat)) / (q11EdgeS004G017082P07LogDown + (1 : Rat))) = N3.frac (-136273998805) (963237628971) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G017082P07LogDown = ((q11EdgeS004G017082P07LogDown - (1 : Rat)) / (q11EdgeS004G017082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G017082P07LogDown = N3.frac (-136273998805) (963237628971) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G017082P07LogY = N3.frac (-136273998805) (963237628971) := rfl
  have hInt23 : (963237628971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (963237628971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-136273998805 : Int) * 963237628971 = (-136273998805 : Int) * 963237628971 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G017082P07LogDown = q11EdgeS004G017082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G017082P07LogH0 : Rat := ((7614651295188821049775274747776368125194959413963220636159369222222727386267820805011653935757874200906376706908951921636 : Rat) / 7563574433517043465737096011928771941685716233974796059623378648182636647247925206098969846389796276271138210769855192211)
def q11EdgeS004G017082P07LogH1 : Rat := ((2750414855055704560889703204004177727029077034063044901928067194848412366164657657106392873451737 : Rat) / 8151925559001797859088892255180006153056385893820144966879249156713458914430500433881183138774571)
def q11EdgeS004G017082P07LogH2 : Rat := ((8913640508489856006784711368046906059766534126706758541806575617356554656 : Rat) / 43930215074650808541439358688130624120264091872110176398483821960052352655)
def q11EdgeS004G017082P07LogH3 : Rat := ((9619315720952394297479694706199986389677694038791 : Rat) / 66286407930298720072376259262630878533149102712637)
def q11EdgeS004G017082P07LogH4 : Rat := ((1152581050363906524062164 : Rat) / 10206094028522412443707251)
def q11EdgeS004G017082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G017082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G017082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G017082P07LogP1 : Rat := ((18570602750305141428025 : Rat) / 927826729865673858518841)
def q11EdgeS004G017082P07LogP2 : Rat := ((344867286509640882984933095428597136255400625 : Rat) / 860862440653230130810081289125076344586351983281)
def q11EdgeS004G017082P07LogP3 : Rat := ((6404393379346208179357085387496262816484833278556117197830977515625 : Rat) / 798731183175469246207988339784193165822983488583821389063342217455497321)
def q11EdgeS004G017082P07LogP4 : Rat := ((118933445304522732559048740633740870236078460331218636600734901298699198880449479250390625 : Rat) / 741084141727436169008081114107273286641489626710922269716295377883041719493681857625562103524961)
def q11EdgeS004G017082P07LogP5 : Rat := ((2208665766475435966038740377801128242946069337284337923970269579339443693698814521224675914551550551851572265625 : Rat) / 687597675774276678703372364720797449244156021270436005420307149834785149749811382372633622399072388751921655524532290201)
def q11EdgeS004G017082P07LogP6 : Rat := ((41016254557413544384380184368291177742911407618171926113451187417909368178757216504499236863885893975412908520709321037724297119140625 : Rat) / 637971502976885006238439037736868774437321045388854059563345405392802085340882768386225629018125296054231673780900515776177247506879123438177041)
theorem q11EdgeS004G017082P07LogH6_exact : hsum (q11EdgeS004G017082P07LogY ^ 2) 6 0 = q11EdgeS004G017082P07LogH6 := by
  have hBridge1 : q11EdgeS004G017082P07LogY = N3.frac (-136273998805) (963237628971) := rfl
  have hInt2 : (963237628971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963237628971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927826729865673858518841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136273998805 : Int) * (-136273998805 : Int) * (927826729865673858518841 : Int) = (18570602750305141428025 : Int) * 963237628971 * 963237628971 := rfl
  have hBridge6 : (q11EdgeS004G017082P07LogY * q11EdgeS004G017082P07LogY) = N3.frac (18570602750305141428025) (927826729865673858518841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P07LogY ^ 2) = (q11EdgeS004G017082P07LogY * q11EdgeS004G017082P07LogY) := pow_two q11EdgeS004G017082P07LogY
  have hBridge8 : (q11EdgeS004G017082P07LogY ^ 2) = N3.frac (18570602750305141428025) (927826729865673858518841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G017082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G017082P07LogH5_exact : hsum (q11EdgeS004G017082P07LogY ^ 2) 5 1 = q11EdgeS004G017082P07LogH5 := by
  have hBridge1 : q11EdgeS004G017082P07LogY = N3.frac (-136273998805) (963237628971) := rfl
  have hInt2 : (963237628971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963237628971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927826729865673858518841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136273998805 : Int) * (-136273998805 : Int) * (927826729865673858518841 : Int) = (18570602750305141428025 : Int) * 963237628971 * 963237628971 := rfl
  have hBridge6 : (q11EdgeS004G017082P07LogY * q11EdgeS004G017082P07LogY) = N3.frac (18570602750305141428025) (927826729865673858518841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P07LogY ^ 2) = (q11EdgeS004G017082P07LogY * q11EdgeS004G017082P07LogY) := pow_two q11EdgeS004G017082P07LogY
  have hBridge8 : (q11EdgeS004G017082P07LogY ^ 2) = N3.frac (18570602750305141428025) (927826729865673858518841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (927826729865673858518841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18570602750305141428025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 927826729865673858518841 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G017082P07LogY ^ 2) * q11EdgeS004G017082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G017082P07LogY ^ 2) * q11EdgeS004G017082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G017082P07LogY ^ 2) * q11EdgeS004G017082P07LogH6)) = q11EdgeS004G017082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082P07LogY ^ 2) 5 0 q11EdgeS004G017082P07LogH6 q11EdgeS004G017082P07LogH5 q11EdgeS004G017082P07LogH6_exact hBridge32
theorem q11EdgeS004G017082P07LogH4_exact : hsum (q11EdgeS004G017082P07LogY ^ 2) 4 2 = q11EdgeS004G017082P07LogH4 := by
  have hBridge1 : q11EdgeS004G017082P07LogY = N3.frac (-136273998805) (963237628971) := rfl
  have hInt2 : (963237628971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963237628971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927826729865673858518841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136273998805 : Int) * (-136273998805 : Int) * (927826729865673858518841 : Int) = (18570602750305141428025 : Int) * 963237628971 * 963237628971 := rfl
  have hBridge6 : (q11EdgeS004G017082P07LogY * q11EdgeS004G017082P07LogY) = N3.frac (18570602750305141428025) (927826729865673858518841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P07LogY ^ 2) = (q11EdgeS004G017082P07LogY * q11EdgeS004G017082P07LogY) := pow_two q11EdgeS004G017082P07LogY
  have hBridge8 : (q11EdgeS004G017082P07LogY ^ 2) = N3.frac (18570602750305141428025) (927826729865673858518841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P07LogH4 = N3.frac (1152581050363906524062164) (10206094028522412443707251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (927826729865673858518841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10206094028522412443707251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18570602750305141428025 : Int) * (1 : Int) * (10206094028522412443707251 : Int) = (18570602750305141428025 : Int) * 927826729865673858518841 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G017082P07LogY ^ 2) * q11EdgeS004G017082P07LogH5) = N3.frac (18570602750305141428025) (10206094028522412443707251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10206094028522412443707251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10206094028522412443707251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10206094028522412443707251 + (18570602750305141428025 : Int) * 9) * (10206094028522412443707251 : Int) = (1152581050363906524062164 : Int) * 9 * 10206094028522412443707251 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G017082P07LogY ^ 2) * q11EdgeS004G017082P07LogH5)) = N3.frac (1152581050363906524062164) (10206094028522412443707251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10206094028522412443707251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10206094028522412443707251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1152581050363906524062164 : Int) * 10206094028522412443707251 = (1152581050363906524062164 : Int) * 10206094028522412443707251 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G017082P07LogY ^ 2) * q11EdgeS004G017082P07LogH5)) = q11EdgeS004G017082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082P07LogY ^ 2) 4 1 q11EdgeS004G017082P07LogH5 q11EdgeS004G017082P07LogH4 q11EdgeS004G017082P07LogH5_exact hBridge32
theorem q11EdgeS004G017082P07LogH3_exact : hsum (q11EdgeS004G017082P07LogY ^ 2) 3 3 = q11EdgeS004G017082P07LogH3 := by
  have hBridge1 : q11EdgeS004G017082P07LogY = N3.frac (-136273998805) (963237628971) := rfl
  have hInt2 : (963237628971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963237628971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927826729865673858518841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136273998805 : Int) * (-136273998805 : Int) * (927826729865673858518841 : Int) = (18570602750305141428025 : Int) * 963237628971 * 963237628971 := rfl
  have hBridge6 : (q11EdgeS004G017082P07LogY * q11EdgeS004G017082P07LogY) = N3.frac (18570602750305141428025) (927826729865673858518841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P07LogY ^ 2) = (q11EdgeS004G017082P07LogY * q11EdgeS004G017082P07LogY) := pow_two q11EdgeS004G017082P07LogY
  have hBridge8 : (q11EdgeS004G017082P07LogY ^ 2) = N3.frac (18570602750305141428025) (927826729865673858518841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P07LogH3 = N3.frac (9619315720952394297479694706199986389677694038791) (66286407930298720072376259262630878533149102712637) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082P07LogH4 = N3.frac (1152581050363906524062164) (10206094028522412443707251) := rfl
  have hInt19 : (927826729865673858518841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10206094028522412443707251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9469486847185531438910894180375839790449871816091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18570602750305141428025 : Int) * (1152581050363906524062164 : Int) * (9469486847185531438910894180375839790449871816091 : Int) = (21404124823837551224114360832020942746831746100 : Int) * 927826729865673858518841 * 10206094028522412443707251 := rfl
  have hBridge23 : ((q11EdgeS004G017082P07LogY ^ 2) * q11EdgeS004G017082P07LogH4) = N3.frac (21404124823837551224114360832020942746831746100) (9469486847185531438910894180375839790449871816091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9469486847185531438910894180375839790449871816091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (66286407930298720072376259262630878533149102712637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9469486847185531438910894180375839790449871816091 + (21404124823837551224114360832020942746831746100 : Int) * 7) * (66286407930298720072376259262630878533149102712637 : Int) = (9619315720952394297479694706199986389677694038791 : Int) * 7 * 9469486847185531438910894180375839790449871816091 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G017082P07LogY ^ 2) * q11EdgeS004G017082P07LogH4)) = N3.frac (9619315720952394297479694706199986389677694038791) (66286407930298720072376259262630878533149102712637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (66286407930298720072376259262630878533149102712637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (66286407930298720072376259262630878533149102712637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9619315720952394297479694706199986389677694038791 : Int) * 66286407930298720072376259262630878533149102712637 = (9619315720952394297479694706199986389677694038791 : Int) * 66286407930298720072376259262630878533149102712637 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G017082P07LogY ^ 2) * q11EdgeS004G017082P07LogH4)) = q11EdgeS004G017082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082P07LogY ^ 2) 3 2 q11EdgeS004G017082P07LogH4 q11EdgeS004G017082P07LogH3 q11EdgeS004G017082P07LogH4_exact hBridge32
theorem q11EdgeS004G017082P07LogH2_exact : hsum (q11EdgeS004G017082P07LogY ^ 2) 2 4 = q11EdgeS004G017082P07LogH2 := by
  have hBridge1 : q11EdgeS004G017082P07LogY = N3.frac (-136273998805) (963237628971) := rfl
  have hInt2 : (963237628971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963237628971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927826729865673858518841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136273998805 : Int) * (-136273998805 : Int) * (927826729865673858518841 : Int) = (18570602750305141428025 : Int) * 963237628971 * 963237628971 := rfl
  have hBridge6 : (q11EdgeS004G017082P07LogY * q11EdgeS004G017082P07LogY) = N3.frac (18570602750305141428025) (927826729865673858518841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P07LogY ^ 2) = (q11EdgeS004G017082P07LogY * q11EdgeS004G017082P07LogY) := pow_two q11EdgeS004G017082P07LogY
  have hBridge8 : (q11EdgeS004G017082P07LogY ^ 2) = N3.frac (18570602750305141428025) (927826729865673858518841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P07LogH2 = N3.frac (8913640508489856006784711368046906059766534126706758541806575617356554656) (43930215074650808541439358688130624120264091872110176398483821960052352655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082P07LogH3 = N3.frac (9619315720952394297479694706199986389677694038791) (66286407930298720072376259262630878533149102712637) := rfl
  have hInt19 : (927826729865673858518841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (66286407930298720072376259262630878533149102712637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8786043014930161708287871737626124824052818374422035279696764392010470531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18570602750305141428025 : Int) * (9619315720952394297479694706199986389677694038791 : Int) * (8786043014930161708287871737626124824052818374422035279696764392010470531 : Int) = (25519498711938859699367926084156247142743150456944652421962245069216825 : Int) * 927826729865673858518841 * 66286407930298720072376259262630878533149102712637 := rfl
  have hBridge23 : ((q11EdgeS004G017082P07LogY ^ 2) * q11EdgeS004G017082P07LogH3) = N3.frac (25519498711938859699367926084156247142743150456944652421962245069216825) (8786043014930161708287871737626124824052818374422035279696764392010470531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8786043014930161708287871737626124824052818374422035279696764392010470531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (43930215074650808541439358688130624120264091872110176398483821960052352655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8786043014930161708287871737626124824052818374422035279696764392010470531 + (25519498711938859699367926084156247142743150456944652421962245069216825 : Int) * 5) * (43930215074650808541439358688130624120264091872110176398483821960052352655 : Int) = (8913640508489856006784711368046906059766534126706758541806575617356554656 : Int) * 5 * 8786043014930161708287871737626124824052818374422035279696764392010470531 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G017082P07LogY ^ 2) * q11EdgeS004G017082P07LogH3)) = N3.frac (8913640508489856006784711368046906059766534126706758541806575617356554656) (43930215074650808541439358688130624120264091872110176398483821960052352655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (43930215074650808541439358688130624120264091872110176398483821960052352655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43930215074650808541439358688130624120264091872110176398483821960052352655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8913640508489856006784711368046906059766534126706758541806575617356554656 : Int) * 43930215074650808541439358688130624120264091872110176398483821960052352655 = (8913640508489856006784711368046906059766534126706758541806575617356554656 : Int) * 43930215074650808541439358688130624120264091872110176398483821960052352655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G017082P07LogY ^ 2) * q11EdgeS004G017082P07LogH3)) = q11EdgeS004G017082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082P07LogY ^ 2) 2 3 q11EdgeS004G017082P07LogH3 q11EdgeS004G017082P07LogH2 q11EdgeS004G017082P07LogH3_exact hBridge32
theorem q11EdgeS004G017082P07LogH1_exact : hsum (q11EdgeS004G017082P07LogY ^ 2) 1 5 = q11EdgeS004G017082P07LogH1 := by
  have hBridge1 : q11EdgeS004G017082P07LogY = N3.frac (-136273998805) (963237628971) := rfl
  have hInt2 : (963237628971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963237628971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927826729865673858518841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136273998805 : Int) * (-136273998805 : Int) * (927826729865673858518841 : Int) = (18570602750305141428025 : Int) * 963237628971 * 963237628971 := rfl
  have hBridge6 : (q11EdgeS004G017082P07LogY * q11EdgeS004G017082P07LogY) = N3.frac (18570602750305141428025) (927826729865673858518841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P07LogY ^ 2) = (q11EdgeS004G017082P07LogY * q11EdgeS004G017082P07LogY) := pow_two q11EdgeS004G017082P07LogY
  have hBridge8 : (q11EdgeS004G017082P07LogY ^ 2) = N3.frac (18570602750305141428025) (927826729865673858518841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P07LogH1 = N3.frac (2750414855055704560889703204004177727029077034063044901928067194848412366164657657106392873451737) (8151925559001797859088892255180006153056385893820144966879249156713458914430500433881183138774571) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082P07LogH2 = N3.frac (8913640508489856006784711368046906059766534126706758541806575617356554656) (43930215074650808541439358688130624120264091872110176398483821960052352655) := rfl
  have hInt19 : (927826729865673858518841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43930215074650808541439358688130624120264091872110176398483821960052352655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8151925559001797859088892255180006153056385893820144966879249156713458914430500433881183138774571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18570602750305141428025 : Int) * (8913640508489856006784711368046906059766534126706758541806575617356554656 : Int) * (8151925559001797859088892255180006153056385893820144966879249156713458914430500433881183138774571 : Int) = (33106335388438607860072452277509009343615069456329912968317475943926061354490845812665160526880 : Int) * 927826729865673858518841 * 43930215074650808541439358688130624120264091872110176398483821960052352655 := rfl
  have hBridge23 : ((q11EdgeS004G017082P07LogY ^ 2) * q11EdgeS004G017082P07LogH2) = N3.frac (33106335388438607860072452277509009343615069456329912968317475943926061354490845812665160526880) (8151925559001797859088892255180006153056385893820144966879249156713458914430500433881183138774571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8151925559001797859088892255180006153056385893820144966879249156713458914430500433881183138774571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8151925559001797859088892255180006153056385893820144966879249156713458914430500433881183138774571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8151925559001797859088892255180006153056385893820144966879249156713458914430500433881183138774571 + (33106335388438607860072452277509009343615069456329912968317475943926061354490845812665160526880 : Int) * 3) * (8151925559001797859088892255180006153056385893820144966879249156713458914430500433881183138774571 : Int) = (2750414855055704560889703204004177727029077034063044901928067194848412366164657657106392873451737 : Int) * 3 * 8151925559001797859088892255180006153056385893820144966879249156713458914430500433881183138774571 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G017082P07LogY ^ 2) * q11EdgeS004G017082P07LogH2)) = N3.frac (2750414855055704560889703204004177727029077034063044901928067194848412366164657657106392873451737) (8151925559001797859088892255180006153056385893820144966879249156713458914430500433881183138774571) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8151925559001797859088892255180006153056385893820144966879249156713458914430500433881183138774571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8151925559001797859088892255180006153056385893820144966879249156713458914430500433881183138774571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2750414855055704560889703204004177727029077034063044901928067194848412366164657657106392873451737 : Int) * 8151925559001797859088892255180006153056385893820144966879249156713458914430500433881183138774571 = (2750414855055704560889703204004177727029077034063044901928067194848412366164657657106392873451737 : Int) * 8151925559001797859088892255180006153056385893820144966879249156713458914430500433881183138774571 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G017082P07LogY ^ 2) * q11EdgeS004G017082P07LogH2)) = q11EdgeS004G017082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082P07LogY ^ 2) 1 4 q11EdgeS004G017082P07LogH2 q11EdgeS004G017082P07LogH1 q11EdgeS004G017082P07LogH2_exact hBridge32
theorem q11EdgeS004G017082P07LogH0_exact : hsum (q11EdgeS004G017082P07LogY ^ 2) 0 6 = q11EdgeS004G017082P07LogH0 := by
  have hBridge1 : q11EdgeS004G017082P07LogY = N3.frac (-136273998805) (963237628971) := rfl
  have hInt2 : (963237628971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963237628971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927826729865673858518841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136273998805 : Int) * (-136273998805 : Int) * (927826729865673858518841 : Int) = (18570602750305141428025 : Int) * 963237628971 * 963237628971 := rfl
  have hBridge6 : (q11EdgeS004G017082P07LogY * q11EdgeS004G017082P07LogY) = N3.frac (18570602750305141428025) (927826729865673858518841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P07LogY ^ 2) = (q11EdgeS004G017082P07LogY * q11EdgeS004G017082P07LogY) := pow_two q11EdgeS004G017082P07LogY
  have hBridge8 : (q11EdgeS004G017082P07LogY ^ 2) = N3.frac (18570602750305141428025) (927826729865673858518841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G017082P07LogH0 = N3.frac (7614651295188821049775274747776368125194959413963220636159369222222727386267820805011653935757874200906376706908951921636) (7563574433517043465737096011928771941685716233974796059623378648182636647247925206098969846389796276271138210769855192211) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G017082P07LogH1 = N3.frac (2750414855055704560889703204004177727029077034063044901928067194848412366164657657106392873451737) (8151925559001797859088892255180006153056385893820144966879249156713458914430500433881183138774571) := rfl
  have hInt19 : (927826729865673858518841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8151925559001797859088892255180006153056385893820144966879249156713458914430500433881183138774571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7563574433517043465737096011928771941685716233974796059623378648182636647247925206098969846389796276271138210769855192211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18570602750305141428025 : Int) * (2750414855055704560889703204004177727029077034063044901928067194848412366164657657106392873451737 : Int) * (7563574433517043465737096011928771941685716233974796059623378648182636647247925206098969846389796276271138210769855192211 : Int) = (51076861671777584038178735847596183509243179988424576535990574040090739019895598912684089368077924635238496139096729425 : Int) * 927826729865673858518841 * 8151925559001797859088892255180006153056385893820144966879249156713458914430500433881183138774571 := rfl
  have hBridge23 : ((q11EdgeS004G017082P07LogY ^ 2) * q11EdgeS004G017082P07LogH1) = N3.frac (51076861671777584038178735847596183509243179988424576535990574040090739019895598912684089368077924635238496139096729425) (7563574433517043465737096011928771941685716233974796059623378648182636647247925206098969846389796276271138210769855192211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7563574433517043465737096011928771941685716233974796059623378648182636647247925206098969846389796276271138210769855192211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7563574433517043465737096011928771941685716233974796059623378648182636647247925206098969846389796276271138210769855192211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7563574433517043465737096011928771941685716233974796059623378648182636647247925206098969846389796276271138210769855192211 + (51076861671777584038178735847596183509243179988424576535990574040090739019895598912684089368077924635238496139096729425 : Int) * 1) * (7563574433517043465737096011928771941685716233974796059623378648182636647247925206098969846389796276271138210769855192211 : Int) = (7614651295188821049775274747776368125194959413963220636159369222222727386267820805011653935757874200906376706908951921636 : Int) * 1 * 7563574433517043465737096011928771941685716233974796059623378648182636647247925206098969846389796276271138210769855192211 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G017082P07LogY ^ 2) * q11EdgeS004G017082P07LogH1)) = N3.frac (7614651295188821049775274747776368125194959413963220636159369222222727386267820805011653935757874200906376706908951921636) (7563574433517043465737096011928771941685716233974796059623378648182636647247925206098969846389796276271138210769855192211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7563574433517043465737096011928771941685716233974796059623378648182636647247925206098969846389796276271138210769855192211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7563574433517043465737096011928771941685716233974796059623378648182636647247925206098969846389796276271138210769855192211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7614651295188821049775274747776368125194959413963220636159369222222727386267820805011653935757874200906376706908951921636 : Int) * 7563574433517043465737096011928771941685716233974796059623378648182636647247925206098969846389796276271138210769855192211 = (7614651295188821049775274747776368125194959413963220636159369222222727386267820805011653935757874200906376706908951921636 : Int) * 7563574433517043465737096011928771941685716233974796059623378648182636647247925206098969846389796276271138210769855192211 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G017082P07LogY ^ 2) * q11EdgeS004G017082P07LogH1)) = q11EdgeS004G017082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G017082P07LogY ^ 2) 0 5 q11EdgeS004G017082P07LogH1 q11EdgeS004G017082P07LogH0 q11EdgeS004G017082P07LogH1_exact hBridge32
theorem q11EdgeS004G017082P07LogP0_exact : (q11EdgeS004G017082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G017082P07LogP0 := by
  have hBridge1 : q11EdgeS004G017082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G017082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G017082P07LogP1_exact : (q11EdgeS004G017082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G017082P07LogP1 := by
  have hBridge1 : q11EdgeS004G017082P07LogP1 = N3.frac (18570602750305141428025) (927826729865673858518841) := rfl
  have hBridge2 : q11EdgeS004G017082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G017082P07LogY = N3.frac (-136273998805) (963237628971) := rfl
  have hInt4 : (963237628971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963237628971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927826729865673858518841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136273998805 : Int) * (-136273998805 : Int) * (927826729865673858518841 : Int) = (18570602750305141428025 : Int) * 963237628971 * 963237628971 := rfl
  have hBridge8 : (q11EdgeS004G017082P07LogY * q11EdgeS004G017082P07LogY) = N3.frac (18570602750305141428025) (927826729865673858518841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P07LogY ^ 2) = (q11EdgeS004G017082P07LogY * q11EdgeS004G017082P07LogY) := pow_two q11EdgeS004G017082P07LogY
  have hBridge10 : (q11EdgeS004G017082P07LogY ^ 2) = N3.frac (18570602750305141428025) (927826729865673858518841) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927826729865673858518841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (927826729865673858518841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (18570602750305141428025 : Int) * (927826729865673858518841 : Int) = (18570602750305141428025 : Int) * 1 * 927826729865673858518841 := rfl
  have hBridge15 : (q11EdgeS004G017082P07LogP0 * (q11EdgeS004G017082P07LogY ^ 2)) = N3.frac (18570602750305141428025) (927826729865673858518841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (927826729865673858518841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (927826729865673858518841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18570602750305141428025 : Int) * 927826729865673858518841 = (18570602750305141428025 : Int) * 927826729865673858518841 := rfl
  have hBridge19 : (q11EdgeS004G017082P07LogP0 * (q11EdgeS004G017082P07LogY ^ 2)) = q11EdgeS004G017082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P07LogY ^ 2) 0 q11EdgeS004G017082P07LogP0 q11EdgeS004G017082P07LogP1 q11EdgeS004G017082P07LogP0_exact hBridge19
theorem q11EdgeS004G017082P07LogP2_exact : (q11EdgeS004G017082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G017082P07LogP2 := by
  have hBridge1 : q11EdgeS004G017082P07LogP2 = N3.frac (344867286509640882984933095428597136255400625) (860862440653230130810081289125076344586351983281) := rfl
  have hBridge2 : q11EdgeS004G017082P07LogP1 = N3.frac (18570602750305141428025) (927826729865673858518841) := rfl
  have hBridge3 : q11EdgeS004G017082P07LogY = N3.frac (-136273998805) (963237628971) := rfl
  have hInt4 : (963237628971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963237628971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927826729865673858518841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136273998805 : Int) * (-136273998805 : Int) * (927826729865673858518841 : Int) = (18570602750305141428025 : Int) * 963237628971 * 963237628971 := rfl
  have hBridge8 : (q11EdgeS004G017082P07LogY * q11EdgeS004G017082P07LogY) = N3.frac (18570602750305141428025) (927826729865673858518841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P07LogY ^ 2) = (q11EdgeS004G017082P07LogY * q11EdgeS004G017082P07LogY) := pow_two q11EdgeS004G017082P07LogY
  have hBridge10 : (q11EdgeS004G017082P07LogY ^ 2) = N3.frac (18570602750305141428025) (927826729865673858518841) := hBridge9.trans hBridge8
  have hInt11 : (927826729865673858518841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927826729865673858518841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (860862440653230130810081289125076344586351983281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18570602750305141428025 : Int) * (18570602750305141428025 : Int) * (860862440653230130810081289125076344586351983281 : Int) = (344867286509640882984933095428597136255400625 : Int) * 927826729865673858518841 * 927826729865673858518841 := rfl
  have hBridge15 : (q11EdgeS004G017082P07LogP1 * (q11EdgeS004G017082P07LogY ^ 2)) = N3.frac (344867286509640882984933095428597136255400625) (860862440653230130810081289125076344586351983281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (860862440653230130810081289125076344586351983281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (860862440653230130810081289125076344586351983281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (344867286509640882984933095428597136255400625 : Int) * 860862440653230130810081289125076344586351983281 = (344867286509640882984933095428597136255400625 : Int) * 860862440653230130810081289125076344586351983281 := rfl
  have hBridge19 : (q11EdgeS004G017082P07LogP1 * (q11EdgeS004G017082P07LogY ^ 2)) = q11EdgeS004G017082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P07LogY ^ 2) 1 q11EdgeS004G017082P07LogP1 q11EdgeS004G017082P07LogP2 q11EdgeS004G017082P07LogP1_exact hBridge19
theorem q11EdgeS004G017082P07LogP3_exact : (q11EdgeS004G017082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G017082P07LogP3 := by
  have hBridge1 : q11EdgeS004G017082P07LogP3 = N3.frac (6404393379346208179357085387496262816484833278556117197830977515625) (798731183175469246207988339784193165822983488583821389063342217455497321) := rfl
  have hBridge2 : q11EdgeS004G017082P07LogP2 = N3.frac (344867286509640882984933095428597136255400625) (860862440653230130810081289125076344586351983281) := rfl
  have hBridge3 : q11EdgeS004G017082P07LogY = N3.frac (-136273998805) (963237628971) := rfl
  have hInt4 : (963237628971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963237628971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927826729865673858518841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136273998805 : Int) * (-136273998805 : Int) * (927826729865673858518841 : Int) = (18570602750305141428025 : Int) * 963237628971 * 963237628971 := rfl
  have hBridge8 : (q11EdgeS004G017082P07LogY * q11EdgeS004G017082P07LogY) = N3.frac (18570602750305141428025) (927826729865673858518841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P07LogY ^ 2) = (q11EdgeS004G017082P07LogY * q11EdgeS004G017082P07LogY) := pow_two q11EdgeS004G017082P07LogY
  have hBridge10 : (q11EdgeS004G017082P07LogY ^ 2) = N3.frac (18570602750305141428025) (927826729865673858518841) := hBridge9.trans hBridge8
  have hInt11 : (860862440653230130810081289125076344586351983281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927826729865673858518841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (798731183175469246207988339784193165822983488583821389063342217455497321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (344867286509640882984933095428597136255400625 : Int) * (18570602750305141428025 : Int) * (798731183175469246207988339784193165822983488583821389063342217455497321 : Int) = (6404393379346208179357085387496262816484833278556117197830977515625 : Int) * 860862440653230130810081289125076344586351983281 * 927826729865673858518841 := rfl
  have hBridge15 : (q11EdgeS004G017082P07LogP2 * (q11EdgeS004G017082P07LogY ^ 2)) = N3.frac (6404393379346208179357085387496262816484833278556117197830977515625) (798731183175469246207988339784193165822983488583821389063342217455497321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (798731183175469246207988339784193165822983488583821389063342217455497321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (798731183175469246207988339784193165822983488583821389063342217455497321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6404393379346208179357085387496262816484833278556117197830977515625 : Int) * 798731183175469246207988339784193165822983488583821389063342217455497321 = (6404393379346208179357085387496262816484833278556117197830977515625 : Int) * 798731183175469246207988339784193165822983488583821389063342217455497321 := rfl
  have hBridge19 : (q11EdgeS004G017082P07LogP2 * (q11EdgeS004G017082P07LogY ^ 2)) = q11EdgeS004G017082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P07LogY ^ 2) 2 q11EdgeS004G017082P07LogP2 q11EdgeS004G017082P07LogP3 q11EdgeS004G017082P07LogP2_exact hBridge19
theorem q11EdgeS004G017082P07LogP4_exact : (q11EdgeS004G017082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G017082P07LogP4 := by
  have hBridge1 : q11EdgeS004G017082P07LogP4 = N3.frac (118933445304522732559048740633740870236078460331218636600734901298699198880449479250390625) (741084141727436169008081114107273286641489626710922269716295377883041719493681857625562103524961) := rfl
  have hBridge2 : q11EdgeS004G017082P07LogP3 = N3.frac (6404393379346208179357085387496262816484833278556117197830977515625) (798731183175469246207988339784193165822983488583821389063342217455497321) := rfl
  have hBridge3 : q11EdgeS004G017082P07LogY = N3.frac (-136273998805) (963237628971) := rfl
  have hInt4 : (963237628971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963237628971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927826729865673858518841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136273998805 : Int) * (-136273998805 : Int) * (927826729865673858518841 : Int) = (18570602750305141428025 : Int) * 963237628971 * 963237628971 := rfl
  have hBridge8 : (q11EdgeS004G017082P07LogY * q11EdgeS004G017082P07LogY) = N3.frac (18570602750305141428025) (927826729865673858518841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P07LogY ^ 2) = (q11EdgeS004G017082P07LogY * q11EdgeS004G017082P07LogY) := pow_two q11EdgeS004G017082P07LogY
  have hBridge10 : (q11EdgeS004G017082P07LogY ^ 2) = N3.frac (18570602750305141428025) (927826729865673858518841) := hBridge9.trans hBridge8
  have hInt11 : (798731183175469246207988339784193165822983488583821389063342217455497321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927826729865673858518841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (741084141727436169008081114107273286641489626710922269716295377883041719493681857625562103524961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6404393379346208179357085387496262816484833278556117197830977515625 : Int) * (18570602750305141428025 : Int) * (741084141727436169008081114107273286641489626710922269716295377883041719493681857625562103524961 : Int) = (118933445304522732559048740633740870236078460331218636600734901298699198880449479250390625 : Int) * 798731183175469246207988339784193165822983488583821389063342217455497321 * 927826729865673858518841 := rfl
  have hBridge15 : (q11EdgeS004G017082P07LogP3 * (q11EdgeS004G017082P07LogY ^ 2)) = N3.frac (118933445304522732559048740633740870236078460331218636600734901298699198880449479250390625) (741084141727436169008081114107273286641489626710922269716295377883041719493681857625562103524961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (741084141727436169008081114107273286641489626710922269716295377883041719493681857625562103524961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (741084141727436169008081114107273286641489626710922269716295377883041719493681857625562103524961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (118933445304522732559048740633740870236078460331218636600734901298699198880449479250390625 : Int) * 741084141727436169008081114107273286641489626710922269716295377883041719493681857625562103524961 = (118933445304522732559048740633740870236078460331218636600734901298699198880449479250390625 : Int) * 741084141727436169008081114107273286641489626710922269716295377883041719493681857625562103524961 := rfl
  have hBridge19 : (q11EdgeS004G017082P07LogP3 * (q11EdgeS004G017082P07LogY ^ 2)) = q11EdgeS004G017082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P07LogY ^ 2) 3 q11EdgeS004G017082P07LogP3 q11EdgeS004G017082P07LogP4 q11EdgeS004G017082P07LogP3_exact hBridge19
theorem q11EdgeS004G017082P07LogP5_exact : (q11EdgeS004G017082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G017082P07LogP5 := by
  have hBridge1 : q11EdgeS004G017082P07LogP5 = N3.frac (2208665766475435966038740377801128242946069337284337923970269579339443693698814521224675914551550551851572265625) (687597675774276678703372364720797449244156021270436005420307149834785149749811382372633622399072388751921655524532290201) := rfl
  have hBridge2 : q11EdgeS004G017082P07LogP4 = N3.frac (118933445304522732559048740633740870236078460331218636600734901298699198880449479250390625) (741084141727436169008081114107273286641489626710922269716295377883041719493681857625562103524961) := rfl
  have hBridge3 : q11EdgeS004G017082P07LogY = N3.frac (-136273998805) (963237628971) := rfl
  have hInt4 : (963237628971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963237628971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927826729865673858518841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136273998805 : Int) * (-136273998805 : Int) * (927826729865673858518841 : Int) = (18570602750305141428025 : Int) * 963237628971 * 963237628971 := rfl
  have hBridge8 : (q11EdgeS004G017082P07LogY * q11EdgeS004G017082P07LogY) = N3.frac (18570602750305141428025) (927826729865673858518841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P07LogY ^ 2) = (q11EdgeS004G017082P07LogY * q11EdgeS004G017082P07LogY) := pow_two q11EdgeS004G017082P07LogY
  have hBridge10 : (q11EdgeS004G017082P07LogY ^ 2) = N3.frac (18570602750305141428025) (927826729865673858518841) := hBridge9.trans hBridge8
  have hInt11 : (741084141727436169008081114107273286641489626710922269716295377883041719493681857625562103524961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927826729865673858518841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (687597675774276678703372364720797449244156021270436005420307149834785149749811382372633622399072388751921655524532290201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (118933445304522732559048740633740870236078460331218636600734901298699198880449479250390625 : Int) * (18570602750305141428025 : Int) * (687597675774276678703372364720797449244156021270436005420307149834785149749811382372633622399072388751921655524532290201 : Int) = (2208665766475435966038740377801128242946069337284337923970269579339443693698814521224675914551550551851572265625 : Int) * 741084141727436169008081114107273286641489626710922269716295377883041719493681857625562103524961 * 927826729865673858518841 := rfl
  have hBridge15 : (q11EdgeS004G017082P07LogP4 * (q11EdgeS004G017082P07LogY ^ 2)) = N3.frac (2208665766475435966038740377801128242946069337284337923970269579339443693698814521224675914551550551851572265625) (687597675774276678703372364720797449244156021270436005420307149834785149749811382372633622399072388751921655524532290201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (687597675774276678703372364720797449244156021270436005420307149834785149749811382372633622399072388751921655524532290201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (687597675774276678703372364720797449244156021270436005420307149834785149749811382372633622399072388751921655524532290201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2208665766475435966038740377801128242946069337284337923970269579339443693698814521224675914551550551851572265625 : Int) * 687597675774276678703372364720797449244156021270436005420307149834785149749811382372633622399072388751921655524532290201 = (2208665766475435966038740377801128242946069337284337923970269579339443693698814521224675914551550551851572265625 : Int) * 687597675774276678703372364720797449244156021270436005420307149834785149749811382372633622399072388751921655524532290201 := rfl
  have hBridge19 : (q11EdgeS004G017082P07LogP4 * (q11EdgeS004G017082P07LogY ^ 2)) = q11EdgeS004G017082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P07LogY ^ 2) 4 q11EdgeS004G017082P07LogP4 q11EdgeS004G017082P07LogP5 q11EdgeS004G017082P07LogP4_exact hBridge19
theorem q11EdgeS004G017082P07LogP6_exact : (q11EdgeS004G017082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G017082P07LogP6 := by
  have hBridge1 : q11EdgeS004G017082P07LogP6 = N3.frac (41016254557413544384380184368291177742911407618171926113451187417909368178757216504499236863885893975412908520709321037724297119140625) (637971502976885006238439037736868774437321045388854059563345405392802085340882768386225629018125296054231673780900515776177247506879123438177041) := rfl
  have hBridge2 : q11EdgeS004G017082P07LogP5 = N3.frac (2208665766475435966038740377801128242946069337284337923970269579339443693698814521224675914551550551851572265625) (687597675774276678703372364720797449244156021270436005420307149834785149749811382372633622399072388751921655524532290201) := rfl
  have hBridge3 : q11EdgeS004G017082P07LogY = N3.frac (-136273998805) (963237628971) := rfl
  have hInt4 : (963237628971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963237628971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927826729865673858518841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136273998805 : Int) * (-136273998805 : Int) * (927826729865673858518841 : Int) = (18570602750305141428025 : Int) * 963237628971 * 963237628971 := rfl
  have hBridge8 : (q11EdgeS004G017082P07LogY * q11EdgeS004G017082P07LogY) = N3.frac (18570602750305141428025) (927826729865673858518841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P07LogY ^ 2) = (q11EdgeS004G017082P07LogY * q11EdgeS004G017082P07LogY) := pow_two q11EdgeS004G017082P07LogY
  have hBridge10 : (q11EdgeS004G017082P07LogY ^ 2) = N3.frac (18570602750305141428025) (927826729865673858518841) := hBridge9.trans hBridge8
  have hInt11 : (687597675774276678703372364720797449244156021270436005420307149834785149749811382372633622399072388751921655524532290201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927826729865673858518841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (637971502976885006238439037736868774437321045388854059563345405392802085340882768386225629018125296054231673780900515776177247506879123438177041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2208665766475435966038740377801128242946069337284337923970269579339443693698814521224675914551550551851572265625 : Int) * (18570602750305141428025 : Int) * (637971502976885006238439037736868774437321045388854059563345405392802085340882768386225629018125296054231673780900515776177247506879123438177041 : Int) = (41016254557413544384380184368291177742911407618171926113451187417909368178757216504499236863885893975412908520709321037724297119140625 : Int) * 687597675774276678703372364720797449244156021270436005420307149834785149749811382372633622399072388751921655524532290201 * 927826729865673858518841 := rfl
  have hBridge15 : (q11EdgeS004G017082P07LogP5 * (q11EdgeS004G017082P07LogY ^ 2)) = N3.frac (41016254557413544384380184368291177742911407618171926113451187417909368178757216504499236863885893975412908520709321037724297119140625) (637971502976885006238439037736868774437321045388854059563345405392802085340882768386225629018125296054231673780900515776177247506879123438177041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (637971502976885006238439037736868774437321045388854059563345405392802085340882768386225629018125296054231673780900515776177247506879123438177041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (637971502976885006238439037736868774437321045388854059563345405392802085340882768386225629018125296054231673780900515776177247506879123438177041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41016254557413544384380184368291177742911407618171926113451187417909368178757216504499236863885893975412908520709321037724297119140625 : Int) * 637971502976885006238439037736868774437321045388854059563345405392802085340882768386225629018125296054231673780900515776177247506879123438177041 = (41016254557413544384380184368291177742911407618171926113451187417909368178757216504499236863885893975412908520709321037724297119140625 : Int) * 637971502976885006238439037736868774437321045388854059563345405392802085340882768386225629018125296054231673780900515776177247506879123438177041 := rfl
  have hBridge19 : (q11EdgeS004G017082P07LogP5 * (q11EdgeS004G017082P07LogY ^ 2)) = q11EdgeS004G017082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P07LogY ^ 2) 5 q11EdgeS004G017082P07LogP5 q11EdgeS004G017082P07LogP6 q11EdgeS004G017082P07LogP5_exact hBridge19
def q11EdgeS004G017082P07LogPositive : QI := ⟨((224457883217 : Rat) / 549755813888), ((448915766477 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G017082P07LogPositive_exact : logPos q11EdgeS004G017082P07LogArgument q11EdgeS004G017082P07LogK = q11EdgeS004G017082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G017082P07LogArgument q11EdgeS004G017082P07LogK q11EdgeS004G017082P07LogDown q11EdgeS004G017082P07LogUp q11EdgeS004G017082P07LogY q11EdgeS004G017082P07LogH0 q11EdgeS004G017082P07LogP6 q11EdgeS004G017082P07LogPositive
    q11EdgeS004G017082P07LogDown_exact q11EdgeS004G017082P07LogUp_exact q11EdgeS004G017082P07LogY_exact q11EdgeS004G017082P07LogH0_exact q11EdgeS004G017082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082P07LogDown = N3.frac (413481815083) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G017082P07LogUp = N3.frac (826963630167) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G017082P07LogY = N3.frac (-136273998805) (963237628971) := rfl
  have hBridge7 : q11EdgeS004G017082P07LogH0 = N3.frac (7614651295188821049775274747776368125194959413963220636159369222222727386267820805011653935757874200906376706908951921636) (7563574433517043465737096011928771941685716233974796059623378648182636647247925206098969846389796276271138210769855192211) := rfl
  have hBridge8 : q11EdgeS004G017082P07LogP6 = N3.frac (41016254557413544384380184368291177742911407618171926113451187417909368178757216504499236863885893975412908520709321037724297119140625) (637971502976885006238439037736868774437321045388854059563345405392802085340882768386225629018125296054231673780900515776177247506879123438177041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (413481815083 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 413481815082 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G017082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (963237628971 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 963237628970 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-136273998805 : Int) * 1 < (0 : Int) * 963237628971 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136273998804 rfl
  have hBridge16 : q11EdgeS004G017082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G017082P07LogY) = N3.frac (136273998805) (963237628971) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-136273998805) (963237628971))
  have hInt18 : (963237628971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7563574433517043465737096011928771941685716233974796059623378648182636647247925206098969846389796276271138210769855192211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7285519503886631420454548839369250217645141182071806031444896796315590102266304387921918223202131449403136039261394571906337107144881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-136273998805 : Int) * (7614651295188821049775274747776368125194959413963220636159369222222727386267820805011653935757874200906376706908951921636 : Int) * (7285519503886631420454548839369250217645141182071806031444896796315590102266304387921918223202131449403136039261394571906337107144881 : Int) = (-1037678981501053101986434636497023466300057989570447429285933221178733731280101785792112266452542095623655909274190349412826717644980 : Int) * 963237628971 * 7563574433517043465737096011928771941685716233974796059623378648182636647247925206098969846389796276271138210769855192211 := rfl
  have hBridge22 : (q11EdgeS004G017082P07LogY * q11EdgeS004G017082P07LogH0) = N3.frac (-1037678981501053101986434636497023466300057989570447429285933221178733731280101785792112266452542095623655909274190349412826717644980) (7285519503886631420454548839369250217645141182071806031444896796315590102266304387921918223202131449403136039261394571906337107144881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7285519503886631420454548839369250217645141182071806031444896796315590102266304387921918223202131449403136039261394571906337107144881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7285519503886631420454548839369250217645141182071806031444896796315590102266304387921918223202131449403136039261394571906337107144881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1037678981501053101986434636497023466300057989570447429285933221178733731280101785792112266452542095623655909274190349412826717644980 : Int) * (7285519503886631420454548839369250217645141182071806031444896796315590102266304387921918223202131449403136039261394571906337107144881 : Int) = (-2075357963002106203972869272994046932600115979140894858571866442357467462560203571584224532905084191247311818548380698825653435289960 : Int) * 1 * 7285519503886631420454548839369250217645141182071806031444896796315590102266304387921918223202131449403136039261394571906337107144881 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G017082P07LogY * q11EdgeS004G017082P07LogH0)) = N3.frac (-2075357963002106203972869272994046932600115979140894858571866442357467462560203571584224532905084191247311818548380698825653435289960) (7285519503886631420454548839369250217645141182071806031444896796315590102266304387921918223202131449403136039261394571906337107144881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (963237628971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (637971502976885006238439037736868774437321045388854059563345405392802085340882768386225629018125296054231673780900515776177247506879123438177041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (614518157878519981628434562189788272078771738413478857044544835871269477593616314112418530871252064954675539283843359761475951614763267872488486475368654811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (136273998805 : Int) * (41016254557413544384380184368291177742911407618171926113451187417909368178757216504499236863885893975412908520709321037724297119140625 : Int) * (614518157878519981628434562189788272078771738413478857044544835871269477593616314112418530871252064954675539283843359761475951614763267872488486475368654811 : Int) = (5589449024542549151327839705270191635629551758979628955468995408614012274790265948319255281512598263261775395132716332847202225533234473876953125 : Int) * 963237628971 * 637971502976885006238439037736868774437321045388854059563345405392802085340882768386225629018125296054231673780900515776177247506879123438177041 := rfl
  have hBridge32 : ((-q11EdgeS004G017082P07LogY) * q11EdgeS004G017082P07LogP6) = N3.frac (5589449024542549151327839705270191635629551758979628955468995408614012274790265948319255281512598263261775395132716332847202225533234473876953125) (614518157878519981628434562189788272078771738413478857044544835871269477593616314112418530871252064954675539283843359761475951614763267872488486475368654811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (963237628971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (963237628971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (927826729865673858518841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-136273998805 : Int) * (-136273998805 : Int) * (927826729865673858518841 : Int) = (18570602750305141428025 : Int) * 963237628971 * 963237628971 := rfl
  have hBridge37 : (q11EdgeS004G017082P07LogY * q11EdgeS004G017082P07LogY) = N3.frac (18570602750305141428025) (927826729865673858518841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G017082P07LogY ^ 2) = (q11EdgeS004G017082P07LogY * q11EdgeS004G017082P07LogY) := pow_two q11EdgeS004G017082P07LogY
  have hBridge39 : (q11EdgeS004G017082P07LogY ^ 2) = N3.frac (18570602750305141428025) (927826729865673858518841) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (927826729865673858518841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (927826729865673858518841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 927826729865673858518841 - (18570602750305141428025 : Int) * 1) * (927826729865673858518841 : Int) = (909256127115368717090816 : Int) * 1 * 927826729865673858518841 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G017082P07LogY ^ 2)) = N3.frac (909256127115368717090816) (927826729865673858518841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (614518157878519981628434562189788272078771738413478857044544835871269477593616314112418530871252064954675539283843359761475951614763267872488486475368654811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (927826729865673858518841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (602218477102494633722048234264720613752890720530605519570179625476755805658748505001413445666630025519314399914022778127765727884736335599902669528195137536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (909256127115368717090816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (5589449024542549151327839705270191635629551758979628955468995408614012274790265948319255281512598263261775395132716332847202225533234473876953125 : Int) * 927826729865673858518841 * (602218477102494633722048234264720613752890720530605519570179625476755805658748505001413445666630025519314399914022778127765727884736335599902669528195137536 : Int) = (5589449024542549151327839705270191635629551758979628955468995408614012274790265948319255281512598263261775395132716332847202225533234473876953125 : Int) * 614518157878519981628434562189788272078771738413478857044544835871269477593616314112418530871252064954675539283843359761475951614763267872488486475368654811 * (909256127115368717090816 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G017082P07LogY) * q11EdgeS004G017082P07LogP6) / ((1 : Rat) - (q11EdgeS004G017082P07LogY ^ 2))) = N3.frac (5589449024542549151327839705270191635629551758979628955468995408614012274790265948319255281512598263261775395132716332847202225533234473876953125) (602218477102494633722048234264720613752890720530605519570179625476755805658748505001413445666630025519314399914022778127765727884736335599902669528195137536) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (602218477102494633722048234264720613752890720530605519570179625476755805658748505001413445666630025519314399914022778127765727884736335599902669528195137536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (301109238551247316861024117132360306876445360265302759785089812738377902829374252500706722833315012759657199957011389063882863942368167799951334764097568768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (5589449024542549151327839705270191635629551758979628955468995408614012274790265948319255281512598263261775395132716332847202225533234473876953125 : Int) * (301109238551247316861024117132360306876445360265302759785089812738377902829374252500706722833315012759657199957011389063882863942368167799951334764097568768 : Int) = (5589449024542549151327839705270191635629551758979628955468995408614012274790265948319255281512598263261775395132716332847202225533234473876953125 : Int) * 1 * 602218477102494633722048234264720613752890720530605519570179625476755805658748505001413445666630025519314399914022778127765727884736335599902669528195137536 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G017082P07LogY) * q11EdgeS004G017082P07LogP6) / ((1 : Rat) - (q11EdgeS004G017082P07LogY ^ 2)))) = N3.frac (5589449024542549151327839705270191635629551758979628955468995408614012274790265948319255281512598263261775395132716332847202225533234473876953125) (301109238551247316861024117132360306876445360265302759785089812738377902829374252500706722833315012759657199957011389063882863942368167799951334764097568768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G017082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G017082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G017082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G017082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((826963630167 : Int) * 549755813888 - (413481815083 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G017082P07LogUp - q11EdgeS004G017082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (826963630166 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (413481815083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (826963630166 : Int) = (1 : Int) * 1099511627776 * (413481815083 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G017082P07LogUp - q11EdgeS004G017082P07LogDown) / q11EdgeS004G017082P07LogDown) = N3.frac (1) (826963630166) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (7285519503886631420454548839369250217645141182071806031444896796315590102266304387921918223202131449403136039261394571906337107144881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (301109238551247316861024117132360306876445360265302759785089812738377902829374252500706722833315012759657199957011389063882863942368167799951334764097568768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3312201624063720485471265288455963375640898962918330357635987940122156931123116777507773951166465140356229199527125279702711503366049845799464682405073256448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2075357963002106203972869272994046932600115979140894858571866442357467462560203571584224532905084191247311818548380698825653435289960 : Int) * 301109238551247316861024117132360306876445360265302759785089812738377902829374252500706722833315012759657199957011389063882863942368167799951334764097568768 - (5589449024542549151327839705270191635629551758979628955468995408614012274790265948319255281512598263261775395132716332847202225533234473876953125 : Int) * 7285519503886631420454548839369250217645141182071806031444896796315590102266304387921918223202131449403136039261394571906337107144881) * (3312201624063720485471265288455963375640898962918330357635987940122156931123116777507773951166465140356229199527125279702711503366049845799464682405073256448 : Int) = (-943515971970151822051370689693587394681100875038200602956257902193264852375857286614788545171520807946955993093939787572933101951500692803623454492952988055 : Int) * 7285519503886631420454548839369250217645141182071806031444896796315590102266304387921918223202131449403136039261394571906337107144881 * 301109238551247316861024117132360306876445360265302759785089812738377902829374252500706722833315012759657199957011389063882863942368167799951334764097568768 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G017082P07LogY * q11EdgeS004G017082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G017082P07LogY) * q11EdgeS004G017082P07LogP6) / ((1 : Rat) - (q11EdgeS004G017082P07LogY ^ 2))))) = N3.frac (-943515971970151822051370689693587394681100875038200602956257902193264852375857286614788545171520807946955993093939787572933101951500692803623454492952988055) (3312201624063720485471265288455963375640898962918330357635987940122156931123116777507773951166465140356229199527125279702711503366049845799464682405073256448) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G017082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3312201624063720485471265288455963375640898962918330357635987940122156931123116777507773951166465140356229199527125279702711503366049845799464682405073256448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1579380809814319842086441654422742545910310250720181635683053941784933534204061878923308349211914606264223670733988418437343360598587916278583852007424000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-943515971970151822051370689693587394681100875038200602956257902193264852375857286614788545171520807946955993093939787572933101951500692803623454492952988055 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 3312201624063720485471265288455963375640898962918330357635987940122156931123116777507773951166465140356229199527125279702711503366049845799464682405073256448) * (1579380809814319842086441654422742545910310250720181635683053941784933534204061878923308349211914606264223670733988418437343360598587916278583852007424000000000000000000000 : Int) = (644839880559772460937079284759978899161641647494138538941792252742731387966044889498032178144448588308366509953907740732335572141597141303013970158074162801561544872439933 : Int) * 3312201624063720485471265288455963375640898962918330357635987940122156931123116777507773951166465140356229199527125279702711503366049845799464682405073256448 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G017082P07LogY * q11EdgeS004G017082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G017082P07LogY) * q11EdgeS004G017082P07LogP6) / ((1 : Rat) - (q11EdgeS004G017082P07LogY ^ 2))))) + ((q11EdgeS004G017082P07LogK : Rat) * L2.lo)) = N3.frac (644839880559772460937079284759978899161641647494138538941792252742731387966044889498032178144448588308366509953907740732335572141597141303013970158074162801561544872439933) (1579380809814319842086441654422742545910310250720181635683053941784933534204061878923308349211914606264223670733988418437343360598587916278583852007424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (7285519503886631420454548839369250217645141182071806031444896796315590102266304387921918223202131449403136039261394571906337107144881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (301109238551247316861024117132360306876445360265302759785089812738377902829374252500706722833315012759657199957011389063882863942368167799951334764097568768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1104067208021240161823755096151987791880299654306110119211995980040718977041038925835924650388821713452076399842375093234237167788683281933154894135024418816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2075357963002106203972869272994046932600115979140894858571866442357467462560203571584224532905084191247311818548380698825653435289960 : Int) * 301109238551247316861024117132360306876445360265302759785089812738377902829374252500706722833315012759657199957011389063882863942368167799951334764097568768 + (5589449024542549151327839705270191635629551758979628955468995408614012274790265948319255281512598263261775395132716332847202225533234473876953125 : Int) * 7285519503886631420454548839369250217645141182071806031444896796315590102266304387921918223202131449403136039261394571906337107144881) * (1104067208021240161823755096151987791880299654306110119211995980040718977041038925835924650388821713452076399842375093234237167788683281933154894135024418816 : Int) = (-314505323949061314503811536121458307055052219684783488086235355057648984462116338856467564769499063917892943767393576293337780876287414613964098689220006435 : Int) * 7285519503886631420454548839369250217645141182071806031444896796315590102266304387921918223202131449403136039261394571906337107144881 * 301109238551247316861024117132360306876445360265302759785089812738377902829374252500706722833315012759657199957011389063882863942368167799951334764097568768 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G017082P07LogY * q11EdgeS004G017082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G017082P07LogY) * q11EdgeS004G017082P07LogP6) / ((1 : Rat) - (q11EdgeS004G017082P07LogY ^ 2))))) = N3.frac (-314505323949061314503811536121458307055052219684783488086235355057648984462116338856467564769499063917892943767393576293337780876287414613964098689220006435) (1104067208021240161823755096151987791880299654306110119211995980040718977041038925835924650388821713452076399842375093234237167788683281933154894135024418816) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1104067208021240161823755096151987791880299654306110119211995980040718977041038925835924650388821713452076399842375093234237167788683281933154894135024418816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (826963630166 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1104067208021240161823755096151987791880299654306110119211995980040718977041038925835924650388821713452076399842375093234237167788683281933154894135024418816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-314505323949061314503811536121458307055052219684783488086235355057648984462116338856467564769499063917892943767393576293337780876287414613964098689220006435 : Int) * 826963630166 + (1 : Int) * 1104067208021240161823755096151987791880299654306110119211995980040718977041038925835924650388821713452076399842375093234237167788683281933154894135024418816) * (1104067208021240161823755096151987791880299654306110119211995980040718977041038925835924650388821713452076399842375093234237167788683281933154894135024418816 : Int) = (-314505323947726228935659505109513419045685790374796212843129171018023965609155458524342761662132410641296054893892582244976536644535323381949655517857370659 : Int) * 1104067208021240161823755096151987791880299654306110119211995980040718977041038925835924650388821713452076399842375093234237167788683281933154894135024418816 * 826963630166 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G017082P07LogY * q11EdgeS004G017082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G017082P07LogY) * q11EdgeS004G017082P07LogP6) / ((1 : Rat) - (q11EdgeS004G017082P07LogY ^ 2))))) + ((q11EdgeS004G017082P07LogUp - q11EdgeS004G017082P07LogDown) / q11EdgeS004G017082P07LogDown)) = N3.frac (-314505323947726228935659505109513419045685790374796212843129171018023965609155458524342761662132410641296054893892582244976536644535323381949655517857370659) (1104067208021240161823755096151987791880299654306110119211995980040718977041038925835924650388821713452076399842375093234237167788683281933154894135024418816) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G017082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1104067208021240161823755096151987791880299654306110119211995980040718977041038925835924650388821713452076399842375093234237167788683281933154894135024418816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (526460269938106614028813884807580848636770083573393878561017980594977844734687292974436116403971535421407890244662806145781120199529305426194617335808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-314505323947726228935659505109513419045685790374796212843129171018023965609155458524342761662132410641296054893892582244976536644535323381949655517857370659 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1104067208021240161823755096151987791880299654306110119211995980040718977041038925835924650388821713452076399842375093234237167788683281933154894135024418816) * (526460269938106614028813884807580848636770083573393878561017980594977844734687292974436116403971535421407890244662806145781120199529305426194617335808000000000000000000000 : Int) = (214946626873439323305578561175993303674721697732273030761300531153048817577647188676589265756008360969009883474713330629771348795146397910972524164150948936370191833930369 : Int) * 1104067208021240161823755096151987791880299654306110119211995980040718977041038925835924650388821713452076399842375093234237167788683281933154894135024418816 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G017082P07LogY * q11EdgeS004G017082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G017082P07LogY) * q11EdgeS004G017082P07LogP6) / ((1 : Rat) - (q11EdgeS004G017082P07LogY ^ 2))))) + ((q11EdgeS004G017082P07LogUp - q11EdgeS004G017082P07LogDown) / q11EdgeS004G017082P07LogDown)) + ((q11EdgeS004G017082P07LogK : Rat) * L2.hi)) = N3.frac (214946626873439323305578561175993303674721697732273030761300531153048817577647188676589265756008360969009883474713330629771348795146397910972524164150948936370191833930369) (526460269938106614028813884807580848636770083573393878561017980594977844734687292974436116403971535421407890244662806145781120199529305426194617335808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1579380809814319842086441654422742545910310250720181635683053941784933534204061878923308349211914606264223670733988418437343360598587916278583852007424000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (448915766434 : Int) * 1579380809814319842086441654422742545910310250720181635683053941784933534204061878923308349211914606264223670733988418437343360598587916278583852007424000000000000000000000 ≤ (644839880559772460937079284759978899161641647494138538941792252742731387966044889498032178144448588308366509953907740732335572141597141303013970158074162801561544872439933 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 209855450456613726605793039041811151897616916394440945838333433909001735848329447051513233214036937471940548257371913739419740173676999323636353267346677341697013614379008 rfl
  have hInt115 : (644839880559772460937079284759978899161641647494138538941792252742731387966044889498032178144448588308366509953907740732335572141597141303013970158074162801561544872439933 : Int) * 1099511627776 < ((448915766434 : Int)+1) * 1579380809814319842086441654422742545910310250720181635683053941784933534204061878923308349211914606264223670733988418437343360598587916278583852007424000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1369525359357706115480648615380931394012693334325740689844720507875931798355732431871795115997877668792283122476616504697923620424910916954947498740077322658302986385620991 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G017082P07LogY * q11EdgeS004G017082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G017082P07LogY) * q11EdgeS004G017082P07LogP6) / ((1 : Rat) - (q11EdgeS004G017082P07LogY ^ 2))))) + ((q11EdgeS004G017082P07LogK : Rat) * L2.lo))) = N3.frac (448915766434) 1099511627776 := root129_rdn_cert (448915766434 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (526460269938106614028813884807580848636770083573393878561017980594977844734687292974436116403971535421407890244662806145781120199529305426194617335808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((448915766477 : Int)-1) * 526460269938106614028813884807580848636770083573393878561017980594977844734687292974436116403971535421407890244662806145781120199529305426194617335808000000000000000000000 < (214946626873439323305578561175993303674721697732273030761300531153048817577647188676589265756008360969009883474713330629771348795146397910972524164150948936370191833930369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148784190334537412518065695954954513061077905956616821209929914680274704230299745771769547113934962097250306604039952336888135492343485687338289230837472250162687030329343 rfl
  have hInt119 : (214946626873439323305578561175993303674721697732273030761300531153048817577647188676589265756008360969009883474713330629771348795146397910972524164150948936370191833930369 : Int) * 1099511627776 ≤ (448915766477 : Int) * 526460269938106614028813884807580848636770083573393878561017980594977844734687292974436116403971535421407890244662806145781120199529305426194617335808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 377676079603569201510748188852626335575692177616777057351088065914703140504387547202666569290036573324157583640622853808892984707185819738856328104970527749837312969670656 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G017082P07LogY * q11EdgeS004G017082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G017082P07LogY) * q11EdgeS004G017082P07LogP6) / ((1 : Rat) - (q11EdgeS004G017082P07LogY ^ 2))))) + ((q11EdgeS004G017082P07LogUp - q11EdgeS004G017082P07LogDown) / q11EdgeS004G017082P07LogDown)) + ((q11EdgeS004G017082P07LogK : Rat) * L2.hi))) = N3.frac (448915766477) 1099511627776 := root129_rup_cert (448915766477 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G017082P07LogPositive.lo = N3.frac (224457883217) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G017082P07LogPositive.hi = N3.frac (448915766477) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (448915766434 : Int) * 549755813888 = (224457883217 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G017082P07LogY * q11EdgeS004G017082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G017082P07LogY) * q11EdgeS004G017082P07LogP6) / ((1 : Rat) - (q11EdgeS004G017082P07LogY ^ 2))))) + ((q11EdgeS004G017082P07LogK : Rat) * L2.lo))) = q11EdgeS004G017082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (448915766477 : Int) * 1099511627776 = (448915766477 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G017082P07LogY * q11EdgeS004G017082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G017082P07LogY) * q11EdgeS004G017082P07LogP6) / ((1 : Rat) - (q11EdgeS004G017082P07LogY ^ 2))))) + ((q11EdgeS004G017082P07LogUp - q11EdgeS004G017082P07LogDown) / q11EdgeS004G017082P07LogDown)) + ((q11EdgeS004G017082P07LogK : Rat) * L2.hi))) = q11EdgeS004G017082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G017082P07LogValue : QI := ⟨((224457883217 : Rat) / 549755813888), ((448915766477 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G017082P07LogValue_exact : logI q11EdgeS004G017082P07LogArgument = q11EdgeS004G017082P07LogValue := by
  refine q11LogI082_exact q11EdgeS004G017082P07LogArgument q11EdgeS004G017082P07LogK q11EdgeS004G017082P07LogPositive q11EdgeS004G017082P07LogValue q11EdgeS004G017082P07LogK_exact q11EdgeS004G017082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082P07LogArgument = N3.frac (2959907299381496341726792206464321111689) (1967711985202447111080134479615125390625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1967711985202447111080134479615125390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1967711985202447111080134479615125390624 rfl
  have hInt7 : (0 : Int) * 1967711985202447111080134479615125390625 < (2959907299381496341726792206464321111689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2959907299381496341726792206464321111688 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G017082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G017082P07LogPositive.lo = N3.frac (224457883217) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G017082P07LogPositive.hi = N3.frac (448915766477) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G017082P07LogValue.lo = N3.frac (224457883217) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G017082P07LogValue.hi = N3.frac (448915766477) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (224457883217 : Int) * 549755813888 = (224457883217 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G017082P07LogPositive.lo = q11EdgeS004G017082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (448915766477 : Int) * 1099511627776 = (448915766477 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G017082P07LogPositive.hi = q11EdgeS004G017082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G017082P07AtanMagnitude : Rat := ((43300718565076540867 : Rat) / 32938656182812500000)
def q11EdgeS004G017082P07AtanReduced : Rat := ((32938656182812500000 : Rat) / 43300718565076540867)
def q11EdgeS004G017082P07AtanRatio : Rat := ((1852469036020377399 : Rat) / 272018842808743663468)
def q11EdgeS004G017082P07AtanDown : Rat := ((3743878961 : Rat) / 549755813888)
def q11EdgeS004G017082P07AtanUp : Rat := ((7487757923 : Rat) / 1099511627776)
def q11EdgeS004G017082P07AtanIndex : Nat := 3
theorem q11EdgeS004G017082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G017082P07AtanArgument = q11EdgeS004G017082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS004G017082P07AtanArgument = N3.frac (43300718565076540867) (32938656182812500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (32938656182812500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32938656182812499999 rfl
  have hInt5 : (0 : Int) * 32938656182812500000 ≤ (43300718565076540867 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43300718565076540867 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G017082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G017082P07AtanMagnitude = N3.frac (43300718565076540867) (32938656182812500000) := rfl
  have hInt8 : (32938656182812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32938656182812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (43300718565076540867 : Int) * 32938656182812500000 = (43300718565076540867 : Int) * 32938656182812500000 := rfl
  have hBridge11 : q11EdgeS004G017082P07AtanArgument = q11EdgeS004G017082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G017082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS004G017082P07AtanMagnitude = q11EdgeS004G017082P07AtanReduced := by
  have hBridge1 : q11EdgeS004G017082P07AtanMagnitude = N3.frac (43300718565076540867) (32938656182812500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (32938656182812500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32938656182812499999 rfl
  have hInt5 : (1 : Int) * 32938656182812500000 < (43300718565076540867 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10362062382264040866 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G017082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (32938656182812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (43300718565076540867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (43300718565076540867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 32938656182812500000 * (43300718565076540867 : Int) = (32938656182812500000 : Int) * 1 * (43300718565076540867 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G017082P07AtanMagnitude) = N3.frac (32938656182812500000) (43300718565076540867) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G017082P07AtanReduced = N3.frac (32938656182812500000) (43300718565076540867) := rfl
  have hInt14 : (43300718565076540867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (43300718565076540867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (32938656182812500000 : Int) * 43300718565076540867 = (32938656182812500000 : Int) * 43300718565076540867 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G017082P07AtanMagnitude) = q11EdgeS004G017082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G017082P07AtanIndex_exact : atIdx q11EdgeS004G017082P07AtanReduced = q11EdgeS004G017082P07AtanIndex := by
  have hBridge1 : q11EdgeS004G017082P07AtanReduced = N3.frac (32938656182812500000) (43300718565076540867) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (43300718565076540867 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43300718565076540866 rfl
  have hInt12 : (1 : Int) * 43300718565076540867 ≤ (32938656182812500000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 220208530897423459133 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G017082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (43300718565076540867 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43300718565076540866 rfl
  have hInt24 : (3 : Int) * 43300718565076540867 ≤ (32938656182812500000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 133607093767270377399 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G017082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (43300718565076540867 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43300718565076540866 rfl
  have hInt36 : (5 : Int) * 43300718565076540867 ≤ (32938656182812500000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47005656637117295665 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G017082P07AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G017082P07AtanIndex]
theorem q11EdgeS004G017082P07AtanRatio_exact : (q11EdgeS004G017082P07AtanReduced - (q11EdgeS004G017082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS004G017082P07AtanReduced * ((q11EdgeS004G017082P07AtanIndex : Rat) / 4)) = q11EdgeS004G017082P07AtanRatio := by
  have hBridge1 : q11EdgeS004G017082P07AtanReduced = N3.frac (32938656182812500000) (43300718565076540867) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G017082P07AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G017082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G017082P07AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G017082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (43300718565076540867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (173202874260306163468 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((32938656182812500000 : Int) * 4 - (3 : Int) * 43300718565076540867) * (173202874260306163468 : Int) = (1852469036020377399 : Int) * 43300718565076540867 * 4 := rfl
  have hBridge16 : (q11EdgeS004G017082P07AtanReduced - ((q11EdgeS004G017082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (1852469036020377399) (173202874260306163468) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (43300718565076540867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43300718565076540867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32938656182812500000 : Int) * (3 : Int) * (43300718565076540867 : Int) = (24703992137109375000 : Int) * 43300718565076540867 * 4 := rfl
  have hBridge22 : (q11EdgeS004G017082P07AtanReduced * ((q11EdgeS004G017082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (24703992137109375000) (43300718565076540867) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (43300718565076540867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43300718565076540867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 43300718565076540867 + (24703992137109375000 : Int) * 1) * (43300718565076540867 : Int) = (68004710702185915867 : Int) * 1 * 43300718565076540867 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G017082P07AtanReduced * ((q11EdgeS004G017082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (68004710702185915867) (43300718565076540867) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (173202874260306163468 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (43300718565076540867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (272018842808743663468 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (68004710702185915867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1852469036020377399 : Int) * 43300718565076540867 * (272018842808743663468 : Int) = (1852469036020377399 : Int) * 173202874260306163468 * (68004710702185915867 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G017082P07AtanReduced - ((q11EdgeS004G017082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G017082P07AtanReduced * ((q11EdgeS004G017082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1852469036020377399) (272018842808743663468) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G017082P07AtanRatio = N3.frac (1852469036020377399) (272018842808743663468) := rfl
  have hInt35 : (272018842808743663468 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (272018842808743663468 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1852469036020377399 : Int) * 272018842808743663468 = (1852469036020377399 : Int) * 272018842808743663468 := rfl
  have hBridge38 : ((q11EdgeS004G017082P07AtanReduced - ((q11EdgeS004G017082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G017082P07AtanReduced * ((q11EdgeS004G017082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G017082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G017082P07AtanDown_exact : rdn q11EdgeS004G017082P07AtanRatio = q11EdgeS004G017082P07AtanDown := by
  have hBridge1 : q11EdgeS004G017082P07AtanRatio = N3.frac (1852469036020377399) (272018842808743663468) := rfl
  have hInt2 : 0 < (272018842808743663468 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (7487757922 : Int) * 272018842808743663468 ≤ (1852469036020377399 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24959634080512041128 rfl
  have hInt4 : (1852469036020377399 : Int) * 1099511627776 < ((7487757922 : Int)+1) * 272018842808743663468 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 247059208728231622339 rfl
  have hBridge5 : (rdn q11EdgeS004G017082P07AtanRatio) = N3.frac (7487757922) 1099511627776 := root129_rdn_cert (7487757922 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G017082P07AtanDown = N3.frac (3743878961) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7487757922 : Int) * 549755813888 = (3743878961 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G017082P07AtanRatio) = q11EdgeS004G017082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G017082P07AtanUp_exact : rup q11EdgeS004G017082P07AtanRatio = q11EdgeS004G017082P07AtanUp := by
  have hBridge1 : q11EdgeS004G017082P07AtanRatio = N3.frac (1852469036020377399) (272018842808743663468) := rfl
  have hInt2 : 0 < (272018842808743663468 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((7487757923 : Int)-1) * 272018842808743663468 < (1852469036020377399 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24959634080512041127 rfl
  have hInt4 : (1852469036020377399 : Int) * 1099511627776 ≤ (7487757923 : Int) * 272018842808743663468 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 247059208728231622340 rfl
  have hBridge5 : (rup q11EdgeS004G017082P07AtanRatio) = N3.frac (7487757923) 1099511627776 := root129_rup_cert (7487757923 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G017082P07AtanUp = N3.frac (7487757923) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7487757923 : Int) * 1099511627776 = (7487757923 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G017082P07AtanRatio) = q11EdgeS004G017082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G017082P07AtanH0 : Rat := ((8737653819992672987289371699195479051350714002036980003131915815040359091668434990554469483656740722398259389184310634277 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G017082P07AtanH1 : Rat := ((9636704607479030885807048931396583798295912393825256713465984237473722475463172002213279576724923 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G017082P07AtanH2 : Rat := ((19131007131352325954933827199389495376526931422350775977806796220507382117 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G017082P07AtanH3 : Rat := ((9042715200851099735336875503670424605983146556799 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G017082P07AtanH4 : Rat := ((3324419854273158664486295 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G017082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G017082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G017082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G017082P07AtanP1 : Rat := ((14016629674618439521 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G017082P07AtanP2 : Rat := ((196465907435394221759628359749134709441 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G017082P07AtanP3 : Rat := ((2753789868209786168291318903422861104115359102105166217761 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G017082P07AtanP4 : Rat := ((38598852784412890550697171703744523773014825391411902488420087527251494532481 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G017082P07AtanP5 : Rat := ((541025825344230302388158002588977213916356559211749138516946854700787808901953430166395668581601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G017082P07AtanP6 : Rat := ((7583358638254871473418363973611844433083292929866287108924695910276612056636173616696351901182350754602154071853121 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G017082P07AtanH6_exact : hsum (-q11EdgeS004G017082P07AtanDown ^ 2) 6 0 = q11EdgeS004G017082P07AtanH6 := by
  have hBridge1 : q11EdgeS004G017082P07AtanDown = N3.frac (3743878961) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3743878961 : Int) * (3743878961 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14016629674618439521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G017082P07AtanDown * q11EdgeS004G017082P07AtanDown) = N3.frac (14016629674618439521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P07AtanDown ^ 2) = (q11EdgeS004G017082P07AtanDown * q11EdgeS004G017082P07AtanDown) := pow_two q11EdgeS004G017082P07AtanDown
  have hBridge8 : (q11EdgeS004G017082P07AtanDown ^ 2) = N3.frac (14016629674618439521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P07AtanDown ^ 2)) = N3.frac (-14016629674618439521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14016629674618439521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G017082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G017082P07AtanH5_exact : hsum (-q11EdgeS004G017082P07AtanDown ^ 2) 5 1 = q11EdgeS004G017082P07AtanH5 := by
  have hBridge1 : q11EdgeS004G017082P07AtanDown = N3.frac (3743878961) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3743878961 : Int) * (3743878961 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14016629674618439521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G017082P07AtanDown * q11EdgeS004G017082P07AtanDown) = N3.frac (14016629674618439521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P07AtanDown ^ 2) = (q11EdgeS004G017082P07AtanDown * q11EdgeS004G017082P07AtanDown) := pow_two q11EdgeS004G017082P07AtanDown
  have hBridge8 : (q11EdgeS004G017082P07AtanDown ^ 2) = N3.frac (14016629674618439521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P07AtanDown ^ 2)) = N3.frac (-14016629674618439521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14016629674618439521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14016629674618439521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G017082P07AtanDown ^ 2)) * q11EdgeS004G017082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G017082P07AtanDown ^ 2)) * q11EdgeS004G017082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G017082P07AtanDown ^ 2)) * q11EdgeS004G017082P07AtanH6)) = q11EdgeS004G017082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082P07AtanDown ^ 2) 5 0 q11EdgeS004G017082P07AtanH6 q11EdgeS004G017082P07AtanH5 q11EdgeS004G017082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4bb862a145867d44 : q11EdgeS004G017082P07AtanH4 = N3.frac (3324419854273158664486295) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G017082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P07AtanH4_exact : hsum (-q11EdgeS004G017082P07AtanDown ^ 2) 4 2 = q11EdgeS004G017082P07AtanH4 := by
  have hBridge1 : q11EdgeS004G017082P07AtanDown = N3.frac (3743878961) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3743878961 : Int) * (3743878961 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14016629674618439521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G017082P07AtanDown * q11EdgeS004G017082P07AtanDown) = N3.frac (14016629674618439521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P07AtanDown ^ 2) = (q11EdgeS004G017082P07AtanDown * q11EdgeS004G017082P07AtanDown) := pow_two q11EdgeS004G017082P07AtanDown
  have hBridge8 : (q11EdgeS004G017082P07AtanDown ^ 2) = N3.frac (14016629674618439521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P07AtanDown ^ 2)) = N3.frac (-14016629674618439521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14016629674618439521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P07AtanH4 = N3.frac (3324419854273158664486295) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4bb862a145867d44
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14016629674618439521 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-14016629674618439521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G017082P07AtanDown ^ 2)) * q11EdgeS004G017082P07AtanH5) = N3.frac (-14016629674618439521) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-14016629674618439521 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324419854273158664486295 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G017082P07AtanDown ^ 2)) * q11EdgeS004G017082P07AtanH5)) = N3.frac (3324419854273158664486295) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324419854273158664486295 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324419854273158664486295 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G017082P07AtanDown ^ 2)) * q11EdgeS004G017082P07AtanH5)) = q11EdgeS004G017082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082P07AtanDown ^ 2) 4 1 q11EdgeS004G017082P07AtanH5 q11EdgeS004G017082P07AtanH4 q11EdgeS004G017082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d521c17244eaf963 : q11EdgeS004G017082P07AtanH3 = N3.frac (9042715200851099735336875503670424605983146556799) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G017082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P07AtanH3_exact : hsum (-q11EdgeS004G017082P07AtanDown ^ 2) 3 3 = q11EdgeS004G017082P07AtanH3 := by
  have hBridge1 : q11EdgeS004G017082P07AtanDown = N3.frac (3743878961) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3743878961 : Int) * (3743878961 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14016629674618439521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G017082P07AtanDown * q11EdgeS004G017082P07AtanDown) = N3.frac (14016629674618439521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P07AtanDown ^ 2) = (q11EdgeS004G017082P07AtanDown * q11EdgeS004G017082P07AtanDown) := pow_two q11EdgeS004G017082P07AtanDown
  have hBridge8 : (q11EdgeS004G017082P07AtanDown ^ 2) = N3.frac (14016629674618439521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P07AtanDown ^ 2)) = N3.frac (-14016629674618439521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14016629674618439521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P07AtanH3 = N3.frac (9042715200851099735336875503670424605983146556799) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d521c17244eaf963
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082P07AtanH4 = N3.frac (3324419854273158664486295) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4bb862a145867d44
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-14016629674618439521 : Int) * (3324419854273158664486295 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-46597161980295864060628394510939733990864695 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082P07AtanDown ^ 2)) * q11EdgeS004G017082P07AtanH4) = N3.frac (-46597161980295864060628394510939733990864695) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-46597161980295864060628394510939733990864695 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042715200851099735336875503670424605983146556799 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G017082P07AtanDown ^ 2)) * q11EdgeS004G017082P07AtanH4)) = N3.frac (9042715200851099735336875503670424605983146556799) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042715200851099735336875503670424605983146556799 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042715200851099735336875503670424605983146556799 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G017082P07AtanDown ^ 2)) * q11EdgeS004G017082P07AtanH4)) = q11EdgeS004G017082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082P07AtanDown ^ 2) 3 2 q11EdgeS004G017082P07AtanH4 q11EdgeS004G017082P07AtanH3 q11EdgeS004G017082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6363cd8d117008f2 : q11EdgeS004G017082P07AtanH2 = N3.frac (19131007131352325954933827199389495376526931422350775977806796220507382117) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G017082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P07AtanH2_exact : hsum (-q11EdgeS004G017082P07AtanDown ^ 2) 2 4 = q11EdgeS004G017082P07AtanH2 := by
  have hBridge1 : q11EdgeS004G017082P07AtanDown = N3.frac (3743878961) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3743878961 : Int) * (3743878961 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14016629674618439521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G017082P07AtanDown * q11EdgeS004G017082P07AtanDown) = N3.frac (14016629674618439521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P07AtanDown ^ 2) = (q11EdgeS004G017082P07AtanDown * q11EdgeS004G017082P07AtanDown) := pow_two q11EdgeS004G017082P07AtanDown
  have hBridge8 : (q11EdgeS004G017082P07AtanDown ^ 2) = N3.frac (14016629674618439521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P07AtanDown ^ 2)) = N3.frac (-14016629674618439521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14016629674618439521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P07AtanH2 = N3.frac (19131007131352325954933827199389495376526931422350775977806796220507382117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6363cd8d117008f2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082P07AtanH3 = N3.frac (9042715200851099735336875503670424605983146556799) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d521c17244eaf963
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-14016629674618439521 : Int) * (9042715200851099735336875503670424605983146556799 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-126748390223372767063210168483835533508529701107110620744185572853279 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082P07AtanDown ^ 2)) * q11EdgeS004G017082P07AtanH3) = N3.frac (-126748390223372767063210168483835533508529701107110620744185572853279) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-126748390223372767063210168483835533508529701107110620744185572853279 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19131007131352325954933827199389495376526931422350775977806796220507382117 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G017082P07AtanDown ^ 2)) * q11EdgeS004G017082P07AtanH3)) = N3.frac (19131007131352325954933827199389495376526931422350775977806796220507382117) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19131007131352325954933827199389495376526931422350775977806796220507382117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19131007131352325954933827199389495376526931422350775977806796220507382117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G017082P07AtanDown ^ 2)) * q11EdgeS004G017082P07AtanH3)) = q11EdgeS004G017082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082P07AtanDown ^ 2) 2 3 q11EdgeS004G017082P07AtanH3 q11EdgeS004G017082P07AtanH2 q11EdgeS004G017082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fdc4acc706f51607 : q11EdgeS004G017082P07AtanH1 = N3.frac (9636704607479030885807048931396583798295912393825256713465984237473722475463172002213279576724923) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G017082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P07AtanH1_exact : hsum (-q11EdgeS004G017082P07AtanDown ^ 2) 1 5 = q11EdgeS004G017082P07AtanH1 := by
  have hBridge1 : q11EdgeS004G017082P07AtanDown = N3.frac (3743878961) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3743878961 : Int) * (3743878961 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14016629674618439521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G017082P07AtanDown * q11EdgeS004G017082P07AtanDown) = N3.frac (14016629674618439521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P07AtanDown ^ 2) = (q11EdgeS004G017082P07AtanDown * q11EdgeS004G017082P07AtanDown) := pow_two q11EdgeS004G017082P07AtanDown
  have hBridge8 : (q11EdgeS004G017082P07AtanDown ^ 2) = N3.frac (14016629674618439521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P07AtanDown ^ 2)) = N3.frac (-14016629674618439521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14016629674618439521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P07AtanH1 = N3.frac (9636704607479030885807048931396583798295912393825256713465984237473722475463172002213279576724923) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fdc4acc706f51607
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082P07AtanH2 = N3.frac (19131007131352325954933827199389495376526931422350775977806796220507382117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6363cd8d117008f2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14016629674618439521 : Int) * (19131007131352325954933827199389495376526931422350775977806796220507382117 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-268152242262649998615406985575156259258400401047775943519891567932927961202354335631401445957 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082P07AtanDown ^ 2)) * q11EdgeS004G017082P07AtanH2) = N3.frac (-268152242262649998615406985575156259258400401047775943519891567932927961202354335631401445957) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-268152242262649998615406985575156259258400401047775943519891567932927961202354335631401445957 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636704607479030885807048931396583798295912393825256713465984237473722475463172002213279576724923 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G017082P07AtanDown ^ 2)) * q11EdgeS004G017082P07AtanH2)) = N3.frac (9636704607479030885807048931396583798295912393825256713465984237473722475463172002213279576724923) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636704607479030885807048931396583798295912393825256713465984237473722475463172002213279576724923 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636704607479030885807048931396583798295912393825256713465984237473722475463172002213279576724923 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G017082P07AtanDown ^ 2)) * q11EdgeS004G017082P07AtanH2)) = q11EdgeS004G017082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082P07AtanDown ^ 2) 1 4 q11EdgeS004G017082P07AtanH2 q11EdgeS004G017082P07AtanH1 q11EdgeS004G017082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_769c0875b101e284 : q11EdgeS004G017082P07AtanH0 = N3.frac (8737653819992672987289371699195479051350714002036980003131915815040359091668434990554469483656740722398259389184310634277) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G017082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P07AtanH0_exact : hsum (-q11EdgeS004G017082P07AtanDown ^ 2) 0 6 = q11EdgeS004G017082P07AtanH0 := by
  have hBridge1 : q11EdgeS004G017082P07AtanDown = N3.frac (3743878961) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3743878961 : Int) * (3743878961 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14016629674618439521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G017082P07AtanDown * q11EdgeS004G017082P07AtanDown) = N3.frac (14016629674618439521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G017082P07AtanDown ^ 2) = (q11EdgeS004G017082P07AtanDown * q11EdgeS004G017082P07AtanDown) := pow_two q11EdgeS004G017082P07AtanDown
  have hBridge8 : (q11EdgeS004G017082P07AtanDown ^ 2) = N3.frac (14016629674618439521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G017082P07AtanDown ^ 2)) = N3.frac (-14016629674618439521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14016629674618439521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G017082P07AtanH0 = N3.frac (8737653819992672987289371699195479051350714002036980003131915815040359091668434990554469483656740722398259389184310634277) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_769c0875b101e284
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G017082P07AtanH1 = N3.frac (9636704607479030885807048931396583798295912393825256713465984237473722475463172002213279576724923) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fdc4acc706f51607
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14016629674618439521 : Int) * (9636704607479030885807048931396583798295912393825256713465984237473722475463172002213279576724923 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-135074119766722825628233412368746063768978581437449952297730285172168378786434632758201026538170107018433946128881883 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G017082P07AtanDown ^ 2)) * q11EdgeS004G017082P07AtanH1) = N3.frac (-135074119766722825628233412368746063768978581437449952297730285172168378786434632758201026538170107018433946128881883) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-135074119766722825628233412368746063768978581437449952297730285172168378786434632758201026538170107018433946128881883 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737653819992672987289371699195479051350714002036980003131915815040359091668434990554469483656740722398259389184310634277 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G017082P07AtanDown ^ 2)) * q11EdgeS004G017082P07AtanH1)) = N3.frac (8737653819992672987289371699195479051350714002036980003131915815040359091668434990554469483656740722398259389184310634277) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737653819992672987289371699195479051350714002036980003131915815040359091668434990554469483656740722398259389184310634277 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737653819992672987289371699195479051350714002036980003131915815040359091668434990554469483656740722398259389184310634277 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G017082P07AtanDown ^ 2)) * q11EdgeS004G017082P07AtanH1)) = q11EdgeS004G017082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G017082P07AtanDown ^ 2) 0 5 q11EdgeS004G017082P07AtanH1 q11EdgeS004G017082P07AtanH0 q11EdgeS004G017082P07AtanH1_exact hBridge33
theorem q11EdgeS004G017082P07AtanP0_exact : (q11EdgeS004G017082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G017082P07AtanP0 := by
  have hBridge1 : q11EdgeS004G017082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G017082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7500b454d1cf3ed8 : q11EdgeS004G017082P07AtanP1 = N3.frac (14016629674618439521) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G017082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P07AtanP1_exact : (q11EdgeS004G017082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G017082P07AtanP1 := by
  have hBridge1 : q11EdgeS004G017082P07AtanP1 = N3.frac (14016629674618439521) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7500b454d1cf3ed8
  have hBridge2 : q11EdgeS004G017082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G017082P07AtanDown = N3.frac (3743878961) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3743878961 : Int) * (3743878961 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14016629674618439521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G017082P07AtanDown * q11EdgeS004G017082P07AtanDown) = N3.frac (14016629674618439521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P07AtanDown ^ 2) = (q11EdgeS004G017082P07AtanDown * q11EdgeS004G017082P07AtanDown) := pow_two q11EdgeS004G017082P07AtanDown
  have hBridge10 : (q11EdgeS004G017082P07AtanDown ^ 2) = N3.frac (14016629674618439521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14016629674618439521 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14016629674618439521 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P07AtanP0 * (q11EdgeS004G017082P07AtanDown ^ 2)) = N3.frac (14016629674618439521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14016629674618439521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (14016629674618439521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082P07AtanP0 * (q11EdgeS004G017082P07AtanDown ^ 2)) = q11EdgeS004G017082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P07AtanDown ^ 2) 0 q11EdgeS004G017082P07AtanP0 q11EdgeS004G017082P07AtanP1 q11EdgeS004G017082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_06d6acb9c575a29d : q11EdgeS004G017082P07AtanP2 = N3.frac (196465907435394221759628359749134709441) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G017082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P07AtanP2_exact : (q11EdgeS004G017082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G017082P07AtanP2 := by
  have hBridge1 : q11EdgeS004G017082P07AtanP2 = N3.frac (196465907435394221759628359749134709441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_06d6acb9c575a29d
  have hBridge2 : q11EdgeS004G017082P07AtanP1 = N3.frac (14016629674618439521) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7500b454d1cf3ed8
  have hBridge3 : q11EdgeS004G017082P07AtanDown = N3.frac (3743878961) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3743878961 : Int) * (3743878961 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14016629674618439521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G017082P07AtanDown * q11EdgeS004G017082P07AtanDown) = N3.frac (14016629674618439521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P07AtanDown ^ 2) = (q11EdgeS004G017082P07AtanDown * q11EdgeS004G017082P07AtanDown) := pow_two q11EdgeS004G017082P07AtanDown
  have hBridge10 : (q11EdgeS004G017082P07AtanDown ^ 2) = N3.frac (14016629674618439521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14016629674618439521 : Int) * (14016629674618439521 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (196465907435394221759628359749134709441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P07AtanP1 * (q11EdgeS004G017082P07AtanDown ^ 2)) = N3.frac (196465907435394221759628359749134709441) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (196465907435394221759628359749134709441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (196465907435394221759628359749134709441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082P07AtanP1 * (q11EdgeS004G017082P07AtanDown ^ 2)) = q11EdgeS004G017082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P07AtanDown ^ 2) 1 q11EdgeS004G017082P07AtanP1 q11EdgeS004G017082P07AtanP2 q11EdgeS004G017082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_223c2e1a1bae5b7c : q11EdgeS004G017082P07AtanP3 = N3.frac (2753789868209786168291318903422861104115359102105166217761) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G017082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P07AtanP3_exact : (q11EdgeS004G017082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G017082P07AtanP3 := by
  have hBridge1 : q11EdgeS004G017082P07AtanP3 = N3.frac (2753789868209786168291318903422861104115359102105166217761) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_223c2e1a1bae5b7c
  have hBridge2 : q11EdgeS004G017082P07AtanP2 = N3.frac (196465907435394221759628359749134709441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_06d6acb9c575a29d
  have hBridge3 : q11EdgeS004G017082P07AtanDown = N3.frac (3743878961) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3743878961 : Int) * (3743878961 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14016629674618439521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G017082P07AtanDown * q11EdgeS004G017082P07AtanDown) = N3.frac (14016629674618439521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P07AtanDown ^ 2) = (q11EdgeS004G017082P07AtanDown * q11EdgeS004G017082P07AtanDown) := pow_two q11EdgeS004G017082P07AtanDown
  have hBridge10 : (q11EdgeS004G017082P07AtanDown ^ 2) = N3.frac (14016629674618439521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (196465907435394221759628359749134709441 : Int) * (14016629674618439521 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (2753789868209786168291318903422861104115359102105166217761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P07AtanP2 * (q11EdgeS004G017082P07AtanDown ^ 2)) = N3.frac (2753789868209786168291318903422861104115359102105166217761) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2753789868209786168291318903422861104115359102105166217761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (2753789868209786168291318903422861104115359102105166217761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082P07AtanP2 * (q11EdgeS004G017082P07AtanDown ^ 2)) = q11EdgeS004G017082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P07AtanDown ^ 2) 2 q11EdgeS004G017082P07AtanP2 q11EdgeS004G017082P07AtanP3 q11EdgeS004G017082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a2483bca25301a1d : q11EdgeS004G017082P07AtanP4 = N3.frac (38598852784412890550697171703744523773014825391411902488420087527251494532481) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G017082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P07AtanP4_exact : (q11EdgeS004G017082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G017082P07AtanP4 := by
  have hBridge1 : q11EdgeS004G017082P07AtanP4 = N3.frac (38598852784412890550697171703744523773014825391411902488420087527251494532481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a2483bca25301a1d
  have hBridge2 : q11EdgeS004G017082P07AtanP3 = N3.frac (2753789868209786168291318903422861104115359102105166217761) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_223c2e1a1bae5b7c
  have hBridge3 : q11EdgeS004G017082P07AtanDown = N3.frac (3743878961) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3743878961 : Int) * (3743878961 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14016629674618439521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G017082P07AtanDown * q11EdgeS004G017082P07AtanDown) = N3.frac (14016629674618439521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P07AtanDown ^ 2) = (q11EdgeS004G017082P07AtanDown * q11EdgeS004G017082P07AtanDown) := pow_two q11EdgeS004G017082P07AtanDown
  have hBridge10 : (q11EdgeS004G017082P07AtanDown ^ 2) = N3.frac (14016629674618439521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2753789868209786168291318903422861104115359102105166217761 : Int) * (14016629674618439521 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (38598852784412890550697171703744523773014825391411902488420087527251494532481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P07AtanP3 * (q11EdgeS004G017082P07AtanDown ^ 2)) = N3.frac (38598852784412890550697171703744523773014825391411902488420087527251494532481) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38598852784412890550697171703744523773014825391411902488420087527251494532481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (38598852784412890550697171703744523773014825391411902488420087527251494532481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082P07AtanP3 * (q11EdgeS004G017082P07AtanDown ^ 2)) = q11EdgeS004G017082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P07AtanDown ^ 2) 3 q11EdgeS004G017082P07AtanP3 q11EdgeS004G017082P07AtanP4 q11EdgeS004G017082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d29ba0e7e6780106 : q11EdgeS004G017082P07AtanP5 = N3.frac (541025825344230302388158002588977213916356559211749138516946854700787808901953430166395668581601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G017082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P07AtanP5_exact : (q11EdgeS004G017082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G017082P07AtanP5 := by
  have hBridge1 : q11EdgeS004G017082P07AtanP5 = N3.frac (541025825344230302388158002588977213916356559211749138516946854700787808901953430166395668581601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d29ba0e7e6780106
  have hBridge2 : q11EdgeS004G017082P07AtanP4 = N3.frac (38598852784412890550697171703744523773014825391411902488420087527251494532481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a2483bca25301a1d
  have hBridge3 : q11EdgeS004G017082P07AtanDown = N3.frac (3743878961) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3743878961 : Int) * (3743878961 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14016629674618439521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G017082P07AtanDown * q11EdgeS004G017082P07AtanDown) = N3.frac (14016629674618439521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P07AtanDown ^ 2) = (q11EdgeS004G017082P07AtanDown * q11EdgeS004G017082P07AtanDown) := pow_two q11EdgeS004G017082P07AtanDown
  have hBridge10 : (q11EdgeS004G017082P07AtanDown ^ 2) = N3.frac (14016629674618439521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38598852784412890550697171703744523773014825391411902488420087527251494532481 : Int) * (14016629674618439521 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (541025825344230302388158002588977213916356559211749138516946854700787808901953430166395668581601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P07AtanP4 * (q11EdgeS004G017082P07AtanDown ^ 2)) = N3.frac (541025825344230302388158002588977213916356559211749138516946854700787808901953430166395668581601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (541025825344230302388158002588977213916356559211749138516946854700787808901953430166395668581601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (541025825344230302388158002588977213916356559211749138516946854700787808901953430166395668581601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082P07AtanP4 * (q11EdgeS004G017082P07AtanDown ^ 2)) = q11EdgeS004G017082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P07AtanDown ^ 2) 4 q11EdgeS004G017082P07AtanP4 q11EdgeS004G017082P07AtanP5 q11EdgeS004G017082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5bcfc84d35ecfd29 : q11EdgeS004G017082P07AtanP6 = N3.frac (7583358638254871473418363973611844433083292929866287108924695910276612056636173616696351901182350754602154071853121) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G017082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P07AtanP6_exact : (q11EdgeS004G017082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G017082P07AtanP6 := by
  have hBridge1 : q11EdgeS004G017082P07AtanP6 = N3.frac (7583358638254871473418363973611844433083292929866287108924695910276612056636173616696351901182350754602154071853121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5bcfc84d35ecfd29
  have hBridge2 : q11EdgeS004G017082P07AtanP5 = N3.frac (541025825344230302388158002588977213916356559211749138516946854700787808901953430166395668581601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d29ba0e7e6780106
  have hBridge3 : q11EdgeS004G017082P07AtanDown = N3.frac (3743878961) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3743878961 : Int) * (3743878961 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14016629674618439521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G017082P07AtanDown * q11EdgeS004G017082P07AtanDown) = N3.frac (14016629674618439521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G017082P07AtanDown ^ 2) = (q11EdgeS004G017082P07AtanDown * q11EdgeS004G017082P07AtanDown) := pow_two q11EdgeS004G017082P07AtanDown
  have hBridge10 : (q11EdgeS004G017082P07AtanDown ^ 2) = N3.frac (14016629674618439521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (541025825344230302388158002588977213916356559211749138516946854700787808901953430166395668581601 : Int) * (14016629674618439521 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (7583358638254871473418363973611844433083292929866287108924695910276612056636173616696351901182350754602154071853121 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G017082P07AtanP5 * (q11EdgeS004G017082P07AtanDown ^ 2)) = N3.frac (7583358638254871473418363973611844433083292929866287108924695910276612056636173616696351901182350754602154071853121) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7583358638254871473418363973611844433083292929866287108924695910276612056636173616696351901182350754602154071853121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (7583358638254871473418363973611844433083292929866287108924695910276612056636173616696351901182350754602154071853121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G017082P07AtanP5 * (q11EdgeS004G017082P07AtanDown ^ 2)) = q11EdgeS004G017082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G017082P07AtanDown ^ 2) 5 q11EdgeS004G017082P07AtanP5 q11EdgeS004G017082P07AtanP6 q11EdgeS004G017082P07AtanP5_exact hBridge19
def q11EdgeS004G017082P07AtanSeries : QI := ⟨((128528561813932674007219367258770496054802657500821105304475667269452844090116541349155527735891882311630934724964865477602091310644377124850192661916912519 : Rat) / (45045 * 2 ^ 507)), ((128528561831098099232925406281520380892175142176178295436685179065693933318621292796042870835703838990440415859141804610542072091383406789602150155797951609 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G017082P07AtanShifted : QI := ⟨((1170511360074324740509649135384901304439972856125477816536667689594280522420475797888518203219544550449842239079131329676323700271256618802694295607132928404616468005555927 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1170511360075961763028243841315051636298209143557360473418009064739204147457584785075465196808733142696887111792383010459221103720183005675917987736552545414146646027104553 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G017082P07AtanPositive : QI := ⟨((1656804677333766866118847055641173761276184510487064155230401863809699313746602428377733771416350762513888867943683041104527579807616322376706984428805724134618602963635927 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1656804677335403888646441388032059060818426176940772935391259757568148930815100261980445556683948080671866168715334401621242225119733989974943505618351647756092578807771433 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G017082P07AtanValue : QI := ⟨((1012084232401 : Rat) / 1099511627776), ((1012084232403 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_df979822f414b5fd : q11EdgeS004G017082P07AtanSeries.lo = N3.frac (128528561813932674007219367258770496054802657500821105304475667269452844090116541349155527735891882311630934724964865477602091310644377124850192661916912519) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G017082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_169258bdf7f7eb58 : q11EdgeS004G017082P07AtanSeries.hi = N3.frac (128528561831098099232925406281520380892175142176178295436685179065693933318621292796042870835703838990440415859141804610542072091383406789602150155797951609) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G017082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P07AtanSeries_exact : atser q11EdgeS004G017082P07AtanRatio = q11EdgeS004G017082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G017082P07AtanRatio q11EdgeS004G017082P07AtanDown q11EdgeS004G017082P07AtanUp q11EdgeS004G017082P07AtanH0 q11EdgeS004G017082P07AtanP6 q11EdgeS004G017082P07AtanSeries
    q11EdgeS004G017082P07AtanDown_exact q11EdgeS004G017082P07AtanUp_exact q11EdgeS004G017082P07AtanH0_exact q11EdgeS004G017082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082P07AtanDown = N3.frac (3743878961) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G017082P07AtanUp = N3.frac (7487757923) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G017082P07AtanH0 = N3.frac (8737653819992672987289371699195479051350714002036980003131915815040359091668434990554469483656740722398259389184310634277) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_769c0875b101e284
  have hBridge7 : q11EdgeS004G017082P07AtanP6 = N3.frac (7583358638254871473418363973611844433083292929866287108924695910276612056636173616696351901182350754602154071853121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5bcfc84d35ecfd29
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (3743878961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3743878961 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G017082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (3743878961 : Int) * (8737653819992672987289371699195479051350714002036980003131915815040359091668434990554469483656740722398259389184310634277 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (32712718305171849571265699123526774646668176784554360577703293727552767769182524148933112024379004936418784790187851534958225746197 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G017082P07AtanDown * q11EdgeS004G017082P07AtanH0) = N3.frac (32712718305171849571265699123526774646668176784554360577703293727552767769182524148933112024379004936418784790187851534958225746197) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3743878961 : Int) * (7583358638254871473418363973611844433083292929866287108924695910276612056636173616696351901182350754602154071853121 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (28391176859480023065090083631845743553425512760726440850288684351807351569199110835092750208288954014677478554891381994087281 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G017082P07AtanDown * q11EdgeS004G017082P07AtanP6) = N3.frac (28391176859480023065090083631845743553425512760726440850288684351807351569199110835092750208288954014677478554891381994087281) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (28391176859480023065090083631845743553425512760726440850288684351807351569199110835092750208288954014677478554891381994087281 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (28391176859480023065090083631845743553425512760726440850288684351807351569199110835092750208288954014677478554891381994087281 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G017082P07AtanDown * q11EdgeS004G017082P07AtanP6) / (13 : Rat)) = N3.frac (28391176859480023065090083631845743553425512760726440850288684351807351569199110835092750208288954014677478554891381994087281) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((32712718305171849571265699123526774646668176784554360577703293727552767769182524148933112024379004936418784790187851534958225746197 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (28391176859480023065090083631845743553425512760726440850288684351807351569199110835092750208288954014677478554891381994087281 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (128528561813932674007219367258770496054802657500821105304475667269452844090116541349155527735891882311630934724964865477602091310644377124850192661916912519 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G017082P07AtanDown * q11EdgeS004G017082P07AtanH0) - ((q11EdgeS004G017082P07AtanDown * q11EdgeS004G017082P07AtanP6) / (13 : Rat))) = N3.frac (128528561813932674007219367258770496054802657500821105304475667269452844090116541349155527735891882311630934724964865477602091310644377124850192661916912519) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((32712718305171849571265699123526774646668176784554360577703293727552767769182524148933112024379004936418784790187851534958225746197 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (28391176859480023065090083631845743553425512760726440850288684351807351569199110835092750208288954014677478554891381994087281 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (128528561813932674007219367455521351690999217341895384873166670094691647521950776441656110293916828686180772812157624421044542632359303510247469880941769849 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G017082P07AtanDown * q11EdgeS004G017082P07AtanH0) + ((q11EdgeS004G017082P07AtanDown * q11EdgeS004G017082P07AtanP6) / (13 : Rat))) = N3.frac (128528561813932674007219367455521351690999217341895384873166670094691647521950776441656110293916828686180772812157624421044542632359303510247469880941769849) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((7487757923 : Int) * 549755813888 - (3743878961 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G017082P07AtanUp - q11EdgeS004G017082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((128528561813932674007219367455521351690999217341895384873166670094691647521950776441656110293916828686180772812157624421044542632359303510247469880941769849 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (128528561831098099232925406281520380892175142176178295436685179065693933318621292796042870835703838990440415859141804610542072091383406789602150155797951609 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G017082P07AtanDown * q11EdgeS004G017082P07AtanH0) + ((q11EdgeS004G017082P07AtanDown * q11EdgeS004G017082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G017082P07AtanUp - q11EdgeS004G017082P07AtanDown)) = N3.frac (128528561831098099232925406281520380892175142176178295436685179065693933318621292796042870835703838990440415859141804610542072091383406789602150155797951609) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G017082P07AtanSeries.lo = N3.frac (128528561813932674007219367258770496054802657500821105304475667269452844090116541349155527735891882311630934724964865477602091310644377124850192661916912519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_df979822f414b5fd
  have hBridge52 : q11EdgeS004G017082P07AtanSeries.hi = N3.frac (128528561831098099232925406281520380892175142176178295436685179065693933318621292796042870835703838990440415859141804610542072091383406789602150155797951609) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_169258bdf7f7eb58
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (128528561813932674007219367258770496054802657500821105304475667269452844090116541349155527735891882311630934724964865477602091310644377124850192661916912519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (128528561813932674007219367258770496054802657500821105304475667269452844090116541349155527735891882311630934724964865477602091310644377124850192661916912519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G017082P07AtanDown * q11EdgeS004G017082P07AtanH0) - ((q11EdgeS004G017082P07AtanDown * q11EdgeS004G017082P07AtanP6) / (13 : Rat))) = q11EdgeS004G017082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (128528561831098099232925406281520380892175142176178295436685179065693933318621292796042870835703838990440415859141804610542072091383406789602150155797951609 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (128528561831098099232925406281520380892175142176178295436685179065693933318621292796042870835703838990440415859141804610542072091383406789602150155797951609 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G017082P07AtanDown * q11EdgeS004G017082P07AtanH0) + ((q11EdgeS004G017082P07AtanDown * q11EdgeS004G017082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G017082P07AtanUp - q11EdgeS004G017082P07AtanDown)) = q11EdgeS004G017082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3a56385cee8deaa8 : q11EdgeS004G017082P07AtanShifted.lo = N3.frac (1170511360074324740509649135384901304439972856125477816536667689594280522420475797888518203219544550449842239079131329676323700271256618802694295607132928404616468005555927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G017082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_63a4fa009463682b : q11EdgeS004G017082P07AtanShifted.hi = N3.frac (1170511360075961763028243841315051636298209143557360473418009064739204147457584785075465196808733142696887111792383010459221103720183005675917987736552545414146646027104553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G017082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P07AtanShifted_exact : atanS q11EdgeS004G017082P07AtanReduced = q11EdgeS004G017082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G017082P07AtanReduced q11EdgeS004G017082P07AtanRatio q11EdgeS004G017082P07AtanIndex q11EdgeS004G017082P07AtanSeries q11EdgeS004G017082P07AtanShifted
    q11EdgeS004G017082P07AtanIndex_exact q11EdgeS004G017082P07AtanRatio_exact q11EdgeS004G017082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G017082P07AtanSeries.lo = N3.frac (128528561813932674007219367258770496054802657500821105304475667269452844090116541349155527735891882311630934724964865477602091310644377124850192661916912519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_df979822f414b5fd
  have hBridge9 : q11EdgeS004G017082P07AtanSeries.hi = N3.frac (128528561831098099232925406281520380892175142176178295436685179065693933318621292796042870835703838990440415859141804610542072091383406789602150155797951609) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_169258bdf7f7eb58
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (128528561813932674007219367258770496054802657500821105304475667269452844090116541349155527735891882311630934724964865477602091310644377124850192661916912519 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1170511360074324740509649135384901304439972856125477816536667689594280522420475797888518203219544550449842239079131329676323700271256618802694295607132928404616468005555927 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G017082P07AtanSeries.lo) = N3.frac (1170511360074324740509649135384901304439972856125477816536667689594280522420475797888518203219544550449842239079131329676323700271256618802694295607132928404616468005555927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (128528561831098099232925406281520380892175142176178295436685179065693933318621292796042870835703838990440415859141804610542072091383406789602150155797951609 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1170511360075961763028243841315051636298209143557360473418009064739204147457584785075465196808733142696887111792383010459221103720183005675917987736552545414146646027104553 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G017082P07AtanSeries.hi) = N3.frac (1170511360075961763028243841315051636298209143557360473418009064739204147457584785075465196808733142696887111792383010459221103720183005675917987736552545414146646027104553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G017082P07AtanShifted.lo = N3.frac (1170511360074324740509649135384901304439972856125477816536667689594280522420475797888518203219544550449842239079131329676323700271256618802694295607132928404616468005555927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3a56385cee8deaa8
  have hBridge21 : q11EdgeS004G017082P07AtanShifted.hi = N3.frac (1170511360075961763028243841315051636298209143557360473418009064739204147457584785075465196808733142696887111792383010459221103720183005675917987736552545414146646027104553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_63a4fa009463682b
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1170511360074324740509649135384901304439972856125477816536667689594280522420475797888518203219544550449842239079131329676323700271256618802694295607132928404616468005555927 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1170511360074324740509649135384901304439972856125477816536667689594280522420475797888518203219544550449842239079131329676323700271256618802694295607132928404616468005555927 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G017082P07AtanSeries.lo) = q11EdgeS004G017082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1170511360075961763028243841315051636298209143557360473418009064739204147457584785075465196808733142696887111792383010459221103720183005675917987736552545414146646027104553 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1170511360075961763028243841315051636298209143557360473418009064739204147457584785075465196808733142696887111792383010459221103720183005675917987736552545414146646027104553 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G017082P07AtanSeries.hi) = q11EdgeS004G017082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G017082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_bb9fe028ccdaac87 : q11EdgeS004G017082P07AtanPositive.lo = N3.frac (1656804677333766866118847055641173761276184510487064155230401863809699313746602428377733771416350762513888867943683041104527579807616322376706984428805724134618602963635927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G017082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f5454a04839cc5d5 : q11EdgeS004G017082P07AtanPositive.hi = N3.frac (1656804677335403888646441388032059060818426176940772935391259757568148930815100261980445556683948080671866168715334401621242225119733989974943505618351647756092578807771433) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G017082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G017082P07AtanPositive_exact : atanP q11EdgeS004G017082P07AtanMagnitude = q11EdgeS004G017082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G017082P07AtanMagnitude q11EdgeS004G017082P07AtanReduced q11EdgeS004G017082P07AtanShifted q11EdgeS004G017082P07AtanPositive
    q11EdgeS004G017082P07AtanReduced_exact q11EdgeS004G017082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082P07AtanMagnitude = N3.frac (43300718565076540867) (32938656182812500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (32938656182812500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32938656182812499999 rfl
  have hInt7 : (1 : Int) * 32938656182812500000 < (43300718565076540867 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10362062382264040866 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G017082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G017082P07AtanShifted.lo = N3.frac (1170511360074324740509649135384901304439972856125477816536667689594280522420475797888518203219544550449842239079131329676323700271256618802694295607132928404616468005555927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3a56385cee8deaa8
  have hBridge24 : q11EdgeS004G017082P07AtanShifted.hi = N3.frac (1170511360075961763028243841315051636298209143557360473418009064739204147457584785075465196808733142696887111792383010459221103720183005675917987736552545414146646027104553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_63a4fa009463682b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1170511360075961763028243841315051636298209143557360473418009064739204147457584785075465196808733142696887111792383010459221103720183005675917987736552545414146646027104553 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1656804677333766866118847055641173761276184510487064155230401863809699313746602428377733771416350762513888867943683041104527579807616322376706984428805724134618602963635927 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G017082P07AtanShifted.hi) = N3.frac (1656804677333766866118847055641173761276184510487064155230401863809699313746602428377733771416350762513888867943683041104527579807616322376706984428805724134618602963635927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1170511360074324740509649135384901304439972856125477816536667689594280522420475797888518203219544550449842239079131329676323700271256618802694295607132928404616468005555927 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1656804677335403888646441388032059060818426176940772935391259757568148930815100261980445556683948080671866168715334401621242225119733989974943505618351647756092578807771433 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G017082P07AtanShifted.lo) = N3.frac (1656804677335403888646441388032059060818426176940772935391259757568148930815100261980445556683948080671866168715334401621242225119733989974943505618351647756092578807771433) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G017082P07AtanPositive.lo = N3.frac (1656804677333766866118847055641173761276184510487064155230401863809699313746602428377733771416350762513888867943683041104527579807616322376706984428805724134618602963635927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bb9fe028ccdaac87
  have hBridge46 : q11EdgeS004G017082P07AtanPositive.hi = N3.frac (1656804677335403888646441388032059060818426176940772935391259757568148930815100261980445556683948080671866168715334401621242225119733989974943505618351647756092578807771433) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f5454a04839cc5d5
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (1656804677333766866118847055641173761276184510487064155230401863809699313746602428377733771416350762513888867943683041104527579807616322376706984428805724134618602963635927 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1656804677333766866118847055641173761276184510487064155230401863809699313746602428377733771416350762513888867943683041104527579807616322376706984428805724134618602963635927 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G017082P07AtanShifted.hi) = q11EdgeS004G017082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (1656804677335403888646441388032059060818426176940772935391259757568148930815100261980445556683948080671866168715334401621242225119733989974943505618351647756092578807771433 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1656804677335403888646441388032059060818426176940772935391259757568148930815100261980445556683948080671866168715334401621242225119733989974943505618351647756092578807771433 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G017082P07AtanShifted.lo) = q11EdgeS004G017082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G017082P07AtanValue_exact : atanI q11EdgeS004G017082P07AtanArgument = q11EdgeS004G017082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G017082P07AtanArgument q11EdgeS004G017082P07AtanMagnitude q11EdgeS004G017082P07AtanPositive q11EdgeS004G017082P07AtanValue
    q11EdgeS004G017082P07AtanMagnitude_exact q11EdgeS004G017082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082P07AtanArgument = N3.frac (43300718565076540867) (32938656182812500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (32938656182812500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32938656182812499999 rfl
  have hInt7 : (0 : Int) * 32938656182812500000 ≤ (43300718565076540867 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43300718565076540867 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G017082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G017082P07AtanPositive.lo = N3.frac (1656804677333766866118847055641173761276184510487064155230401863809699313746602428377733771416350762513888867943683041104527579807616322376706984428805724134618602963635927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bb9fe028ccdaac87
  have hBridge10 : q11EdgeS004G017082P07AtanPositive.hi = N3.frac (1656804677335403888646441388032059060818426176940772935391259757568148930815100261980445556683948080671866168715334401621242225119733989974943505618351647756092578807771433) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f5454a04839cc5d5
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1012084232401 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (1656804677333766866118847055641173761276184510487064155230401863809699313746602428377733771416350762513888867943683041104527579807616322376706984428805724134618602963635927 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 404831662802839128419764700223564754093167678676833069588898913843407473827324871040395140492904455342764659301864198686110847617949950788942340221133097478395831204708352 rfl
  have hInt13 : (1656804677333766866118847055641173761276184510487064155230401863809699313746602428377733771416350762513888867943683041104527579807616322376706984428805724134618602963635927 : Int) * 1099511627776 < ((1012084232401 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1395093629344154408381311104141659901810136044028365336688870369309550861854420311146090471187031491420683713336391946316454964407311371599817224296242902521604168795291647 rfl
  have hBridge14 : (rdn q11EdgeS004G017082P07AtanPositive.lo) = N3.frac (1012084232401) 1099511627776 := root129_rdn_cert (1012084232401 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1012084232403 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (1656804677335403888646441388032059060818426176940772935391259757568148930815100261980445556683948080671866168715334401621242225119733989974943505618351647756092578807771433 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 404831674677071876112986501257822452678058182899832550282938647758375453792805196208812565182752399676444563961544176508529314178218428569337091055977146286329696782123007 rfl
  have hInt17 : (1656804677335403888646441388032059060818426176940772935391259757568148930815100261980445556683948080671866168715334401621242225119733989974943505618351647756092578807771433 : Int) * 1099511627776 ≤ (1012084232403 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1395093617469921660688089303107402203225245539805365855994830635394582881888939985977673046497183547087003808676711968494036497847042893819422473461398853713670303217876992 rfl
  have hBridge18 : (rup q11EdgeS004G017082P07AtanPositive.hi) = N3.frac (1012084232403) 1099511627776 := root129_rup_cert (1012084232403 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G017082P07AtanValue.lo = N3.frac (1012084232401) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G017082P07AtanValue.hi = N3.frac (1012084232403) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1012084232401 : Int) * 1099511627776 = (1012084232401 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G017082P07AtanPositive.lo) = q11EdgeS004G017082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1012084232403 : Int) * 1099511627776 = (1012084232403 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G017082P07AtanPositive.hi) = q11EdgeS004G017082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G017082P07 : EV := ⟨⟨((-102657220787 : Rat) / 1099511627776), ((-102657220763 : Rat) / 1099511627776)⟩, ⟨((224457883217 : Rat) / 1099511627776), ((448915766477 : Rat) / 2199023255552)⟩, ⟨((1012084232401 : Rat) / 1099511627776), ((1012084232403 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G017082P07AtU_exact : edge q11EdgeS004G017082P07U q11EdgeS004G017082Y = q11EdgeS004G017082P07 := by
  refine q11Edge082_exact q11EdgeS004G017082P07U q11EdgeS004G017082Y q11EdgeS004G017082P07LogArgument q11EdgeS004G017082P07AtanArgument q11EdgeS004G017082P07LogValue q11EdgeS004G017082P07AtanValue q11EdgeS004G017082P07
    q11EdgeS004G017082P07LogArgument_exact q11EdgeS004G017082P07AtanArgument_exact q11EdgeS004G017082P07LogValue_exact q11EdgeS004G017082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G017082P07U = N3.frac (43300718565076540867) (44358899729394180625) := rfl
  have hBridge5 : q11EdgeS004G017082Y = N3.frac (52701849892500000) (70974239567030689) := rfl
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
  have hInt17 : 0 < (44358899729394180625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44358899729394180624 rfl
  have hInt18 : (0 : Int) * 44358899729394180625 ≤ (43300718565076540867 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43300718565076540867 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G017082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (70974239567030689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70974239567030688 rfl
  have hInt22 : (0 : Int) * 70974239567030689 ≤ (52701849892500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52701849892500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G017082P07LogValue.lo = N3.frac (224457883217) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G017082P07LogValue.hi = N3.frac (448915766477) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (224457883217 : Int) * (1099511627776 : Int) = (224457883217 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P07LogValue.lo) = N3.frac (224457883217) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (448915766477 : Int) * (2199023255552 : Int) = (448915766477 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P07LogValue.hi) = N3.frac (448915766477) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G017082P07AtanValue.lo = N3.frac (1012084232401) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G017082P07AtanValue.hi = N3.frac (1012084232403) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((224457883217 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-875053744559 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P07LogValue.lo) - (1 : Rat)) = N3.frac (-875053744559) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (44358899729394180625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (48773126047818561453335511040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (43300718565076540867 : Int) * (-875053744559 : Int) * (48773126047818561453335511040000 : Int) = (-37890455922465636410115142392653 : Int) * 44358899729394180625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G017082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P07LogValue.lo) - (1 : Rat))) = N3.frac (-37890455922465636410115142392653) (48773126047818561453335511040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2438656302390928072666775552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52701849892500000 : Int) * (1012084232401 : Int) * (2438656302390928072666775552 : Int) = (1666834727955112089590390625 : Int) * 70974239567030689 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G017082Y * q11EdgeS004G017082P07AtanValue.lo) = N3.frac (1666834727955112089590390625) (2438656302390928072666775552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (48773126047818561453335511040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2438656302390928072666775552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (48773126047818561453335511040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-37890455922465636410115142392653 : Int) * 2438656302390928072666775552 + (1666834727955112089590390625 : Int) * 48773126047818561453335511040000) * (48773126047818561453335511040000 : Int) = (-4553761363363394618307329892653 : Int) * 48773126047818561453335511040000 * 2438656302390928072666775552 := rfl
  have hBridge57 : ((q11EdgeS004G017082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082P07AtanValue.lo)) = N3.frac (-4553761363363394618307329892653) (48773126047818561453335511040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((448915766477 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1750107489075 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1750107489075) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (44358899729394180625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3901850083825484916266840883200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (43300718565076540867 : Int) * (-1750107489075 : Int) * (3901850083825484916266840883200 : Int) = (-3031236473722773676877279741121 : Int) * 44358899729394180625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G017082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P07LogValue.hi) - (1 : Rat))) = N3.frac (-3031236473722773676877279741121) (3901850083825484916266840883200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (70974239567030689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2438656302390928072666775552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52701849892500000 : Int) * (1012084232403 : Int) * (2438656302390928072666775552 : Int) = (1666834727958405955208671875 : Int) * 70974239567030689 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G017082Y * q11EdgeS004G017082P07AtanValue.hi) = N3.frac (1666834727958405955208671875) (2438656302390928072666775552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3901850083825484916266840883200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2438656302390928072666775552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3901850083825484916266840883200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3031236473722773676877279741121 : Int) * 2438656302390928072666775552 + (1666834727958405955208671875 : Int) * 3901850083825484916266840883200) * (3901850083825484916266840883200 : Int) = (-364300908989324148543404741121 : Int) * 3901850083825484916266840883200 * 2438656302390928072666775552 := rfl
  have hBridge77 : ((q11EdgeS004G017082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082P07AtanValue.hi)) = N3.frac (-364300908989324148543404741121) (3901850083825484916266840883200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (48773126047818561453335511040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-102657220787 : Int) * 48773126047818561453335511040000 ≤ (-4553761363363394618307329892653 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27947755843660654317632615350272 rfl
  have hInt80 : (-4553761363363394618307329892653 : Int) * 1099511627776 < ((-102657220787 : Int)+1) * 48773126047818561453335511040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20825370204157907135702895689727 rfl
  have hBridge81 : (rdn ((q11EdgeS004G017082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082P07AtanValue.lo))) = N3.frac (-102657220787) 1099511627776 := root129_rdn_cert (-102657220787 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3901850083825484916266840883200 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-102657220763 : Int)-1) * 3901850083825484916266840883200 < (-364300908989324148543404741121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 176485127492972980376545787903 rfl
  have hInt84 : (-364300908989324148543404741121 : Int) * 1099511627776 ≤ (-102657220763 : Int) * 3901850083825484916266840883200 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3725364956332511935890295095296 rfl
  have hBridge85 : (rup ((q11EdgeS004G017082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082P07AtanValue.hi))) = N3.frac (-102657220763) 1099511627776 := root129_rup_cert (-102657220763 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G017082P07.g.lo = N3.frac (-102657220787) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-102657220787 : Int) * 1099511627776 = (-102657220787 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G017082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082P07AtanValue.lo))) = q11EdgeS004G017082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G017082P07.g.hi = N3.frac (-102657220763) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-102657220763 : Int) * 1099511627776 = (-102657220763 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G017082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G017082Y * q11EdgeS004G017082P07AtanValue.hi))) = q11EdgeS004G017082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G017082P07.l.lo = N3.frac (224457883217) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (224457883217 : Int) * 1099511627776 = (224457883217 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P07LogValue.lo) = q11EdgeS004G017082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G017082P07.l.hi = N3.frac (448915766477) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (448915766477 : Int) * 2199023255552 = (448915766477 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G017082P07LogValue.hi) = q11EdgeS004G017082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G017082P07.a.lo = N3.frac (1012084232401) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1012084232401 : Int) * 1099511627776 = (1012084232401 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G017082P07AtanValue.lo = q11EdgeS004G017082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G017082P07.a.hi = N3.frac (1012084232403) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1012084232403 : Int) * 1099511627776 = (1012084232403 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G017082P07AtanValue.hi = q11EdgeS004G017082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G017082P07_exact : edge (q11EdgeS004G017082X - pinnedEdge 7) q11EdgeS004G017082Y = q11EdgeS004G017082P07 := by
  rw [q11EdgeS004G017082P07U_exact]
  exact q11EdgeS004G017082P07AtU_exact

end Li2Lean.P0.Q11Data
end
