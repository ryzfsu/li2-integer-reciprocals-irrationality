/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G011.Coordinates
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
def q11EdgeS000G011082P07U : Rat := ((200203247692096041643 : Rat) / 156262156765922175625)
def q11EdgeS000G011082P07LogArgument : Rat := ((40091301526489709211277076124909190139449 : Rat) / 24417861637137637569383074114133344140625)
def q11EdgeS000G011082P07AtanArgument : Rat := ((200203247692096041643 : Rat) / 3156127378125000000)
theorem q11EdgeS000G011082P07U_exact : q11EdgeS000G011082X - pinnedEdge 7 = q11EdgeS000G011082P07U := by
  have hBridge1 : q11EdgeS000G011082X = N3.frac (3007985392430067913769) (1250097254127377405000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156262156765922175625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007985392430067913769 : Int) * 32 - (36 : Int) * 1250097254127377405000) * (156262156765922175625 : Int) = (200203247692096041643 : Int) * 1250097254127377405000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G011082X - pinnedEdge 7) = N3.frac (200203247692096041643) (156262156765922175625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G011082P07U = N3.frac (200203247692096041643) (156262156765922175625) := rfl
  have hInt9 : (156262156765922175625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (156262156765922175625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (200203247692096041643 : Int) * 156262156765922175625 = (200203247692096041643 : Int) * 156262156765922175625 := rfl
  have hBridge12 : (q11EdgeS000G011082X - pinnedEdge 7) = q11EdgeS000G011082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G011082P07LogArgument_exact : q11EdgeS000G011082P07U ^ 2 + q11EdgeS000G011082Y ^ 2 = q11EdgeS000G011082P07LogArgument := by
  have hBridge1 : q11EdgeS000G011082P07U = N3.frac (200203247692096041643) (156262156765922175625) := rfl
  have hInt2 : (156262156765922175625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (156262156765922175625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24417861637137637569383074114133344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200203247692096041643 : Int) * (200203247692096041643 : Int) * (24417861637137637569383074114133344140625 : Int) = (40081340386462759024548560499909190139449 : Int) * 156262156765922175625 * 156262156765922175625 := rfl
  have hBridge6 : (q11EdgeS000G011082P07U * q11EdgeS000G011082P07U) = N3.frac (40081340386462759024548560499909190139449) (24417861637137637569383074114133344140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P07U ^ 2) = (q11EdgeS000G011082P07U * q11EdgeS000G011082P07U) := pow_two q11EdgeS000G011082P07U
  have hBridge8 : (q11EdgeS000G011082P07U ^ 2) = N3.frac (40081340386462759024548560499909190139449) (24417861637137637569383074114133344140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082Y = N3.frac (5049803805000000) (250019450825475481) := rfl
  have hInt10 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62509725791072352177620669732181361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5049803805000000 : Int) * (5049803805000000 : Int) * (62509725791072352177620669732181361 : Int) = (25500518468992478025000000000000 : Int) * 250019450825475481 * 250019450825475481 := rfl
  have hBridge14 : (q11EdgeS000G011082Y * q11EdgeS000G011082Y) = N3.frac (25500518468992478025000000000000) (62509725791072352177620669732181361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G011082Y ^ 2) = (q11EdgeS000G011082Y * q11EdgeS000G011082Y) := pow_two q11EdgeS000G011082Y
  have hBridge16 : (q11EdgeS000G011082Y ^ 2) = N3.frac (25500518468992478025000000000000) (62509725791072352177620669732181361) := hBridge15.trans hBridge14
  have hInt17 : (24417861637137637569383074114133344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62509725791072352177620669732181361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24417861637137637569383074114133344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((40081340386462759024548560499909190139449 : Int) * 62509725791072352177620669732181361 + (25500518468992478025000000000000 : Int) * 24417861637137637569383074114133344140625) * (24417861637137637569383074114133344140625 : Int) = (40091301526489709211277076124909190139449 : Int) * 24417861637137637569383074114133344140625 * 62509725791072352177620669732181361 := rfl
  have hBridge21 : ((q11EdgeS000G011082P07U ^ 2) + (q11EdgeS000G011082Y ^ 2)) = N3.frac (40091301526489709211277076124909190139449) (24417861637137637569383074114133344140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G011082P07LogArgument = N3.frac (40091301526489709211277076124909190139449) (24417861637137637569383074114133344140625) := rfl
  have hInt23 : (24417861637137637569383074114133344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24417861637137637569383074114133344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40091301526489709211277076124909190139449 : Int) * 24417861637137637569383074114133344140625 = (40091301526489709211277076124909190139449 : Int) * 24417861637137637569383074114133344140625 := rfl
  have hBridge26 : ((q11EdgeS000G011082P07U ^ 2) + (q11EdgeS000G011082Y ^ 2)) = q11EdgeS000G011082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G011082P07AtanArgument_exact : q11EdgeS000G011082P07U / q11EdgeS000G011082Y = q11EdgeS000G011082P07AtanArgument := by
  have hBridge1 : q11EdgeS000G011082P07U = N3.frac (200203247692096041643) (156262156765922175625) := rfl
  have hBridge2 : q11EdgeS000G011082Y = N3.frac (5049803805000000) (250019450825475481) := rfl
  have hInt3 : (156262156765922175625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3156127378125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5049803805000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (200203247692096041643 : Int) * 250019450825475481 * (3156127378125000000 : Int) = (200203247692096041643 : Int) * 156262156765922175625 * (5049803805000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G011082P07U / q11EdgeS000G011082Y) = N3.frac (200203247692096041643) (3156127378125000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G011082P07AtanArgument = N3.frac (200203247692096041643) (3156127378125000000) := rfl
  have hInt10 : (3156127378125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3156127378125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200203247692096041643 : Int) * 3156127378125000000 = (200203247692096041643 : Int) * 3156127378125000000 := rfl
  have hBridge13 : (q11EdgeS000G011082P07U / q11EdgeS000G011082Y) = q11EdgeS000G011082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G011082P07LogK : Int := 1
def q11EdgeS000G011082P07LogDown : Rat := ((902635391585 : Rat) / 1099511627776)
def q11EdgeS000G011082P07LogUp : Rat := ((451317695793 : Rat) / 549755813888)
def q11EdgeS000G011082P07LogY : Rat := ((-196876236191 : Rat) / 2002147019361)
theorem q11EdgeS000G011082P07LogK_exact : logRed q11EdgeS000G011082P07LogArgument = q11EdgeS000G011082P07LogK := by
  have hBridge1 : q11EdgeS000G011082P07LogArgument = N3.frac (40091301526489709211277076124909190139449) (24417861637137637569383074114133344140625) := rfl
  have hInt2 : (24417861637137637569383074114133344140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (7444135857946686313901302958873323292424 : Int) * 40091301526489709211277076124909190139449 + (-12222409141314133962818029668801751135895 : Int) * 24417861637137637569383074114133344140625 = 1 := rfl
  have hBridge4 : q11EdgeS000G011082P07LogArgument.num = (40091301526489709211277076124909190139449 : Int) ∧ q11EdgeS000G011082P07LogArgument.den = (24417861637137637569383074114133344140625 : Nat) := N3.canonical hInt2 (7444135857946686313901302958873323292424) (-12222409141314133962818029668801751135895) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 40091301526489709211277076124909190139449 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (40091301526489709211277076124909190139449 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 40091301526489709211277076124909190139449 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24417861637137637569383074114133344140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24417861637137637569383074114133344140625 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24417861637137637569383074114133344140625 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (24417861637137637569383074114133344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24417861637137637569383074114133344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40091301526489709211277076124909190139449 : Int) * 1 * (24417861637137637569383074114133344140625 : Int) = (40091301526489709211277076124909190139449 : Int) * 24417861637137637569383074114133344140625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G011082P07LogArgument / pow2z (0 : Int)) = N3.frac (40091301526489709211277076124909190139449) (24417861637137637569383074114133344140625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (24417861637137637569383074114133344140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24417861637137637569383074114133344140624 rfl
  have hInt41 : (4 : Int) * 24417861637137637569383074114133344140625 < (40091301526489709211277076124909190139449 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22602458030918577356298931918194193855846 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G011082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (134 : Int) - 134 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G011082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G011082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 40091301526489709211277076124909190139449 : Int) - (Nat.log2 24417861637137637569383074114133344140625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G011082P07LogArgument (0) he hBridge42
theorem q11EdgeS000G011082P07LogDown_exact : rdn (q11EdgeS000G011082P07LogArgument / pow2z q11EdgeS000G011082P07LogK) = q11EdgeS000G011082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G011082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G011082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G011082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P07LogArgument = N3.frac (40091301526489709211277076124909190139449) (24417861637137637569383074114133344140625) := rfl
  have hInt10 : (24417861637137637569383074114133344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48835723274275275138766148228266688281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40091301526489709211277076124909190139449 : Int) * 1 * (48835723274275275138766148228266688281250 : Int) = (40091301526489709211277076124909190139449 : Int) * 24417861637137637569383074114133344140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P07LogArgument / pow2z q11EdgeS000G011082P07LogK) = N3.frac (40091301526489709211277076124909190139449) (48835723274275275138766148228266688281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (48835723274275275138766148228266688281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (902635391585 : Int) * 48835723274275275138766148228266688281250 ≤ (40091301526489709211277076124909190139449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36972426240361646089113807850234058454174 rfl
  have hInt18 : (40091301526489709211277076124909190139449 : Int) * 1099511627776 < ((902635391585 : Int)+1) * 48835723274275275138766148228266688281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11863297033913629049652340378032629827075 rfl
  have hBridge19 : (rdn (q11EdgeS000G011082P07LogArgument / pow2z q11EdgeS000G011082P07LogK)) = N3.frac (902635391585) 1099511627776 := root129_rdn_cert (902635391585 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G011082P07LogDown = N3.frac (902635391585) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902635391585 : Int) * 1099511627776 = (902635391585 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G011082P07LogArgument / pow2z q11EdgeS000G011082P07LogK)) = q11EdgeS000G011082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G011082P07LogUp_exact : rup (q11EdgeS000G011082P07LogArgument / pow2z q11EdgeS000G011082P07LogK) = q11EdgeS000G011082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G011082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G011082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G011082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P07LogArgument = N3.frac (40091301526489709211277076124909190139449) (24417861637137637569383074114133344140625) := rfl
  have hInt10 : (24417861637137637569383074114133344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48835723274275275138766148228266688281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40091301526489709211277076124909190139449 : Int) * 1 * (48835723274275275138766148228266688281250 : Int) = (40091301526489709211277076124909190139449 : Int) * 24417861637137637569383074114133344140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P07LogArgument / pow2z q11EdgeS000G011082P07LogK) = N3.frac (40091301526489709211277076124909190139449) (48835723274275275138766148228266688281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (48835723274275275138766148228266688281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((902635391586 : Int)-1) * 48835723274275275138766148228266688281250 < (40091301526489709211277076124909190139449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36972426240361646089113807850234058454173 rfl
  have hInt18 : (40091301526489709211277076124909190139449 : Int) * 1099511627776 ≤ (902635391586 : Int) * 48835723274275275138766148228266688281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11863297033913629049652340378032629827076 rfl
  have hBridge19 : (rup (q11EdgeS000G011082P07LogArgument / pow2z q11EdgeS000G011082P07LogK)) = N3.frac (902635391586) 1099511627776 := root129_rup_cert (902635391586 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G011082P07LogUp = N3.frac (451317695793) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902635391586 : Int) * 549755813888 = (451317695793 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G011082P07LogArgument / pow2z q11EdgeS000G011082P07LogK)) = q11EdgeS000G011082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G011082P07LogY_exact : logCoordinate q11EdgeS000G011082P07LogDown = q11EdgeS000G011082P07LogY := by
  have hBridge1 : q11EdgeS000G011082P07LogDown = N3.frac (902635391585) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((902635391585 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-196876236191 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G011082P07LogDown - (1 : Rat)) = N3.frac (-196876236191) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((902635391585 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2002147019361 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G011082P07LogDown + (1 : Rat)) = N3.frac (2002147019361) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2002147019361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2002147019361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-196876236191 : Int) * 1099511627776 * (2002147019361 : Int) = (-196876236191 : Int) * 1099511627776 * (2002147019361 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G011082P07LogDown - (1 : Rat)) / (q11EdgeS000G011082P07LogDown + (1 : Rat))) = N3.frac (-196876236191) (2002147019361) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G011082P07LogDown = ((q11EdgeS000G011082P07LogDown - (1 : Rat)) / (q11EdgeS000G011082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G011082P07LogDown = N3.frac (-196876236191) (2002147019361) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G011082P07LogY = N3.frac (-196876236191) (2002147019361) := rfl
  have hInt23 : (2002147019361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2002147019361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-196876236191 : Int) * 2002147019361 = (-196876236191 : Int) * 2002147019361 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G011082P07LogDown = q11EdgeS000G011082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G011082P07LogH0 : Rat := ((399784592151912106757204394907222123791947208432676302275530551340682119555269057092572760285252517266893257100327552909975052 : Rat) / 398492708108541293575464523991143675687565151361895752561660222130217225986481232087028378502162714810950356697805816036056385)
def q11EdgeS000G011082P07LogH1 : Rat := ((33330124654870872917378001498116359657458860654018371754603531763845510661580446746314020944235655307 : Rat) / 99409628069056050209830953415131779101922118624833656806147821128782176045204186288983120641250477185)
def q11EdgeS000G011082P07LogH2 : Rat := ((4994342227289498381029072058365830786520702256045110096229715907956108409952 : Rat) / 24799134216870855318976740463988916783373531184634187288895386408655071361985)
def q11EdgeS000G011082P07LogH3 : Rat := ((178096796583527640754690053875768777118324030216631 : Rat) / 1237298780514820992940102966811781649608285407966157)
def q11EdgeS000G011082P07LogH4 : Rat := ((4938151314432012373447540 : Rat) / 44094519558497501597331531)
def q11EdgeS000G011082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G011082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G011082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G011082P07LogP1 : Rat := ((38760252376734418188481 : Rat) / 4008592687136136508848321)
def q11EdgeS000G011082P07LogP2 : Rat := ((1502357164308146114046635962237283713641087361 : Rat) / 16068815331361311596624713854698462981925784519041)
def q11EdgeS000G011082P07LogP3 : Rat := ((58231742848578801240193929268864312349181434224274151464276684888641 : Rat) / 64413335628235987841498027179191991645126055025023863088039964697805380161)
def q11EdgeS000G011082P07LogP4 : Rat := ((2257077049148013940088403163536475687252738600618185482614803132371858112161895790433944321 : Rat) / 258206826153392338207353125753589036628369139285282225470513821113719937779751133218137975691559681)
def q11EdgeS000G011082P07LogP5 : Rat := ((87484876058712014534689975771829258635864642324917194708001360533175772343048980291429592460097153693120437566401 : Rat) / 1035045995087120243053154607769204352435234159381547409251065512026538249315535667758515268836786272236234692721573548145601)
def q11EdgeS000G011082P07LogP6 : Rat := ((3390935875183008361062487752546064610046387645407746796017449047163037575744157644451401126586078379368909262929819768768450282570826881 : Rat) / 4149077806755775682461135072247654609373354612925776667550346939720092409981837100082561358792677436640854262078861561614381469693856989637732385921)
theorem q11EdgeS000G011082P07LogH6_exact : hsum (q11EdgeS000G011082P07LogY ^ 2) 6 0 = q11EdgeS000G011082P07LogH6 := by
  have hBridge1 : q11EdgeS000G011082P07LogY = N3.frac (-196876236191) (2002147019361) := rfl
  have hInt2 : (2002147019361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2002147019361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4008592687136136508848321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-196876236191 : Int) * (-196876236191 : Int) * (4008592687136136508848321 : Int) = (38760252376734418188481 : Int) * 2002147019361 * 2002147019361 := rfl
  have hBridge6 : (q11EdgeS000G011082P07LogY * q11EdgeS000G011082P07LogY) = N3.frac (38760252376734418188481) (4008592687136136508848321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P07LogY ^ 2) = (q11EdgeS000G011082P07LogY * q11EdgeS000G011082P07LogY) := pow_two q11EdgeS000G011082P07LogY
  have hBridge8 : (q11EdgeS000G011082P07LogY ^ 2) = N3.frac (38760252376734418188481) (4008592687136136508848321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G011082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G011082P07LogH5_exact : hsum (q11EdgeS000G011082P07LogY ^ 2) 5 1 = q11EdgeS000G011082P07LogH5 := by
  have hBridge1 : q11EdgeS000G011082P07LogY = N3.frac (-196876236191) (2002147019361) := rfl
  have hInt2 : (2002147019361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2002147019361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4008592687136136508848321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-196876236191 : Int) * (-196876236191 : Int) * (4008592687136136508848321 : Int) = (38760252376734418188481 : Int) * 2002147019361 * 2002147019361 := rfl
  have hBridge6 : (q11EdgeS000G011082P07LogY * q11EdgeS000G011082P07LogY) = N3.frac (38760252376734418188481) (4008592687136136508848321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P07LogY ^ 2) = (q11EdgeS000G011082P07LogY * q11EdgeS000G011082P07LogY) := pow_two q11EdgeS000G011082P07LogY
  have hBridge8 : (q11EdgeS000G011082P07LogY ^ 2) = N3.frac (38760252376734418188481) (4008592687136136508848321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4008592687136136508848321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38760252376734418188481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4008592687136136508848321 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G011082P07LogY ^ 2) * q11EdgeS000G011082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G011082P07LogY ^ 2) * q11EdgeS000G011082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G011082P07LogY ^ 2) * q11EdgeS000G011082P07LogH6)) = q11EdgeS000G011082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082P07LogY ^ 2) 5 0 q11EdgeS000G011082P07LogH6 q11EdgeS000G011082P07LogH5 q11EdgeS000G011082P07LogH6_exact hBridge32
theorem q11EdgeS000G011082P07LogH4_exact : hsum (q11EdgeS000G011082P07LogY ^ 2) 4 2 = q11EdgeS000G011082P07LogH4 := by
  have hBridge1 : q11EdgeS000G011082P07LogY = N3.frac (-196876236191) (2002147019361) := rfl
  have hInt2 : (2002147019361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2002147019361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4008592687136136508848321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-196876236191 : Int) * (-196876236191 : Int) * (4008592687136136508848321 : Int) = (38760252376734418188481 : Int) * 2002147019361 * 2002147019361 := rfl
  have hBridge6 : (q11EdgeS000G011082P07LogY * q11EdgeS000G011082P07LogY) = N3.frac (38760252376734418188481) (4008592687136136508848321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P07LogY ^ 2) = (q11EdgeS000G011082P07LogY * q11EdgeS000G011082P07LogY) := pow_two q11EdgeS000G011082P07LogY
  have hBridge8 : (q11EdgeS000G011082P07LogY ^ 2) = N3.frac (38760252376734418188481) (4008592687136136508848321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P07LogH4 = N3.frac (4938151314432012373447540) (44094519558497501597331531) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4008592687136136508848321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44094519558497501597331531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38760252376734418188481 : Int) * (1 : Int) * (44094519558497501597331531 : Int) = (38760252376734418188481 : Int) * 4008592687136136508848321 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G011082P07LogY ^ 2) * q11EdgeS000G011082P07LogH5) = N3.frac (38760252376734418188481) (44094519558497501597331531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44094519558497501597331531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (44094519558497501597331531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44094519558497501597331531 + (38760252376734418188481 : Int) * 9) * (44094519558497501597331531 : Int) = (4938151314432012373447540 : Int) * 9 * 44094519558497501597331531 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G011082P07LogY ^ 2) * q11EdgeS000G011082P07LogH5)) = N3.frac (4938151314432012373447540) (44094519558497501597331531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (44094519558497501597331531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44094519558497501597331531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4938151314432012373447540 : Int) * 44094519558497501597331531 = (4938151314432012373447540 : Int) * 44094519558497501597331531 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G011082P07LogY ^ 2) * q11EdgeS000G011082P07LogH5)) = q11EdgeS000G011082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082P07LogY ^ 2) 4 1 q11EdgeS000G011082P07LogH5 q11EdgeS000G011082P07LogH4 q11EdgeS000G011082P07LogH5_exact hBridge32
theorem q11EdgeS000G011082P07LogH3_exact : hsum (q11EdgeS000G011082P07LogY ^ 2) 3 3 = q11EdgeS000G011082P07LogH3 := by
  have hBridge1 : q11EdgeS000G011082P07LogY = N3.frac (-196876236191) (2002147019361) := rfl
  have hInt2 : (2002147019361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2002147019361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4008592687136136508848321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-196876236191 : Int) * (-196876236191 : Int) * (4008592687136136508848321 : Int) = (38760252376734418188481 : Int) * 2002147019361 * 2002147019361 := rfl
  have hBridge6 : (q11EdgeS000G011082P07LogY * q11EdgeS000G011082P07LogY) = N3.frac (38760252376734418188481) (4008592687136136508848321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P07LogY ^ 2) = (q11EdgeS000G011082P07LogY * q11EdgeS000G011082P07LogY) := pow_two q11EdgeS000G011082P07LogY
  have hBridge8 : (q11EdgeS000G011082P07LogY ^ 2) = N3.frac (38760252376734418188481) (4008592687136136508848321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P07LogH3 = N3.frac (178096796583527640754690053875768777118324030216631) (1237298780514820992940102966811781649608285407966157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082P07LogH4 = N3.frac (4938151314432012373447540) (44094519558497501597331531) := rfl
  have hInt19 : (4008592687136136508848321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (44094519558497501597331531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (176756968644974427562871852401683092801183629709451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38760252376734418188481 : Int) * (4938151314432012373447540 : Int) * (176756968644974427562871852401683092801183629709451 : Int) = (191403991221887598831171639155097759591485786740 : Int) * 4008592687136136508848321 * 44094519558497501597331531 := rfl
  have hBridge23 : ((q11EdgeS000G011082P07LogY ^ 2) * q11EdgeS000G011082P07LogH4) = N3.frac (191403991221887598831171639155097759591485786740) (176756968644974427562871852401683092801183629709451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (176756968644974427562871852401683092801183629709451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1237298780514820992940102966811781649608285407966157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 176756968644974427562871852401683092801183629709451 + (191403991221887598831171639155097759591485786740 : Int) * 7) * (1237298780514820992940102966811781649608285407966157 : Int) = (178096796583527640754690053875768777118324030216631 : Int) * 7 * 176756968644974427562871852401683092801183629709451 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G011082P07LogY ^ 2) * q11EdgeS000G011082P07LogH4)) = N3.frac (178096796583527640754690053875768777118324030216631) (1237298780514820992940102966811781649608285407966157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1237298780514820992940102966811781649608285407966157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1237298780514820992940102966811781649608285407966157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (178096796583527640754690053875768777118324030216631 : Int) * 1237298780514820992940102966811781649608285407966157 = (178096796583527640754690053875768777118324030216631 : Int) * 1237298780514820992940102966811781649608285407966157 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G011082P07LogY ^ 2) * q11EdgeS000G011082P07LogH4)) = q11EdgeS000G011082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082P07LogY ^ 2) 3 2 q11EdgeS000G011082P07LogH4 q11EdgeS000G011082P07LogH3 q11EdgeS000G011082P07LogH4_exact hBridge32
theorem q11EdgeS000G011082P07LogH2_exact : hsum (q11EdgeS000G011082P07LogY ^ 2) 2 4 = q11EdgeS000G011082P07LogH2 := by
  have hBridge1 : q11EdgeS000G011082P07LogY = N3.frac (-196876236191) (2002147019361) := rfl
  have hInt2 : (2002147019361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2002147019361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4008592687136136508848321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-196876236191 : Int) * (-196876236191 : Int) * (4008592687136136508848321 : Int) = (38760252376734418188481 : Int) * 2002147019361 * 2002147019361 := rfl
  have hBridge6 : (q11EdgeS000G011082P07LogY * q11EdgeS000G011082P07LogY) = N3.frac (38760252376734418188481) (4008592687136136508848321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P07LogY ^ 2) = (q11EdgeS000G011082P07LogY * q11EdgeS000G011082P07LogY) := pow_two q11EdgeS000G011082P07LogY
  have hBridge8 : (q11EdgeS000G011082P07LogY ^ 2) = N3.frac (38760252376734418188481) (4008592687136136508848321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P07LogH2 = N3.frac (4994342227289498381029072058365830786520702256045110096229715907956108409952) (24799134216870855318976740463988916783373531184634187288895386408655071361985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082P07LogH3 = N3.frac (178096796583527640754690053875768777118324030216631) (1237298780514820992940102966811781649608285407966157) := rfl
  have hInt19 : (4008592687136136508848321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1237298780514820992940102966811781649608285407966157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4959826843374171063795348092797783356674706236926837457779077281731014272397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38760252376734418188481 : Int) * (178096796583527640754690053875768777118324030216631 : Int) * (4959826843374171063795348092797783356674706236926837457779077281731014272397 : Int) = (6903076783065463446744793113609485969199203823654527690127725245018827511 : Int) * 4008592687136136508848321 * 1237298780514820992940102966811781649608285407966157 := rfl
  have hBridge23 : ((q11EdgeS000G011082P07LogY ^ 2) * q11EdgeS000G011082P07LogH3) = N3.frac (6903076783065463446744793113609485969199203823654527690127725245018827511) (4959826843374171063795348092797783356674706236926837457779077281731014272397) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4959826843374171063795348092797783356674706236926837457779077281731014272397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24799134216870855318976740463988916783373531184634187288895386408655071361985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4959826843374171063795348092797783356674706236926837457779077281731014272397 + (6903076783065463446744793113609485969199203823654527690127725245018827511 : Int) * 5) * (24799134216870855318976740463988916783373531184634187288895386408655071361985 : Int) = (4994342227289498381029072058365830786520702256045110096229715907956108409952 : Int) * 5 * 4959826843374171063795348092797783356674706236926837457779077281731014272397 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G011082P07LogY ^ 2) * q11EdgeS000G011082P07LogH3)) = N3.frac (4994342227289498381029072058365830786520702256045110096229715907956108409952) (24799134216870855318976740463988916783373531184634187288895386408655071361985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24799134216870855318976740463988916783373531184634187288895386408655071361985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24799134216870855318976740463988916783373531184634187288895386408655071361985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4994342227289498381029072058365830786520702256045110096229715907956108409952 : Int) * 24799134216870855318976740463988916783373531184634187288895386408655071361985 = (4994342227289498381029072058365830786520702256045110096229715907956108409952 : Int) * 24799134216870855318976740463988916783373531184634187288895386408655071361985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G011082P07LogY ^ 2) * q11EdgeS000G011082P07LogH3)) = q11EdgeS000G011082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082P07LogY ^ 2) 2 3 q11EdgeS000G011082P07LogH3 q11EdgeS000G011082P07LogH2 q11EdgeS000G011082P07LogH3_exact hBridge32
theorem q11EdgeS000G011082P07LogH1_exact : hsum (q11EdgeS000G011082P07LogY ^ 2) 1 5 = q11EdgeS000G011082P07LogH1 := by
  have hBridge1 : q11EdgeS000G011082P07LogY = N3.frac (-196876236191) (2002147019361) := rfl
  have hInt2 : (2002147019361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2002147019361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4008592687136136508848321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-196876236191 : Int) * (-196876236191 : Int) * (4008592687136136508848321 : Int) = (38760252376734418188481 : Int) * 2002147019361 * 2002147019361 := rfl
  have hBridge6 : (q11EdgeS000G011082P07LogY * q11EdgeS000G011082P07LogY) = N3.frac (38760252376734418188481) (4008592687136136508848321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P07LogY ^ 2) = (q11EdgeS000G011082P07LogY * q11EdgeS000G011082P07LogY) := pow_two q11EdgeS000G011082P07LogY
  have hBridge8 : (q11EdgeS000G011082P07LogY ^ 2) = N3.frac (38760252376734418188481) (4008592687136136508848321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P07LogH1 = N3.frac (33330124654870872917378001498116359657458860654018371754603531763845510661580446746314020944235655307) (99409628069056050209830953415131779101922118624833656806147821128782176045204186288983120641250477185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082P07LogH2 = N3.frac (4994342227289498381029072058365830786520702256045110096229715907956108409952) (24799134216870855318976740463988916783373531184634187288895386408655071361985) := rfl
  have hInt19 : (4008592687136136508848321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24799134216870855318976740463988916783373531184634187288895386408655071361985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (99409628069056050209830953415131779101922118624833656806147821128782176045204186288983120641250477185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38760252376734418188481 : Int) * (4994342227289498381029072058365830786520702256045110096229715907956108409952 : Int) * (99409628069056050209830953415131779101922118624833656806147821128782176045204186288983120641250477185 : Int) = (193581965185522847434350359739099956818154445740486152554258054251451979845717983319647397152162912 : Int) * 4008592687136136508848321 * 24799134216870855318976740463988916783373531184634187288895386408655071361985 := rfl
  have hBridge23 : ((q11EdgeS000G011082P07LogY ^ 2) * q11EdgeS000G011082P07LogH2) = N3.frac (193581965185522847434350359739099956818154445740486152554258054251451979845717983319647397152162912) (99409628069056050209830953415131779101922118624833656806147821128782176045204186288983120641250477185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (99409628069056050209830953415131779101922118624833656806147821128782176045204186288983120641250477185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (99409628069056050209830953415131779101922118624833656806147821128782176045204186288983120641250477185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 99409628069056050209830953415131779101922118624833656806147821128782176045204186288983120641250477185 + (193581965185522847434350359739099956818154445740486152554258054251451979845717983319647397152162912 : Int) * 3) * (99409628069056050209830953415131779101922118624833656806147821128782176045204186288983120641250477185 : Int) = (33330124654870872917378001498116359657458860654018371754603531763845510661580446746314020944235655307 : Int) * 3 * 99409628069056050209830953415131779101922118624833656806147821128782176045204186288983120641250477185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G011082P07LogY ^ 2) * q11EdgeS000G011082P07LogH2)) = N3.frac (33330124654870872917378001498116359657458860654018371754603531763845510661580446746314020944235655307) (99409628069056050209830953415131779101922118624833656806147821128782176045204186288983120641250477185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (99409628069056050209830953415131779101922118624833656806147821128782176045204186288983120641250477185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (99409628069056050209830953415131779101922118624833656806147821128782176045204186288983120641250477185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33330124654870872917378001498116359657458860654018371754603531763845510661580446746314020944235655307 : Int) * 99409628069056050209830953415131779101922118624833656806147821128782176045204186288983120641250477185 = (33330124654870872917378001498116359657458860654018371754603531763845510661580446746314020944235655307 : Int) * 99409628069056050209830953415131779101922118624833656806147821128782176045204186288983120641250477185 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G011082P07LogY ^ 2) * q11EdgeS000G011082P07LogH2)) = q11EdgeS000G011082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082P07LogY ^ 2) 1 4 q11EdgeS000G011082P07LogH2 q11EdgeS000G011082P07LogH1 q11EdgeS000G011082P07LogH2_exact hBridge32
theorem q11EdgeS000G011082P07LogH0_exact : hsum (q11EdgeS000G011082P07LogY ^ 2) 0 6 = q11EdgeS000G011082P07LogH0 := by
  have hBridge1 : q11EdgeS000G011082P07LogY = N3.frac (-196876236191) (2002147019361) := rfl
  have hInt2 : (2002147019361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2002147019361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4008592687136136508848321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-196876236191 : Int) * (-196876236191 : Int) * (4008592687136136508848321 : Int) = (38760252376734418188481 : Int) * 2002147019361 * 2002147019361 := rfl
  have hBridge6 : (q11EdgeS000G011082P07LogY * q11EdgeS000G011082P07LogY) = N3.frac (38760252376734418188481) (4008592687136136508848321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P07LogY ^ 2) = (q11EdgeS000G011082P07LogY * q11EdgeS000G011082P07LogY) := pow_two q11EdgeS000G011082P07LogY
  have hBridge8 : (q11EdgeS000G011082P07LogY ^ 2) = N3.frac (38760252376734418188481) (4008592687136136508848321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P07LogH0 = N3.frac (399784592151912106757204394907222123791947208432676302275530551340682119555269057092572760285252517266893257100327552909975052) (398492708108541293575464523991143675687565151361895752561660222130217225986481232087028378502162714810950356697805816036056385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082P07LogH1 = N3.frac (33330124654870872917378001498116359657458860654018371754603531763845510661580446746314020944235655307) (99409628069056050209830953415131779101922118624833656806147821128782176045204186288983120641250477185) := rfl
  have hInt19 : (4008592687136136508848321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (99409628069056050209830953415131779101922118624833656806147821128782176045204186288983120641250477185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (398492708108541293575464523991143675687565151361895752561660222130217225986481232087028378502162714810950356697805816036056385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38760252376734418188481 : Int) * (33330124654870872917378001498116359657458860654018371754603531763845510661580446746314020944235655307 : Int) * (398492708108541293575464523991143675687565151361895752561660222130217225986481232087028378502162714810950356697805816036056385 : Int) = (1291884043370813181739870916078448104382057070780549713870329210464893568787825005544381783089802455942900402521736873918667 : Int) * 4008592687136136508848321 * 99409628069056050209830953415131779101922118624833656806147821128782176045204186288983120641250477185 := rfl
  have hBridge23 : ((q11EdgeS000G011082P07LogY ^ 2) * q11EdgeS000G011082P07LogH1) = N3.frac (1291884043370813181739870916078448104382057070780549713870329210464893568787825005544381783089802455942900402521736873918667) (398492708108541293575464523991143675687565151361895752561660222130217225986481232087028378502162714810950356697805816036056385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (398492708108541293575464523991143675687565151361895752561660222130217225986481232087028378502162714810950356697805816036056385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (398492708108541293575464523991143675687565151361895752561660222130217225986481232087028378502162714810950356697805816036056385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 398492708108541293575464523991143675687565151361895752561660222130217225986481232087028378502162714810950356697805816036056385 + (1291884043370813181739870916078448104382057070780549713870329210464893568787825005544381783089802455942900402521736873918667 : Int) * 1) * (398492708108541293575464523991143675687565151361895752561660222130217225986481232087028378502162714810950356697805816036056385 : Int) = (399784592151912106757204394907222123791947208432676302275530551340682119555269057092572760285252517266893257100327552909975052 : Int) * 1 * 398492708108541293575464523991143675687565151361895752561660222130217225986481232087028378502162714810950356697805816036056385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G011082P07LogY ^ 2) * q11EdgeS000G011082P07LogH1)) = N3.frac (399784592151912106757204394907222123791947208432676302275530551340682119555269057092572760285252517266893257100327552909975052) (398492708108541293575464523991143675687565151361895752561660222130217225986481232087028378502162714810950356697805816036056385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (398492708108541293575464523991143675687565151361895752561660222130217225986481232087028378502162714810950356697805816036056385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (398492708108541293575464523991143675687565151361895752561660222130217225986481232087028378502162714810950356697805816036056385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (399784592151912106757204394907222123791947208432676302275530551340682119555269057092572760285252517266893257100327552909975052 : Int) * 398492708108541293575464523991143675687565151361895752561660222130217225986481232087028378502162714810950356697805816036056385 = (399784592151912106757204394907222123791947208432676302275530551340682119555269057092572760285252517266893257100327552909975052 : Int) * 398492708108541293575464523991143675687565151361895752561660222130217225986481232087028378502162714810950356697805816036056385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G011082P07LogY ^ 2) * q11EdgeS000G011082P07LogH1)) = q11EdgeS000G011082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082P07LogY ^ 2) 0 5 q11EdgeS000G011082P07LogH1 q11EdgeS000G011082P07LogH0 q11EdgeS000G011082P07LogH1_exact hBridge32
theorem q11EdgeS000G011082P07LogP0_exact : (q11EdgeS000G011082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G011082P07LogP0 := by
  have hBridge1 : q11EdgeS000G011082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G011082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G011082P07LogP1_exact : (q11EdgeS000G011082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G011082P07LogP1 := by
  have hBridge1 : q11EdgeS000G011082P07LogP1 = N3.frac (38760252376734418188481) (4008592687136136508848321) := rfl
  have hBridge2 : q11EdgeS000G011082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G011082P07LogY = N3.frac (-196876236191) (2002147019361) := rfl
  have hInt4 : (2002147019361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2002147019361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4008592687136136508848321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-196876236191 : Int) * (-196876236191 : Int) * (4008592687136136508848321 : Int) = (38760252376734418188481 : Int) * 2002147019361 * 2002147019361 := rfl
  have hBridge8 : (q11EdgeS000G011082P07LogY * q11EdgeS000G011082P07LogY) = N3.frac (38760252376734418188481) (4008592687136136508848321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P07LogY ^ 2) = (q11EdgeS000G011082P07LogY * q11EdgeS000G011082P07LogY) := pow_two q11EdgeS000G011082P07LogY
  have hBridge10 : (q11EdgeS000G011082P07LogY ^ 2) = N3.frac (38760252376734418188481) (4008592687136136508848321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4008592687136136508848321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4008592687136136508848321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (38760252376734418188481 : Int) * (4008592687136136508848321 : Int) = (38760252376734418188481 : Int) * 1 * 4008592687136136508848321 := rfl
  have hBridge15 : (q11EdgeS000G011082P07LogP0 * (q11EdgeS000G011082P07LogY ^ 2)) = N3.frac (38760252376734418188481) (4008592687136136508848321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4008592687136136508848321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4008592687136136508848321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38760252376734418188481 : Int) * 4008592687136136508848321 = (38760252376734418188481 : Int) * 4008592687136136508848321 := rfl
  have hBridge19 : (q11EdgeS000G011082P07LogP0 * (q11EdgeS000G011082P07LogY ^ 2)) = q11EdgeS000G011082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P07LogY ^ 2) 0 q11EdgeS000G011082P07LogP0 q11EdgeS000G011082P07LogP1 q11EdgeS000G011082P07LogP0_exact hBridge19
theorem q11EdgeS000G011082P07LogP2_exact : (q11EdgeS000G011082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G011082P07LogP2 := by
  have hBridge1 : q11EdgeS000G011082P07LogP2 = N3.frac (1502357164308146114046635962237283713641087361) (16068815331361311596624713854698462981925784519041) := rfl
  have hBridge2 : q11EdgeS000G011082P07LogP1 = N3.frac (38760252376734418188481) (4008592687136136508848321) := rfl
  have hBridge3 : q11EdgeS000G011082P07LogY = N3.frac (-196876236191) (2002147019361) := rfl
  have hInt4 : (2002147019361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2002147019361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4008592687136136508848321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-196876236191 : Int) * (-196876236191 : Int) * (4008592687136136508848321 : Int) = (38760252376734418188481 : Int) * 2002147019361 * 2002147019361 := rfl
  have hBridge8 : (q11EdgeS000G011082P07LogY * q11EdgeS000G011082P07LogY) = N3.frac (38760252376734418188481) (4008592687136136508848321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P07LogY ^ 2) = (q11EdgeS000G011082P07LogY * q11EdgeS000G011082P07LogY) := pow_two q11EdgeS000G011082P07LogY
  have hBridge10 : (q11EdgeS000G011082P07LogY ^ 2) = N3.frac (38760252376734418188481) (4008592687136136508848321) := hBridge9.trans hBridge8
  have hInt11 : (4008592687136136508848321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4008592687136136508848321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16068815331361311596624713854698462981925784519041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38760252376734418188481 : Int) * (38760252376734418188481 : Int) * (16068815331361311596624713854698462981925784519041 : Int) = (1502357164308146114046635962237283713641087361 : Int) * 4008592687136136508848321 * 4008592687136136508848321 := rfl
  have hBridge15 : (q11EdgeS000G011082P07LogP1 * (q11EdgeS000G011082P07LogY ^ 2)) = N3.frac (1502357164308146114046635962237283713641087361) (16068815331361311596624713854698462981925784519041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16068815331361311596624713854698462981925784519041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16068815331361311596624713854698462981925784519041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1502357164308146114046635962237283713641087361 : Int) * 16068815331361311596624713854698462981925784519041 = (1502357164308146114046635962237283713641087361 : Int) * 16068815331361311596624713854698462981925784519041 := rfl
  have hBridge19 : (q11EdgeS000G011082P07LogP1 * (q11EdgeS000G011082P07LogY ^ 2)) = q11EdgeS000G011082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P07LogY ^ 2) 1 q11EdgeS000G011082P07LogP1 q11EdgeS000G011082P07LogP2 q11EdgeS000G011082P07LogP1_exact hBridge19
theorem q11EdgeS000G011082P07LogP3_exact : (q11EdgeS000G011082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G011082P07LogP3 := by
  have hBridge1 : q11EdgeS000G011082P07LogP3 = N3.frac (58231742848578801240193929268864312349181434224274151464276684888641) (64413335628235987841498027179191991645126055025023863088039964697805380161) := rfl
  have hBridge2 : q11EdgeS000G011082P07LogP2 = N3.frac (1502357164308146114046635962237283713641087361) (16068815331361311596624713854698462981925784519041) := rfl
  have hBridge3 : q11EdgeS000G011082P07LogY = N3.frac (-196876236191) (2002147019361) := rfl
  have hInt4 : (2002147019361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2002147019361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4008592687136136508848321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-196876236191 : Int) * (-196876236191 : Int) * (4008592687136136508848321 : Int) = (38760252376734418188481 : Int) * 2002147019361 * 2002147019361 := rfl
  have hBridge8 : (q11EdgeS000G011082P07LogY * q11EdgeS000G011082P07LogY) = N3.frac (38760252376734418188481) (4008592687136136508848321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P07LogY ^ 2) = (q11EdgeS000G011082P07LogY * q11EdgeS000G011082P07LogY) := pow_two q11EdgeS000G011082P07LogY
  have hBridge10 : (q11EdgeS000G011082P07LogY ^ 2) = N3.frac (38760252376734418188481) (4008592687136136508848321) := hBridge9.trans hBridge8
  have hInt11 : (16068815331361311596624713854698462981925784519041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4008592687136136508848321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64413335628235987841498027179191991645126055025023863088039964697805380161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1502357164308146114046635962237283713641087361 : Int) * (38760252376734418188481 : Int) * (64413335628235987841498027179191991645126055025023863088039964697805380161 : Int) = (58231742848578801240193929268864312349181434224274151464276684888641 : Int) * 16068815331361311596624713854698462981925784519041 * 4008592687136136508848321 := rfl
  have hBridge15 : (q11EdgeS000G011082P07LogP2 * (q11EdgeS000G011082P07LogY ^ 2)) = N3.frac (58231742848578801240193929268864312349181434224274151464276684888641) (64413335628235987841498027179191991645126055025023863088039964697805380161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (64413335628235987841498027179191991645126055025023863088039964697805380161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (64413335628235987841498027179191991645126055025023863088039964697805380161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (58231742848578801240193929268864312349181434224274151464276684888641 : Int) * 64413335628235987841498027179191991645126055025023863088039964697805380161 = (58231742848578801240193929268864312349181434224274151464276684888641 : Int) * 64413335628235987841498027179191991645126055025023863088039964697805380161 := rfl
  have hBridge19 : (q11EdgeS000G011082P07LogP2 * (q11EdgeS000G011082P07LogY ^ 2)) = q11EdgeS000G011082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P07LogY ^ 2) 2 q11EdgeS000G011082P07LogP2 q11EdgeS000G011082P07LogP3 q11EdgeS000G011082P07LogP2_exact hBridge19
theorem q11EdgeS000G011082P07LogP4_exact : (q11EdgeS000G011082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G011082P07LogP4 := by
  have hBridge1 : q11EdgeS000G011082P07LogP4 = N3.frac (2257077049148013940088403163536475687252738600618185482614803132371858112161895790433944321) (258206826153392338207353125753589036628369139285282225470513821113719937779751133218137975691559681) := rfl
  have hBridge2 : q11EdgeS000G011082P07LogP3 = N3.frac (58231742848578801240193929268864312349181434224274151464276684888641) (64413335628235987841498027179191991645126055025023863088039964697805380161) := rfl
  have hBridge3 : q11EdgeS000G011082P07LogY = N3.frac (-196876236191) (2002147019361) := rfl
  have hInt4 : (2002147019361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2002147019361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4008592687136136508848321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-196876236191 : Int) * (-196876236191 : Int) * (4008592687136136508848321 : Int) = (38760252376734418188481 : Int) * 2002147019361 * 2002147019361 := rfl
  have hBridge8 : (q11EdgeS000G011082P07LogY * q11EdgeS000G011082P07LogY) = N3.frac (38760252376734418188481) (4008592687136136508848321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P07LogY ^ 2) = (q11EdgeS000G011082P07LogY * q11EdgeS000G011082P07LogY) := pow_two q11EdgeS000G011082P07LogY
  have hBridge10 : (q11EdgeS000G011082P07LogY ^ 2) = N3.frac (38760252376734418188481) (4008592687136136508848321) := hBridge9.trans hBridge8
  have hInt11 : (64413335628235987841498027179191991645126055025023863088039964697805380161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4008592687136136508848321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (258206826153392338207353125753589036628369139285282225470513821113719937779751133218137975691559681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58231742848578801240193929268864312349181434224274151464276684888641 : Int) * (38760252376734418188481 : Int) * (258206826153392338207353125753589036628369139285282225470513821113719937779751133218137975691559681 : Int) = (2257077049148013940088403163536475687252738600618185482614803132371858112161895790433944321 : Int) * 64413335628235987841498027179191991645126055025023863088039964697805380161 * 4008592687136136508848321 := rfl
  have hBridge15 : (q11EdgeS000G011082P07LogP3 * (q11EdgeS000G011082P07LogY ^ 2)) = N3.frac (2257077049148013940088403163536475687252738600618185482614803132371858112161895790433944321) (258206826153392338207353125753589036628369139285282225470513821113719937779751133218137975691559681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (258206826153392338207353125753589036628369139285282225470513821113719937779751133218137975691559681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (258206826153392338207353125753589036628369139285282225470513821113719937779751133218137975691559681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2257077049148013940088403163536475687252738600618185482614803132371858112161895790433944321 : Int) * 258206826153392338207353125753589036628369139285282225470513821113719937779751133218137975691559681 = (2257077049148013940088403163536475687252738600618185482614803132371858112161895790433944321 : Int) * 258206826153392338207353125753589036628369139285282225470513821113719937779751133218137975691559681 := rfl
  have hBridge19 : (q11EdgeS000G011082P07LogP3 * (q11EdgeS000G011082P07LogY ^ 2)) = q11EdgeS000G011082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P07LogY ^ 2) 3 q11EdgeS000G011082P07LogP3 q11EdgeS000G011082P07LogP4 q11EdgeS000G011082P07LogP3_exact hBridge19
theorem q11EdgeS000G011082P07LogP5_exact : (q11EdgeS000G011082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G011082P07LogP5 := by
  have hBridge1 : q11EdgeS000G011082P07LogP5 = N3.frac (87484876058712014534689975771829258635864642324917194708001360533175772343048980291429592460097153693120437566401) (1035045995087120243053154607769204352435234159381547409251065512026538249315535667758515268836786272236234692721573548145601) := rfl
  have hBridge2 : q11EdgeS000G011082P07LogP4 = N3.frac (2257077049148013940088403163536475687252738600618185482614803132371858112161895790433944321) (258206826153392338207353125753589036628369139285282225470513821113719937779751133218137975691559681) := rfl
  have hBridge3 : q11EdgeS000G011082P07LogY = N3.frac (-196876236191) (2002147019361) := rfl
  have hInt4 : (2002147019361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2002147019361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4008592687136136508848321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-196876236191 : Int) * (-196876236191 : Int) * (4008592687136136508848321 : Int) = (38760252376734418188481 : Int) * 2002147019361 * 2002147019361 := rfl
  have hBridge8 : (q11EdgeS000G011082P07LogY * q11EdgeS000G011082P07LogY) = N3.frac (38760252376734418188481) (4008592687136136508848321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P07LogY ^ 2) = (q11EdgeS000G011082P07LogY * q11EdgeS000G011082P07LogY) := pow_two q11EdgeS000G011082P07LogY
  have hBridge10 : (q11EdgeS000G011082P07LogY ^ 2) = N3.frac (38760252376734418188481) (4008592687136136508848321) := hBridge9.trans hBridge8
  have hInt11 : (258206826153392338207353125753589036628369139285282225470513821113719937779751133218137975691559681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4008592687136136508848321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1035045995087120243053154607769204352435234159381547409251065512026538249315535667758515268836786272236234692721573548145601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2257077049148013940088403163536475687252738600618185482614803132371858112161895790433944321 : Int) * (38760252376734418188481 : Int) * (1035045995087120243053154607769204352435234159381547409251065512026538249315535667758515268836786272236234692721573548145601 : Int) = (87484876058712014534689975771829258635864642324917194708001360533175772343048980291429592460097153693120437566401 : Int) * 258206826153392338207353125753589036628369139285282225470513821113719937779751133218137975691559681 * 4008592687136136508848321 := rfl
  have hBridge15 : (q11EdgeS000G011082P07LogP4 * (q11EdgeS000G011082P07LogY ^ 2)) = N3.frac (87484876058712014534689975771829258635864642324917194708001360533175772343048980291429592460097153693120437566401) (1035045995087120243053154607769204352435234159381547409251065512026538249315535667758515268836786272236234692721573548145601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1035045995087120243053154607769204352435234159381547409251065512026538249315535667758515268836786272236234692721573548145601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1035045995087120243053154607769204352435234159381547409251065512026538249315535667758515268836786272236234692721573548145601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (87484876058712014534689975771829258635864642324917194708001360533175772343048980291429592460097153693120437566401 : Int) * 1035045995087120243053154607769204352435234159381547409251065512026538249315535667758515268836786272236234692721573548145601 = (87484876058712014534689975771829258635864642324917194708001360533175772343048980291429592460097153693120437566401 : Int) * 1035045995087120243053154607769204352435234159381547409251065512026538249315535667758515268836786272236234692721573548145601 := rfl
  have hBridge19 : (q11EdgeS000G011082P07LogP4 * (q11EdgeS000G011082P07LogY ^ 2)) = q11EdgeS000G011082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P07LogY ^ 2) 4 q11EdgeS000G011082P07LogP4 q11EdgeS000G011082P07LogP5 q11EdgeS000G011082P07LogP4_exact hBridge19
theorem q11EdgeS000G011082P07LogP6_exact : (q11EdgeS000G011082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G011082P07LogP6 := by
  have hBridge1 : q11EdgeS000G011082P07LogP6 = N3.frac (3390935875183008361062487752546064610046387645407746796017449047163037575744157644451401126586078379368909262929819768768450282570826881) (4149077806755775682461135072247654609373354612925776667550346939720092409981837100082561358792677436640854262078861561614381469693856989637732385921) := rfl
  have hBridge2 : q11EdgeS000G011082P07LogP5 = N3.frac (87484876058712014534689975771829258635864642324917194708001360533175772343048980291429592460097153693120437566401) (1035045995087120243053154607769204352435234159381547409251065512026538249315535667758515268836786272236234692721573548145601) := rfl
  have hBridge3 : q11EdgeS000G011082P07LogY = N3.frac (-196876236191) (2002147019361) := rfl
  have hInt4 : (2002147019361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2002147019361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4008592687136136508848321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-196876236191 : Int) * (-196876236191 : Int) * (4008592687136136508848321 : Int) = (38760252376734418188481 : Int) * 2002147019361 * 2002147019361 := rfl
  have hBridge8 : (q11EdgeS000G011082P07LogY * q11EdgeS000G011082P07LogY) = N3.frac (38760252376734418188481) (4008592687136136508848321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P07LogY ^ 2) = (q11EdgeS000G011082P07LogY * q11EdgeS000G011082P07LogY) := pow_two q11EdgeS000G011082P07LogY
  have hBridge10 : (q11EdgeS000G011082P07LogY ^ 2) = N3.frac (38760252376734418188481) (4008592687136136508848321) := hBridge9.trans hBridge8
  have hInt11 : (1035045995087120243053154607769204352435234159381547409251065512026538249315535667758515268836786272236234692721573548145601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4008592687136136508848321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4149077806755775682461135072247654609373354612925776667550346939720092409981837100082561358792677436640854262078861561614381469693856989637732385921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (87484876058712014534689975771829258635864642324917194708001360533175772343048980291429592460097153693120437566401 : Int) * (38760252376734418188481 : Int) * (4149077806755775682461135072247654609373354612925776667550346939720092409981837100082561358792677436640854262078861561614381469693856989637732385921 : Int) = (3390935875183008361062487752546064610046387645407746796017449047163037575744157644451401126586078379368909262929819768768450282570826881 : Int) * 1035045995087120243053154607769204352435234159381547409251065512026538249315535667758515268836786272236234692721573548145601 * 4008592687136136508848321 := rfl
  have hBridge15 : (q11EdgeS000G011082P07LogP5 * (q11EdgeS000G011082P07LogY ^ 2)) = N3.frac (3390935875183008361062487752546064610046387645407746796017449047163037575744157644451401126586078379368909262929819768768450282570826881) (4149077806755775682461135072247654609373354612925776667550346939720092409981837100082561358792677436640854262078861561614381469693856989637732385921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4149077806755775682461135072247654609373354612925776667550346939720092409981837100082561358792677436640854262078861561614381469693856989637732385921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4149077806755775682461135072247654609373354612925776667550346939720092409981837100082561358792677436640854262078861561614381469693856989637732385921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3390935875183008361062487752546064610046387645407746796017449047163037575744157644451401126586078379368909262929819768768450282570826881 : Int) * 4149077806755775682461135072247654609373354612925776667550346939720092409981837100082561358792677436640854262078861561614381469693856989637732385921 = (3390935875183008361062487752546064610046387645407746796017449047163037575744157644451401126586078379368909262929819768768450282570826881 : Int) * 4149077806755775682461135072247654609373354612925776667550346939720092409981837100082561358792677436640854262078861561614381469693856989637732385921 := rfl
  have hBridge19 : (q11EdgeS000G011082P07LogP5 * (q11EdgeS000G011082P07LogY ^ 2)) = q11EdgeS000G011082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P07LogY ^ 2) 5 q11EdgeS000G011082P07LogP5 q11EdgeS000G011082P07LogP6 q11EdgeS000G011082P07LogP5_exact hBridge19
def q11EdgeS000G011082P07LogPositive : QI := ⟨((545186785007 : Rat) / 1099511627776), ((545186785009 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G011082P07LogPositive_exact : logPos q11EdgeS000G011082P07LogArgument q11EdgeS000G011082P07LogK = q11EdgeS000G011082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G011082P07LogArgument q11EdgeS000G011082P07LogK q11EdgeS000G011082P07LogDown q11EdgeS000G011082P07LogUp q11EdgeS000G011082P07LogY q11EdgeS000G011082P07LogH0 q11EdgeS000G011082P07LogP6 q11EdgeS000G011082P07LogPositive
    q11EdgeS000G011082P07LogDown_exact q11EdgeS000G011082P07LogUp_exact q11EdgeS000G011082P07LogY_exact q11EdgeS000G011082P07LogH0_exact q11EdgeS000G011082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P07LogDown = N3.frac (902635391585) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G011082P07LogUp = N3.frac (451317695793) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G011082P07LogY = N3.frac (-196876236191) (2002147019361) := rfl
  have hBridge7 : q11EdgeS000G011082P07LogH0 = N3.frac (399784592151912106757204394907222123791947208432676302275530551340682119555269057092572760285252517266893257100327552909975052) (398492708108541293575464523991143675687565151361895752561660222130217225986481232087028378502162714810950356697805816036056385) := rfl
  have hBridge8 : q11EdgeS000G011082P07LogP6 = N3.frac (3390935875183008361062487752546064610046387645407746796017449047163037575744157644451401126586078379368909262929819768768450282570826881) (4149077806755775682461135072247654609373354612925776667550346939720092409981837100082561358792677436640854262078861561614381469693856989637732385921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (902635391585 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 902635391584 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G011082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2002147019361 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2002147019360 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-196876236191 : Int) * 1 < (0 : Int) * 2002147019361 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196876236190 rfl
  have hBridge16 : q11EdgeS000G011082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G011082P07LogY) = N3.frac (196876236191) (2002147019361) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-196876236191) (2002147019361))
  have hInt18 : (2002147019361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (398492708108541293575464523991143675687565151361895752561660222130217225986481232087028378502162714810950356697805816036056385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (797840987776608946997703555229864985839364210090714390821733994103651589020291151703610741369926009150972145266251677185360587332682669985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-196876236191 : Int) * (399784592151912106757204394907222123791947208432676302275530551340682119555269057092572760285252517266893257100327552909975052 : Int) * (797840987776608946997703555229864985839364210090714390821733994103651589020291151703610741369926009150972145266251677185360587332682669985 : Int) = (-78708085790022452882203779542617500375364039151194686609045863585584584676613650762711218505772199123514182669669375090169297697469506932 : Int) * 2002147019361 * 398492708108541293575464523991143675687565151361895752561660222130217225986481232087028378502162714810950356697805816036056385 := rfl
  have hBridge22 : (q11EdgeS000G011082P07LogY * q11EdgeS000G011082P07LogH0) = N3.frac (-78708085790022452882203779542617500375364039151194686609045863585584584676613650762711218505772199123514182669669375090169297697469506932) (797840987776608946997703555229864985839364210090714390821733994103651589020291151703610741369926009150972145266251677185360587332682669985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (797840987776608946997703555229864985839364210090714390821733994103651589020291151703610741369926009150972145266251677185360587332682669985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (797840987776608946997703555229864985839364210090714390821733994103651589020291151703610741369926009150972145266251677185360587332682669985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-78708085790022452882203779542617500375364039151194686609045863585584584676613650762711218505772199123514182669669375090169297697469506932 : Int) * (797840987776608946997703555229864985839364210090714390821733994103651589020291151703610741369926009150972145266251677185360587332682669985 : Int) = (-157416171580044905764407559085235000750728078302389373218091727171169169353227301525422437011544398247028365339338750180338595394939013864 : Int) * 1 * 797840987776608946997703555229864985839364210090714390821733994103651589020291151703610741369926009150972145266251677185360587332682669985 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G011082P07LogY * q11EdgeS000G011082P07LogH0)) = N3.frac (-157416171580044905764407559085235000750728078302389373218091727171169169353227301525422437011544398247028365339338750180338595394939013864) (797840987776608946997703555229864985839364210090714390821733994103651589020291151703610741369926009150972145266251677185360587332682669985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2002147019361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4149077806755775682461135072247654609373354612925776667550346939720092409981837100082561358792677436640854262078861561614381469693856989637732385921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8307063763892951431911087189625461066979874710283023638461886534762030958288614354077348071521153219323204289061985807110387710819186324974982159650709110816481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (196876236191 : Int) * (3390935875183008361062487752546064610046387645407746796017449047163037575744157644451401126586078379368909262929819768768450282570826881 : Int) * (8307063763892951431911087189625461066979874710283023638461886534762030958288614354077348071521153219323204289061985807110387710819186324974982159650709110816481 : Int) = (667594692271065249442466146480303777775038925543639914713854796766578084247214832997352248818644256509071881570618917453118423020454803709927850271 : Int) * 2002147019361 * 4149077806755775682461135072247654609373354612925776667550346939720092409981837100082561358792677436640854262078861561614381469693856989637732385921 := rfl
  have hBridge32 : ((-q11EdgeS000G011082P07LogY) * q11EdgeS000G011082P07LogP6) = N3.frac (667594692271065249442466146480303777775038925543639914713854796766578084247214832997352248818644256509071881570618917453118423020454803709927850271) (8307063763892951431911087189625461066979874710283023638461886534762030958288614354077348071521153219323204289061985807110387710819186324974982159650709110816481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2002147019361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2002147019361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4008592687136136508848321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-196876236191 : Int) * (-196876236191 : Int) * (4008592687136136508848321 : Int) = (38760252376734418188481 : Int) * 2002147019361 * 2002147019361 := rfl
  have hBridge37 : (q11EdgeS000G011082P07LogY * q11EdgeS000G011082P07LogY) = N3.frac (38760252376734418188481) (4008592687136136508848321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G011082P07LogY ^ 2) = (q11EdgeS000G011082P07LogY * q11EdgeS000G011082P07LogY) := pow_two q11EdgeS000G011082P07LogY
  have hBridge39 : (q11EdgeS000G011082P07LogY ^ 2) = N3.frac (38760252376734418188481) (4008592687136136508848321) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4008592687136136508848321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4008592687136136508848321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4008592687136136508848321 - (38760252376734418188481 : Int) * 1) * (4008592687136136508848321 : Int) = (3969832434759402090659840 : Int) * 1 * 4008592687136136508848321 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G011082P07LogY ^ 2)) = N3.frac (3969832434759402090659840) (4008592687136136508848321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8307063763892951431911087189625461066979874710283023638461886534762030958288614354077348071521153219323204289061985807110387710819186324974982159650709110816481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4008592687136136508848321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8226740340405355476513608264690652724298736025205235762558455065668569953544321428985433489642846323092446262308220322655830857224999650997990567088276887306240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3969832434759402090659840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (667594692271065249442466146480303777775038925543639914713854796766578084247214832997352248818644256509071881570618917453118423020454803709927850271 : Int) * 4008592687136136508848321 * (8226740340405355476513608264690652724298736025205235762558455065668569953544321428985433489642846323092446262308220322655830857224999650997990567088276887306240 : Int) = (667594692271065249442466146480303777775038925543639914713854796766578084247214832997352248818644256509071881570618917453118423020454803709927850271 : Int) * 8307063763892951431911087189625461066979874710283023638461886534762030958288614354077348071521153219323204289061985807110387710819186324974982159650709110816481 * (3969832434759402090659840 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G011082P07LogY) * q11EdgeS000G011082P07LogP6) / ((1 : Rat) - (q11EdgeS000G011082P07LogY ^ 2))) = N3.frac (667594692271065249442466146480303777775038925543639914713854796766578084247214832997352248818644256509071881570618917453118423020454803709927850271) (8226740340405355476513608264690652724298736025205235762558455065668569953544321428985433489642846323092446262308220322655830857224999650997990567088276887306240) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8226740340405355476513608264690652724298736025205235762558455065668569953544321428985433489642846323092446262308220322655830857224999650997990567088276887306240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4113370170202677738256804132345326362149368012602617881279227532834284976772160714492716744821423161546223131154110161327915428612499825498995283544138443653120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (667594692271065249442466146480303777775038925543639914713854796766578084247214832997352248818644256509071881570618917453118423020454803709927850271 : Int) * (4113370170202677738256804132345326362149368012602617881279227532834284976772160714492716744821423161546223131154110161327915428612499825498995283544138443653120 : Int) = (667594692271065249442466146480303777775038925543639914713854796766578084247214832997352248818644256509071881570618917453118423020454803709927850271 : Int) * 1 * 8226740340405355476513608264690652724298736025205235762558455065668569953544321428985433489642846323092446262308220322655830857224999650997990567088276887306240 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G011082P07LogY) * q11EdgeS000G011082P07LogP6) / ((1 : Rat) - (q11EdgeS000G011082P07LogY ^ 2)))) = N3.frac (667594692271065249442466146480303777775038925543639914713854796766578084247214832997352248818644256509071881570618917453118423020454803709927850271) (4113370170202677738256804132345326362149368012602617881279227532834284976772160714492716744821423161546223131154110161327915428612499825498995283544138443653120) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G011082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G011082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G011082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G011082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((451317695793 : Int) * 1099511627776 - (902635391585 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G011082P07LogUp - q11EdgeS000G011082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (902635391585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (902635391585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (902635391585 : Int) = (1 : Int) * 1099511627776 * (902635391585 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G011082P07LogUp - q11EdgeS000G011082P07LogDown) / q11EdgeS000G011082P07LogDown) = N3.frac (1) (902635391585) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (797840987776608946997703555229864985839364210090714390821733994103651589020291151703610741369926009150972145266251677185360587332682669985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4113370170202677738256804132345326362149368012602617881279227532834284976772160714492716744821423161546223131154110161327915428612499825498995283544138443653120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (316729503105606185845773918190590129885501336970401576858500520028239943211456375015939189351249583439059181098866482422249488003162486563422636832898660161290240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-157416171580044905764407559085235000750728078302389373218091727171169169353227301525422437011544398247028365339338750180338595394939013864 : Int) * 4113370170202677738256804132345326362149368012602617881279227532834284976772160714492716744821423161546223131154110161327915428612499825498995283544138443653120 - (667594692271065249442466146480303777775038925543639914713854796766578084247214832997352248818644256509071881570618917453118423020454803709927850271 : Int) * 797840987776608946997703555229864985839364210090714390821733994103651589020291151703610741369926009150972145266251677185360587332682669985) * (316729503105606185845773918190590129885501336970401576858500520028239943211456375015939189351249583439059181098866482422249488003162486563422636832898660161290240 : Int) = (-62491582369462751179462160148012895402575713976625970805065865404817359384251210950181904715065843526165121591390350459503748435771712504458429651111377911273043 : Int) * 797840987776608946997703555229864985839364210090714390821733994103651589020291151703610741369926009150972145266251677185360587332682669985 * 4113370170202677738256804132345326362149368012602617881279227532834284976772160714492716744821423161546223131154110161327915428612499825498995283544138443653120 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G011082P07LogY * q11EdgeS000G011082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G011082P07LogY) * q11EdgeS000G011082P07LogP6) / ((1 : Rat) - (q11EdgeS000G011082P07LogY ^ 2))))) = N3.frac (-62491582369462751179462160148012895402575713976625970805065865404817359384251210950181904715065843526165121591390350459503748435771712504458429651111377911273043) (316729503105606185845773918190590129885501336970401576858500520028239943211456375015939189351249583439059181098866482422249488003162486563422636832898660161290240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G011082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (316729503105606185845773918190590129885501336970401576858500520028239943211456375015939189351249583439059181098866482422249488003162486563422636832898660161290240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (30205679235993021568848983592089665401983388611831815420007755282234186478753697873681944785237272590547483549009941332077931213680504471151603396692148224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-62491582369462751179462160148012895402575713976625970805065865404817359384251210950181904715065843526165121591390350459503748435771712504458429651111377911273043 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 316729503105606185845773918190590129885501336970401576858500520028239943211456375015939189351249583439059181098866482422249488003162486563422636832898660161290240) * (30205679235993021568848983592089665401983388611831815420007755282234186478753697873681944785237272590547483549009941332077931213680504471151603396692148224000000000000000000000 : Int) = (14977319689592420420461012298975604832310838288040246064569065228087278187751592604121804046891793479817872155644855990579365157886607870470667861085820482372578926710280853533 : Int) * 316729503105606185845773918190590129885501336970401576858500520028239943211456375015939189351249583439059181098866482422249488003162486563422636832898660161290240 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G011082P07LogY * q11EdgeS000G011082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G011082P07LogY) * q11EdgeS000G011082P07LogP6) / ((1 : Rat) - (q11EdgeS000G011082P07LogY ^ 2))))) + ((q11EdgeS000G011082P07LogK : Rat) * L2.lo)) = N3.frac (14977319689592420420461012298975604832310838288040246064569065228087278187751592604121804046891793479817872155644855990579365157886607870470667861085820482372578926710280853533) (30205679235993021568848983592089665401983388611831815420007755282234186478753697873681944785237272590547483549009941332077931213680504471151603396692148224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (797840987776608946997703555229864985839364210090714390821733994103651589020291151703610741369926009150972145266251677185360587332682669985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4113370170202677738256804132345326362149368012602617881279227532834284976772160714492716744821423161546223131154110161327915428612499825498995283544138443653120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (105576501035202061948591306063530043295167112323467192286166840009413314403818791671979729783749861146353060366288827474083162667720828854474212277632886720430080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-157416171580044905764407559085235000750728078302389373218091727171169169353227301525422437011544398247028365339338750180338595394939013864 : Int) * 4113370170202677738256804132345326362149368012602617881279227532834284976772160714492716744821423161546223131154110161327915428612499825498995283544138443653120 + (667594692271065249442466146480303777775038925543639914713854796766578084247214832997352248818644256509071881570618917453118423020454803709927850271 : Int) * 797840987776608946997703555229864985839364210090714390821733994103651589020291151703610741369926009150972145266251677185360587332682669985) * (105576501035202061948591306063530043295167112323467192286166840009413314403818791671979729783749861146353060366288827474083162667720828854474212277632886720430080 : Int) = (-20830527456453313865617472033199585205339249064949538270177381619317141915183052641735944543594750426615683458629317796580624374161310755771093203780016340777103 : Int) * 797840987776608946997703555229864985839364210090714390821733994103651589020291151703610741369926009150972145266251677185360587332682669985 * 4113370170202677738256804132345326362149368012602617881279227532834284976772160714492716744821423161546223131154110161327915428612499825498995283544138443653120 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G011082P07LogY * q11EdgeS000G011082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G011082P07LogY) * q11EdgeS000G011082P07LogP6) / ((1 : Rat) - (q11EdgeS000G011082P07LogY ^ 2))))) = N3.frac (-20830527456453313865617472033199585205339249064949538270177381619317141915183052641735944543594750426615683458629317796580624374161310755771093203780016340777103) (105576501035202061948591306063530043295167112323467192286166840009413314403818791671979729783749861146353060366288827474083162667720828854474212277632886720430080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (105576501035202061948591306063530043295167112323467192286166840009413314403818791671979729783749861146353060366288827474083162667720828854474212277632886720430080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (902635391585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (21115300207040412389718261212706008659033422464693438457233368001882662880763758334395945956749972229270612073257765494816632533544165770894842455526577344086016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-20830527456453313865617472033199585205339249064949538270177381619317141915183052641735944543594750426615683458629317796580624374161310755771093203780016340777103 : Int) * 902635391585 + (1 : Int) * 105576501035202061948591306063530043295167112323467192286166840009413314403818791671979729783749861146353060366288827474083162667720828854474212277632886720430080) * (21115300207040412389718261212706008659033422464693438457233368001882662880763758334395945956749972229270612073257765494816632533544165770894842455526577344086016 : Int) = (-4166105491267269827972116512710027698557324715165135746507642781877425370287389729821608394230867770610061345312683163178137378445591060448734018662134650355331 : Int) * 105576501035202061948591306063530043295167112323467192286166840009413314403818791671979729783749861146353060366288827474083162667720828854474212277632886720430080 * 902635391585 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G011082P07LogY * q11EdgeS000G011082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G011082P07LogY) * q11EdgeS000G011082P07LogP6) / ((1 : Rat) - (q11EdgeS000G011082P07LogY ^ 2))))) + ((q11EdgeS000G011082P07LogUp - q11EdgeS000G011082P07LogDown) / q11EdgeS000G011082P07LogDown)) = N3.frac (-4166105491267269827972116512710027698557324715165135746507642781877425370287389729821608394230867770610061345312683163178137378445591060448734018662134650355331) (21115300207040412389718261212706008659033422464693438457233368001882662880763758334395945956749972229270612073257765494816632533544165770894842455526577344086016) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G011082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (21115300207040412389718261212706008659033422464693438457233368001882662880763758334395945956749972229270612073257765494816632533544165770894842455526577344086016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (10068559745331007189616327864029888467327796203943938473335918427411395492917899291227314928412424196849161183003313777359310404560168157050534465564049408000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4166105491267269827972116512710027698557324715165135746507642781877425370287389729821608394230867770610061345312683163178137378445591060448734018662134650355331 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 21115300207040412389718261212706008659033422464693438457233368001882662880763758334395945956749972229270612073257765494816632533544165770894842455526577344086016) * (10068559745331007189616327864029888467327796203943938473335918427411395492917899291227314928412424196849161183003313777359310404560168157050534465564049408000000000000000000000 : Int) = (4992439896545229660932235917554681276846355211084379047118900503148868514277045096953146195333810670883343751774659403071347266456215871938583980885879949688898526616875115169 : Int) * 21115300207040412389718261212706008659033422464693438457233368001882662880763758334395945956749972229270612073257765494816632533544165770894842455526577344086016 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G011082P07LogY * q11EdgeS000G011082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G011082P07LogY) * q11EdgeS000G011082P07LogP6) / ((1 : Rat) - (q11EdgeS000G011082P07LogY ^ 2))))) + ((q11EdgeS000G011082P07LogUp - q11EdgeS000G011082P07LogDown) / q11EdgeS000G011082P07LogDown)) + ((q11EdgeS000G011082P07LogK : Rat) * L2.hi)) = N3.frac (4992439896545229660932235917554681276846355211084379047118900503148868514277045096953146195333810670883343751774659403071347266456215871938583980885879949688898526616875115169) (10068559745331007189616327864029888467327796203943938473335918427411395492917899291227314928412424196849161183003313777359310404560168157050534465564049408000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (30205679235993021568848983592089665401983388611831815420007755282234186478753697873681944785237272590547483549009941332077931213680504471151603396692148224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (545186785007 : Int) * 30205679235993021568848983592089665401983388611831815420007755282234186478753697873681944785237272590547483549009941332077931213680504471151603396692148224000000000000000000000 ≤ (14977319689592420420461012298975604832310838288040246064569065228087278187751592604121804046891793479817872155644855990579365157886607870470667861085820482372578926710280853533 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1565756284445303120364249110537407186151973623635423580885924794254273729096059444902363024707163810789404445768428902435695391185548468585576643130892646255906022195470532608 rfl
  have hInt115 : (14977319689592420420461012298975604832310838288040246064569065228087278187751592604121804046891793479817872155644855990579365157886607870470667861085820482372578926710280853533 : Int) * 1099511627776 < ((545186785007 : Int)+1) * 30205679235993021568848983592089665401983388611831815420007755282234186478753697873681944785237272590547483549009941332077931213680504471151603396692148224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28639922951547718448484734481552258215831414988196391839121830487979912749657638428779581760530108779758079103241512429642235822494956002566026753561255577744093977804529467391 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G011082P07LogY * q11EdgeS000G011082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G011082P07LogY) * q11EdgeS000G011082P07LogP6) / ((1 : Rat) - (q11EdgeS000G011082P07LogY ^ 2))))) + ((q11EdgeS000G011082P07LogK : Rat) * L2.lo))) = N3.frac (545186785007) 1099511627776 := root129_rdn_cert (545186785007 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (10068559745331007189616327864029888467327796203943938473335918427411395492917899291227314928412424196849161183003313777359310404560168157050534465564049408000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((545186785009 : Int)-1) * 10068559745331007189616327864029888467327796203943938473335918427411395492917899291227314928412424196849161183003313777359310404560168157050534465564049408000000000000000000000 < (4992439896545229660932235917554681276846355211084379047118900503148868514277045096953146195333810670883343751774659403071347266456215871938583980885879949688898526616875115169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6311454817900038128497883870948256690063178036520994983235905218657602900971786902486205068243187436348076930206787308560016550202320455350349923376128533008420189974659334143 rfl
  have hInt119 : (4992439896545229660932235917554681276846355211084379047118900503148868514277045096953146195333810670883343751774659403071347266456215871938583980885879949688898526616875115169 : Int) * 1099511627776 ≤ (545186785009 : Int) * 10068559745331007189616327864029888467327796203943938473335918427411395492917899291227314928412424196849161183003313777359310404560168157050534465564049408000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3757104927430969061118443993081631777264618167422943490100013208753792591946112388741109860169236760501084252796526468799293854357847701700184542187920874991579810025340665856 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G011082P07LogY * q11EdgeS000G011082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G011082P07LogY) * q11EdgeS000G011082P07LogP6) / ((1 : Rat) - (q11EdgeS000G011082P07LogY ^ 2))))) + ((q11EdgeS000G011082P07LogUp - q11EdgeS000G011082P07LogDown) / q11EdgeS000G011082P07LogDown)) + ((q11EdgeS000G011082P07LogK : Rat) * L2.hi))) = N3.frac (545186785009) 1099511627776 := root129_rup_cert (545186785009 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G011082P07LogPositive.lo = N3.frac (545186785007) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G011082P07LogPositive.hi = N3.frac (545186785009) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (545186785007 : Int) * 1099511627776 = (545186785007 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G011082P07LogY * q11EdgeS000G011082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G011082P07LogY) * q11EdgeS000G011082P07LogP6) / ((1 : Rat) - (q11EdgeS000G011082P07LogY ^ 2))))) + ((q11EdgeS000G011082P07LogK : Rat) * L2.lo))) = q11EdgeS000G011082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (545186785009 : Int) * 1099511627776 = (545186785009 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G011082P07LogY * q11EdgeS000G011082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G011082P07LogY) * q11EdgeS000G011082P07LogP6) / ((1 : Rat) - (q11EdgeS000G011082P07LogY ^ 2))))) + ((q11EdgeS000G011082P07LogUp - q11EdgeS000G011082P07LogDown) / q11EdgeS000G011082P07LogDown)) + ((q11EdgeS000G011082P07LogK : Rat) * L2.hi))) = q11EdgeS000G011082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G011082P07LogValue : QI := ⟨((545186785007 : Rat) / 1099511627776), ((545186785009 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G011082P07LogValue_exact : logI q11EdgeS000G011082P07LogArgument = q11EdgeS000G011082P07LogValue := by
  refine q11LogI082_exact q11EdgeS000G011082P07LogArgument q11EdgeS000G011082P07LogK q11EdgeS000G011082P07LogPositive q11EdgeS000G011082P07LogValue q11EdgeS000G011082P07LogK_exact q11EdgeS000G011082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P07LogArgument = N3.frac (40091301526489709211277076124909190139449) (24417861637137637569383074114133344140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24417861637137637569383074114133344140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24417861637137637569383074114133344140624 rfl
  have hInt7 : (0 : Int) * 24417861637137637569383074114133344140625 < (40091301526489709211277076124909190139449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40091301526489709211277076124909190139448 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G011082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G011082P07LogPositive.lo = N3.frac (545186785007) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G011082P07LogPositive.hi = N3.frac (545186785009) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G011082P07LogValue.lo = N3.frac (545186785007) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G011082P07LogValue.hi = N3.frac (545186785009) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (545186785007 : Int) * 1099511627776 = (545186785007 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G011082P07LogPositive.lo = q11EdgeS000G011082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (545186785009 : Int) * 1099511627776 = (545186785009 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G011082P07LogPositive.hi = q11EdgeS000G011082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G011082P07AtanMagnitude : Rat := ((200203247692096041643 : Rat) / 3156127378125000000)
def q11EdgeS000G011082P07AtanReduced : Rat := ((3156127378125000000 : Rat) / 200203247692096041643)
def q11EdgeS000G011082P07AtanRatio : Rat := ((3156127378125000000 : Rat) / 200203247692096041643)
def q11EdgeS000G011082P07AtanDown : Rat := ((4333344727 : Rat) / 274877906944)
def q11EdgeS000G011082P07AtanUp : Rat := ((17333378909 : Rat) / 1099511627776)
def q11EdgeS000G011082P07AtanIndex : Nat := 0
theorem q11EdgeS000G011082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G011082P07AtanArgument = q11EdgeS000G011082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS000G011082P07AtanArgument = N3.frac (200203247692096041643) (3156127378125000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3156127378125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3156127378124999999 rfl
  have hInt5 : (0 : Int) * 3156127378125000000 ≤ (200203247692096041643 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200203247692096041643 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G011082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G011082P07AtanMagnitude = N3.frac (200203247692096041643) (3156127378125000000) := rfl
  have hInt8 : (3156127378125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3156127378125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200203247692096041643 : Int) * 3156127378125000000 = (200203247692096041643 : Int) * 3156127378125000000 := rfl
  have hBridge11 : q11EdgeS000G011082P07AtanArgument = q11EdgeS000G011082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G011082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS000G011082P07AtanMagnitude = q11EdgeS000G011082P07AtanReduced := by
  have hBridge1 : q11EdgeS000G011082P07AtanMagnitude = N3.frac (200203247692096041643) (3156127378125000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3156127378125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3156127378124999999 rfl
  have hInt5 : (1 : Int) * 3156127378125000000 < (200203247692096041643 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197047120313971041642 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G011082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3156127378125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (200203247692096041643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200203247692096041643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3156127378125000000 * (200203247692096041643 : Int) = (3156127378125000000 : Int) * 1 * (200203247692096041643 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G011082P07AtanMagnitude) = N3.frac (3156127378125000000) (200203247692096041643) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G011082P07AtanReduced = N3.frac (3156127378125000000) (200203247692096041643) := rfl
  have hInt14 : (200203247692096041643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (200203247692096041643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3156127378125000000 : Int) * 200203247692096041643 = (3156127378125000000 : Int) * 200203247692096041643 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G011082P07AtanMagnitude) = q11EdgeS000G011082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G011082P07AtanIndex_exact : atIdx q11EdgeS000G011082P07AtanReduced = q11EdgeS000G011082P07AtanIndex := by
  have hBridge1 : q11EdgeS000G011082P07AtanReduced = N3.frac (3156127378125000000) (200203247692096041643) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (200203247692096041643 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200203247692096041642 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3156127378125000000 : Int) * 8 < (1 : Int) * 200203247692096041643 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 174954228667096041642 rfl
  have hBridge13 : q11EdgeS000G011082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G011082P07AtanIndex]
theorem q11EdgeS000G011082P07AtanRatio_exact : (q11EdgeS000G011082P07AtanReduced - (q11EdgeS000G011082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS000G011082P07AtanReduced * ((q11EdgeS000G011082P07AtanIndex : Rat) / 4)) = q11EdgeS000G011082P07AtanRatio := by
  have hBridge1 : q11EdgeS000G011082P07AtanReduced = N3.frac (3156127378125000000) (200203247692096041643) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G011082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G011082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G011082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G011082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (200203247692096041643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (200203247692096041643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3156127378125000000 : Int) * 1 - (0 : Int) * 200203247692096041643) * (200203247692096041643 : Int) = (3156127378125000000 : Int) * 200203247692096041643 * 1 := rfl
  have hBridge16 : (q11EdgeS000G011082P07AtanReduced - ((q11EdgeS000G011082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (3156127378125000000) (200203247692096041643) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (200203247692096041643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3156127378125000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 200203247692096041643 * 1 := rfl
  have hBridge22 : (q11EdgeS000G011082P07AtanReduced * ((q11EdgeS000G011082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G011082P07AtanReduced * ((q11EdgeS000G011082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (200203247692096041643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (200203247692096041643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3156127378125000000 : Int) * 1 * (200203247692096041643 : Int) = (3156127378125000000 : Int) * 200203247692096041643 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G011082P07AtanReduced - ((q11EdgeS000G011082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G011082P07AtanReduced * ((q11EdgeS000G011082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3156127378125000000) (200203247692096041643) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G011082P07AtanRatio = N3.frac (3156127378125000000) (200203247692096041643) := rfl
  have hInt35 : (200203247692096041643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (200203247692096041643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3156127378125000000 : Int) * 200203247692096041643 = (3156127378125000000 : Int) * 200203247692096041643 := rfl
  have hBridge38 : ((q11EdgeS000G011082P07AtanReduced - ((q11EdgeS000G011082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G011082P07AtanReduced * ((q11EdgeS000G011082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G011082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G011082P07AtanDown_exact : rdn q11EdgeS000G011082P07AtanRatio = q11EdgeS000G011082P07AtanDown := by
  have hBridge1 : q11EdgeS000G011082P07AtanRatio = N3.frac (3156127378125000000) (200203247692096041643) := rfl
  have hInt2 : 0 < (200203247692096041643 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (17333378908 : Int) * 200203247692096041643 ≤ (3156127378125000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 131340598274934134156 rfl
  have hInt4 : (3156127378125000000 : Int) * 1099511627776 < ((17333378908 : Int)+1) * 200203247692096041643 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68862649417161907486 rfl
  have hBridge5 : (rdn q11EdgeS000G011082P07AtanRatio) = N3.frac (17333378908) 1099511627776 := root129_rdn_cert (17333378908 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G011082P07AtanDown = N3.frac (4333344727) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17333378908 : Int) * 274877906944 = (4333344727 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G011082P07AtanRatio) = q11EdgeS000G011082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G011082P07AtanUp_exact : rup q11EdgeS000G011082P07AtanRatio = q11EdgeS000G011082P07AtanUp := by
  have hBridge1 : q11EdgeS000G011082P07AtanRatio = N3.frac (3156127378125000000) (200203247692096041643) := rfl
  have hInt2 : 0 < (200203247692096041643 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((17333378909 : Int)-1) * 200203247692096041643 < (3156127378125000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131340598274934134155 rfl
  have hInt4 : (3156127378125000000 : Int) * 1099511627776 ≤ (17333378909 : Int) * 200203247692096041643 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68862649417161907487 rfl
  have hBridge5 : (rup q11EdgeS000G011082P07AtanRatio) = N3.frac (17333378909) 1099511627776 := root129_rup_cert (17333378909 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G011082P07AtanUp = N3.frac (17333378909) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17333378909 : Int) * 1099511627776 = (17333378909 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G011082P07AtanRatio) = q11EdgeS000G011082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G011082P07AtanH0 : Rat := ((8532290189932464882904992464862004874321743430891932376574011129424481880868438903678217778175174909085744607432827093 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS000G011082P07AtanH1 : Rat := ((37638812532829513479414572900882778909290077462355036113039098734144332743909730001277820162043 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS000G011082P07AtanH2 : Rat := ((298878833552323728766152527880663405450931956490813431573631440188441653 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS000G011082P07AtanH3 : Rat := ((565080859675779957291602768158383002373237754399 : Rat) / (693 * 2 ^ 152))
def q11EdgeS000G011082P07AtanH4 : Rat := ((830967500096350389269735 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G011082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G011082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G011082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G011082P07AtanP1 : Rat := ((18777876523018704529 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G011082P07AtanP2 : Rat := ((352608646713737032200966095193405111841 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G011082P07AtanP3 : Rat := ((6621241628939279097220324105868401898222865015366178227889 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G011082P07AtanP4 : Rat := ((124332857737293013558302660571150281903795386987331557020853599076229718409281 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G011082P07AtanP5 : Rat := ((2334707050344938968411572293221039314971541378916340659024893385254500226421214307188611230333649 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G011082P07AtanP6 : Rat := ((43840840708798478102533183337330510540158258705553225772070534253979084411859505419974335124280397301249928417396321 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G011082P07AtanH6_exact : hsum (-q11EdgeS000G011082P07AtanDown ^ 2) 6 0 = q11EdgeS000G011082P07AtanH6 := by
  have hBridge1 : q11EdgeS000G011082P07AtanDown = N3.frac (4333344727) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4333344727 : Int) * (4333344727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (18777876523018704529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G011082P07AtanDown * q11EdgeS000G011082P07AtanDown) = N3.frac (18777876523018704529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P07AtanDown ^ 2) = (q11EdgeS000G011082P07AtanDown * q11EdgeS000G011082P07AtanDown) := pow_two q11EdgeS000G011082P07AtanDown
  have hBridge8 : (q11EdgeS000G011082P07AtanDown ^ 2) = N3.frac (18777876523018704529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P07AtanDown ^ 2)) = N3.frac (-18777876523018704529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18777876523018704529) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G011082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G011082P07AtanH5_exact : hsum (-q11EdgeS000G011082P07AtanDown ^ 2) 5 1 = q11EdgeS000G011082P07AtanH5 := by
  have hBridge1 : q11EdgeS000G011082P07AtanDown = N3.frac (4333344727) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4333344727 : Int) * (4333344727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (18777876523018704529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G011082P07AtanDown * q11EdgeS000G011082P07AtanDown) = N3.frac (18777876523018704529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P07AtanDown ^ 2) = (q11EdgeS000G011082P07AtanDown * q11EdgeS000G011082P07AtanDown) := pow_two q11EdgeS000G011082P07AtanDown
  have hBridge8 : (q11EdgeS000G011082P07AtanDown ^ 2) = N3.frac (18777876523018704529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P07AtanDown ^ 2)) = N3.frac (-18777876523018704529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18777876523018704529) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-18777876523018704529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G011082P07AtanDown ^ 2)) * q11EdgeS000G011082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G011082P07AtanDown ^ 2)) * q11EdgeS000G011082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G011082P07AtanDown ^ 2)) * q11EdgeS000G011082P07AtanH6)) = q11EdgeS000G011082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082P07AtanDown ^ 2) 5 0 q11EdgeS000G011082P07AtanH6 q11EdgeS000G011082P07AtanH5 q11EdgeS000G011082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6b08b75f085217e8 : q11EdgeS000G011082P07AtanH4 = N3.frac (830967500096350389269735) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G011082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P07AtanH4_exact : hsum (-q11EdgeS000G011082P07AtanDown ^ 2) 4 2 = q11EdgeS000G011082P07AtanH4 := by
  have hBridge1 : q11EdgeS000G011082P07AtanDown = N3.frac (4333344727) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4333344727 : Int) * (4333344727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (18777876523018704529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G011082P07AtanDown * q11EdgeS000G011082P07AtanDown) = N3.frac (18777876523018704529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P07AtanDown ^ 2) = (q11EdgeS000G011082P07AtanDown * q11EdgeS000G011082P07AtanDown) := pow_two q11EdgeS000G011082P07AtanDown
  have hBridge8 : (q11EdgeS000G011082P07AtanDown ^ 2) = N3.frac (18777876523018704529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P07AtanDown ^ 2)) = N3.frac (-18777876523018704529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18777876523018704529) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P07AtanH4 = N3.frac (830967500096350389269735) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6b08b75f085217e8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-18777876523018704529 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-18777876523018704529 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G011082P07AtanDown ^ 2)) * q11EdgeS000G011082P07AtanH5) = N3.frac (-18777876523018704529) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-18777876523018704529 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830967500096350389269735 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G011082P07AtanDown ^ 2)) * q11EdgeS000G011082P07AtanH5)) = N3.frac (830967500096350389269735) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830967500096350389269735 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830967500096350389269735 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G011082P07AtanDown ^ 2)) * q11EdgeS000G011082P07AtanH5)) = q11EdgeS000G011082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082P07AtanDown ^ 2) 4 1 q11EdgeS000G011082P07AtanH5 q11EdgeS000G011082P07AtanH4 q11EdgeS000G011082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_78744348fea3b72d : q11EdgeS000G011082P07AtanH3 = N3.frac (565080859675779957291602768158383002373237754399) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G011082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P07AtanH3_exact : hsum (-q11EdgeS000G011082P07AtanDown ^ 2) 3 3 = q11EdgeS000G011082P07AtanH3 := by
  have hBridge1 : q11EdgeS000G011082P07AtanDown = N3.frac (4333344727) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4333344727 : Int) * (4333344727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (18777876523018704529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G011082P07AtanDown * q11EdgeS000G011082P07AtanDown) = N3.frac (18777876523018704529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P07AtanDown ^ 2) = (q11EdgeS000G011082P07AtanDown * q11EdgeS000G011082P07AtanDown) := pow_two q11EdgeS000G011082P07AtanDown
  have hBridge8 : (q11EdgeS000G011082P07AtanDown ^ 2) = N3.frac (18777876523018704529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P07AtanDown ^ 2)) = N3.frac (-18777876523018704529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18777876523018704529) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P07AtanH3 = N3.frac (565080859675779957291602768158383002373237754399) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_78744348fea3b72d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082P07AtanH4 = N3.frac (830967500096350389269735) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6b08b75f085217e8
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-18777876523018704529 : Int) * (830967500096350389269735 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-15603805111450801068353677659581662047129815 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082P07AtanDown ^ 2)) * q11EdgeS000G011082P07AtanH4) = N3.frac (-15603805111450801068353677659581662047129815) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-15603805111450801068353677659581662047129815 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565080859675779957291602768158383002373237754399 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G011082P07AtanDown ^ 2)) * q11EdgeS000G011082P07AtanH4)) = N3.frac (565080859675779957291602768158383002373237754399) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565080859675779957291602768158383002373237754399 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565080859675779957291602768158383002373237754399 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G011082P07AtanDown ^ 2)) * q11EdgeS000G011082P07AtanH4)) = q11EdgeS000G011082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082P07AtanDown ^ 2) 3 2 q11EdgeS000G011082P07AtanH4 q11EdgeS000G011082P07AtanH3 q11EdgeS000G011082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a9b41e43c0335491 : q11EdgeS000G011082P07AtanH2 = N3.frac (298878833552323728766152527880663405450931956490813431573631440188441653) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G011082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P07AtanH2_exact : hsum (-q11EdgeS000G011082P07AtanDown ^ 2) 2 4 = q11EdgeS000G011082P07AtanH2 := by
  have hBridge1 : q11EdgeS000G011082P07AtanDown = N3.frac (4333344727) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4333344727 : Int) * (4333344727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (18777876523018704529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G011082P07AtanDown * q11EdgeS000G011082P07AtanDown) = N3.frac (18777876523018704529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P07AtanDown ^ 2) = (q11EdgeS000G011082P07AtanDown * q11EdgeS000G011082P07AtanDown) := pow_two q11EdgeS000G011082P07AtanDown
  have hBridge8 : (q11EdgeS000G011082P07AtanDown ^ 2) = N3.frac (18777876523018704529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P07AtanDown ^ 2)) = N3.frac (-18777876523018704529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18777876523018704529) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P07AtanH2 = N3.frac (298878833552323728766152527880663405450931956490813431573631440188441653) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a9b41e43c0335491
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082P07AtanH3 = N3.frac (565080859675779957291602768158383002373237754399) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_78744348fea3b72d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-18777876523018704529 : Int) * (565080859675779957291602768158383002373237754399 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-10611018608513055423067080842051891671340173263287219369078050973071 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082P07AtanDown ^ 2)) * q11EdgeS000G011082P07AtanH3) = N3.frac (-10611018608513055423067080842051891671340173263287219369078050973071) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-10611018608513055423067080842051891671340173263287219369078050973071 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298878833552323728766152527880663405450931956490813431573631440188441653 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G011082P07AtanDown ^ 2)) * q11EdgeS000G011082P07AtanH3)) = N3.frac (298878833552323728766152527880663405450931956490813431573631440188441653) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298878833552323728766152527880663405450931956490813431573631440188441653 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298878833552323728766152527880663405450931956490813431573631440188441653 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G011082P07AtanDown ^ 2)) * q11EdgeS000G011082P07AtanH3)) = q11EdgeS000G011082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082P07AtanDown ^ 2) 2 3 q11EdgeS000G011082P07AtanH3 q11EdgeS000G011082P07AtanH2 q11EdgeS000G011082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c2c4f5ae88f8f285 : q11EdgeS000G011082P07AtanH1 = N3.frac (37638812532829513479414572900882778909290077462355036113039098734144332743909730001277820162043) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G011082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P07AtanH1_exact : hsum (-q11EdgeS000G011082P07AtanDown ^ 2) 1 5 = q11EdgeS000G011082P07AtanH1 := by
  have hBridge1 : q11EdgeS000G011082P07AtanDown = N3.frac (4333344727) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4333344727 : Int) * (4333344727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (18777876523018704529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G011082P07AtanDown * q11EdgeS000G011082P07AtanDown) = N3.frac (18777876523018704529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P07AtanDown ^ 2) = (q11EdgeS000G011082P07AtanDown * q11EdgeS000G011082P07AtanDown) := pow_two q11EdgeS000G011082P07AtanDown
  have hBridge8 : (q11EdgeS000G011082P07AtanDown ^ 2) = N3.frac (18777876523018704529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P07AtanDown ^ 2)) = N3.frac (-18777876523018704529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18777876523018704529) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P07AtanH1 = N3.frac (37638812532829513479414572900882778909290077462355036113039098734144332743909730001277820162043) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c2c4f5ae88f8f285
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082P07AtanH2 = N3.frac (298878833552323728766152527880663405450931956490813431573631440188441653) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a9b41e43c0335491
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-18777876523018704529 : Int) * (298878833552323728766152527880663405450931956490813431573631440188441653 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-5612309831789394826303420922529506941058452591465798716776769924633675716732328991363346437 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082P07AtanDown ^ 2)) * q11EdgeS000G011082P07AtanH2) = N3.frac (-5612309831789394826303420922529506941058452591465798716776769924633675716732328991363346437) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-5612309831789394826303420922529506941058452591465798716776769924633675716732328991363346437 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37638812532829513479414572900882778909290077462355036113039098734144332743909730001277820162043 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G011082P07AtanDown ^ 2)) * q11EdgeS000G011082P07AtanH2)) = N3.frac (37638812532829513479414572900882778909290077462355036113039098734144332743909730001277820162043) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37638812532829513479414572900882778909290077462355036113039098734144332743909730001277820162043 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37638812532829513479414572900882778909290077462355036113039098734144332743909730001277820162043 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G011082P07AtanDown ^ 2)) * q11EdgeS000G011082P07AtanH2)) = q11EdgeS000G011082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082P07AtanDown ^ 2) 1 4 q11EdgeS000G011082P07AtanH2 q11EdgeS000G011082P07AtanH1 q11EdgeS000G011082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1c225b95a4ddd1aa : q11EdgeS000G011082P07AtanH0 = N3.frac (8532290189932464882904992464862004874321743430891932376574011129424481880868438903678217778175174909085744607432827093) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G011082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P07AtanH0_exact : hsum (-q11EdgeS000G011082P07AtanDown ^ 2) 0 6 = q11EdgeS000G011082P07AtanH0 := by
  have hBridge1 : q11EdgeS000G011082P07AtanDown = N3.frac (4333344727) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4333344727 : Int) * (4333344727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (18777876523018704529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G011082P07AtanDown * q11EdgeS000G011082P07AtanDown) = N3.frac (18777876523018704529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P07AtanDown ^ 2) = (q11EdgeS000G011082P07AtanDown * q11EdgeS000G011082P07AtanDown) := pow_two q11EdgeS000G011082P07AtanDown
  have hBridge8 : (q11EdgeS000G011082P07AtanDown ^ 2) = N3.frac (18777876523018704529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P07AtanDown ^ 2)) = N3.frac (-18777876523018704529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18777876523018704529) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P07AtanH0 = N3.frac (8532290189932464882904992464862004874321743430891932376574011129424481880868438903678217778175174909085744607432827093) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1c225b95a4ddd1aa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082P07AtanH1 = N3.frac (37638812532829513479414572900882778909290077462355036113039098734144332743909730001277820162043) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c2c4f5ae88f8f285
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-18777876523018704529 : Int) * (37638812532829513479414572900882778909290077462355036113039098734144332743909730001277820162043 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-706776974214521504187156825346490340837604868240917453541160932482240271425769356184257648339634376440766717992747 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082P07AtanDown ^ 2)) * q11EdgeS000G011082P07AtanH1) = N3.frac (-706776974214521504187156825346490340837604868240917453541160932482240271425769356184257648339634376440766717992747) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-706776974214521504187156825346490340837604868240917453541160932482240271425769356184257648339634376440766717992747 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8532290189932464882904992464862004874321743430891932376574011129424481880868438903678217778175174909085744607432827093 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G011082P07AtanDown ^ 2)) * q11EdgeS000G011082P07AtanH1)) = N3.frac (8532290189932464882904992464862004874321743430891932376574011129424481880868438903678217778175174909085744607432827093) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8532290189932464882904992464862004874321743430891932376574011129424481880868438903678217778175174909085744607432827093 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8532290189932464882904992464862004874321743430891932376574011129424481880868438903678217778175174909085744607432827093 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G011082P07AtanDown ^ 2)) * q11EdgeS000G011082P07AtanH1)) = q11EdgeS000G011082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082P07AtanDown ^ 2) 0 5 q11EdgeS000G011082P07AtanH1 q11EdgeS000G011082P07AtanH0 q11EdgeS000G011082P07AtanH1_exact hBridge33
theorem q11EdgeS000G011082P07AtanP0_exact : (q11EdgeS000G011082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G011082P07AtanP0 := by
  have hBridge1 : q11EdgeS000G011082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G011082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_939dab49f1d29df4 : q11EdgeS000G011082P07AtanP1 = N3.frac (18777876523018704529) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G011082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P07AtanP1_exact : (q11EdgeS000G011082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G011082P07AtanP1 := by
  have hBridge1 : q11EdgeS000G011082P07AtanP1 = N3.frac (18777876523018704529) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_939dab49f1d29df4
  have hBridge2 : q11EdgeS000G011082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G011082P07AtanDown = N3.frac (4333344727) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4333344727 : Int) * (4333344727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (18777876523018704529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G011082P07AtanDown * q11EdgeS000G011082P07AtanDown) = N3.frac (18777876523018704529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P07AtanDown ^ 2) = (q11EdgeS000G011082P07AtanDown * q11EdgeS000G011082P07AtanDown) := pow_two q11EdgeS000G011082P07AtanDown
  have hBridge10 : (q11EdgeS000G011082P07AtanDown ^ 2) = N3.frac (18777876523018704529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (18777876523018704529 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (18777876523018704529 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P07AtanP0 * (q11EdgeS000G011082P07AtanDown ^ 2)) = N3.frac (18777876523018704529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18777876523018704529 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (18777876523018704529 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082P07AtanP0 * (q11EdgeS000G011082P07AtanDown ^ 2)) = q11EdgeS000G011082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P07AtanDown ^ 2) 0 q11EdgeS000G011082P07AtanP0 q11EdgeS000G011082P07AtanP1 q11EdgeS000G011082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6cf4a1863201b215 : q11EdgeS000G011082P07AtanP2 = N3.frac (352608646713737032200966095193405111841) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G011082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P07AtanP2_exact : (q11EdgeS000G011082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G011082P07AtanP2 := by
  have hBridge1 : q11EdgeS000G011082P07AtanP2 = N3.frac (352608646713737032200966095193405111841) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6cf4a1863201b215
  have hBridge2 : q11EdgeS000G011082P07AtanP1 = N3.frac (18777876523018704529) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_939dab49f1d29df4
  have hBridge3 : q11EdgeS000G011082P07AtanDown = N3.frac (4333344727) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4333344727 : Int) * (4333344727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (18777876523018704529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G011082P07AtanDown * q11EdgeS000G011082P07AtanDown) = N3.frac (18777876523018704529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P07AtanDown ^ 2) = (q11EdgeS000G011082P07AtanDown * q11EdgeS000G011082P07AtanDown) := pow_two q11EdgeS000G011082P07AtanDown
  have hBridge10 : (q11EdgeS000G011082P07AtanDown ^ 2) = N3.frac (18777876523018704529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18777876523018704529 : Int) * (18777876523018704529 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (352608646713737032200966095193405111841 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P07AtanP1 * (q11EdgeS000G011082P07AtanDown ^ 2)) = N3.frac (352608646713737032200966095193405111841) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (352608646713737032200966095193405111841 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (352608646713737032200966095193405111841 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082P07AtanP1 * (q11EdgeS000G011082P07AtanDown ^ 2)) = q11EdgeS000G011082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P07AtanDown ^ 2) 1 q11EdgeS000G011082P07AtanP1 q11EdgeS000G011082P07AtanP2 q11EdgeS000G011082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1e56e0a7602496b3 : q11EdgeS000G011082P07AtanP3 = N3.frac (6621241628939279097220324105868401898222865015366178227889) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G011082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P07AtanP3_exact : (q11EdgeS000G011082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G011082P07AtanP3 := by
  have hBridge1 : q11EdgeS000G011082P07AtanP3 = N3.frac (6621241628939279097220324105868401898222865015366178227889) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_1e56e0a7602496b3
  have hBridge2 : q11EdgeS000G011082P07AtanP2 = N3.frac (352608646713737032200966095193405111841) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6cf4a1863201b215
  have hBridge3 : q11EdgeS000G011082P07AtanDown = N3.frac (4333344727) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4333344727 : Int) * (4333344727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (18777876523018704529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G011082P07AtanDown * q11EdgeS000G011082P07AtanDown) = N3.frac (18777876523018704529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P07AtanDown ^ 2) = (q11EdgeS000G011082P07AtanDown * q11EdgeS000G011082P07AtanDown) := pow_two q11EdgeS000G011082P07AtanDown
  have hBridge10 : (q11EdgeS000G011082P07AtanDown ^ 2) = N3.frac (18777876523018704529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (352608646713737032200966095193405111841 : Int) * (18777876523018704529 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (6621241628939279097220324105868401898222865015366178227889 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P07AtanP2 * (q11EdgeS000G011082P07AtanDown ^ 2)) = N3.frac (6621241628939279097220324105868401898222865015366178227889) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6621241628939279097220324105868401898222865015366178227889 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (6621241628939279097220324105868401898222865015366178227889 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082P07AtanP2 * (q11EdgeS000G011082P07AtanDown ^ 2)) = q11EdgeS000G011082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P07AtanDown ^ 2) 2 q11EdgeS000G011082P07AtanP2 q11EdgeS000G011082P07AtanP3 q11EdgeS000G011082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a7359e4470ba32e9 : q11EdgeS000G011082P07AtanP4 = N3.frac (124332857737293013558302660571150281903795386987331557020853599076229718409281) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G011082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P07AtanP4_exact : (q11EdgeS000G011082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G011082P07AtanP4 := by
  have hBridge1 : q11EdgeS000G011082P07AtanP4 = N3.frac (124332857737293013558302660571150281903795386987331557020853599076229718409281) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a7359e4470ba32e9
  have hBridge2 : q11EdgeS000G011082P07AtanP3 = N3.frac (6621241628939279097220324105868401898222865015366178227889) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_1e56e0a7602496b3
  have hBridge3 : q11EdgeS000G011082P07AtanDown = N3.frac (4333344727) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4333344727 : Int) * (4333344727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (18777876523018704529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G011082P07AtanDown * q11EdgeS000G011082P07AtanDown) = N3.frac (18777876523018704529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P07AtanDown ^ 2) = (q11EdgeS000G011082P07AtanDown * q11EdgeS000G011082P07AtanDown) := pow_two q11EdgeS000G011082P07AtanDown
  have hBridge10 : (q11EdgeS000G011082P07AtanDown ^ 2) = N3.frac (18777876523018704529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6621241628939279097220324105868401898222865015366178227889 : Int) * (18777876523018704529 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (124332857737293013558302660571150281903795386987331557020853599076229718409281 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P07AtanP3 * (q11EdgeS000G011082P07AtanDown ^ 2)) = N3.frac (124332857737293013558302660571150281903795386987331557020853599076229718409281) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (124332857737293013558302660571150281903795386987331557020853599076229718409281 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (124332857737293013558302660571150281903795386987331557020853599076229718409281 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082P07AtanP3 * (q11EdgeS000G011082P07AtanDown ^ 2)) = q11EdgeS000G011082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P07AtanDown ^ 2) 3 q11EdgeS000G011082P07AtanP3 q11EdgeS000G011082P07AtanP4 q11EdgeS000G011082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_88879b184666fb89 : q11EdgeS000G011082P07AtanP5 = N3.frac (2334707050344938968411572293221039314971541378916340659024893385254500226421214307188611230333649) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G011082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P07AtanP5_exact : (q11EdgeS000G011082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G011082P07AtanP5 := by
  have hBridge1 : q11EdgeS000G011082P07AtanP5 = N3.frac (2334707050344938968411572293221039314971541378916340659024893385254500226421214307188611230333649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_88879b184666fb89
  have hBridge2 : q11EdgeS000G011082P07AtanP4 = N3.frac (124332857737293013558302660571150281903795386987331557020853599076229718409281) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a7359e4470ba32e9
  have hBridge3 : q11EdgeS000G011082P07AtanDown = N3.frac (4333344727) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4333344727 : Int) * (4333344727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (18777876523018704529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G011082P07AtanDown * q11EdgeS000G011082P07AtanDown) = N3.frac (18777876523018704529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P07AtanDown ^ 2) = (q11EdgeS000G011082P07AtanDown * q11EdgeS000G011082P07AtanDown) := pow_two q11EdgeS000G011082P07AtanDown
  have hBridge10 : (q11EdgeS000G011082P07AtanDown ^ 2) = N3.frac (18777876523018704529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (124332857737293013558302660571150281903795386987331557020853599076229718409281 : Int) * (18777876523018704529 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (2334707050344938968411572293221039314971541378916340659024893385254500226421214307188611230333649 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P07AtanP4 * (q11EdgeS000G011082P07AtanDown ^ 2)) = N3.frac (2334707050344938968411572293221039314971541378916340659024893385254500226421214307188611230333649) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2334707050344938968411572293221039314971541378916340659024893385254500226421214307188611230333649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (2334707050344938968411572293221039314971541378916340659024893385254500226421214307188611230333649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082P07AtanP4 * (q11EdgeS000G011082P07AtanDown ^ 2)) = q11EdgeS000G011082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P07AtanDown ^ 2) 4 q11EdgeS000G011082P07AtanP4 q11EdgeS000G011082P07AtanP5 q11EdgeS000G011082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_83988f619174fe57 : q11EdgeS000G011082P07AtanP6 = N3.frac (43840840708798478102533183337330510540158258705553225772070534253979084411859505419974335124280397301249928417396321) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G011082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P07AtanP6_exact : (q11EdgeS000G011082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G011082P07AtanP6 := by
  have hBridge1 : q11EdgeS000G011082P07AtanP6 = N3.frac (43840840708798478102533183337330510540158258705553225772070534253979084411859505419974335124280397301249928417396321) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_83988f619174fe57
  have hBridge2 : q11EdgeS000G011082P07AtanP5 = N3.frac (2334707050344938968411572293221039314971541378916340659024893385254500226421214307188611230333649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_88879b184666fb89
  have hBridge3 : q11EdgeS000G011082P07AtanDown = N3.frac (4333344727) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4333344727 : Int) * (4333344727 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (18777876523018704529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G011082P07AtanDown * q11EdgeS000G011082P07AtanDown) = N3.frac (18777876523018704529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P07AtanDown ^ 2) = (q11EdgeS000G011082P07AtanDown * q11EdgeS000G011082P07AtanDown) := pow_two q11EdgeS000G011082P07AtanDown
  have hBridge10 : (q11EdgeS000G011082P07AtanDown ^ 2) = N3.frac (18777876523018704529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2334707050344938968411572293221039314971541378916340659024893385254500226421214307188611230333649 : Int) * (18777876523018704529 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (43840840708798478102533183337330510540158258705553225772070534253979084411859505419974335124280397301249928417396321 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P07AtanP5 * (q11EdgeS000G011082P07AtanDown ^ 2)) = N3.frac (43840840708798478102533183337330510540158258705553225772070534253979084411859505419974335124280397301249928417396321) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43840840708798478102533183337330510540158258705553225772070534253979084411859505419974335124280397301249928417396321 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (43840840708798478102533183337330510540158258705553225772070534253979084411859505419974335124280397301249928417396321 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082P07AtanP5 * (q11EdgeS000G011082P07AtanDown ^ 2)) = q11EdgeS000G011082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P07AtanDown ^ 2) 5 q11EdgeS000G011082P07AtanP5 q11EdgeS000G011082P07AtanP6 q11EdgeS000G011082P07AtanP5_exact hBridge19
def q11EdgeS000G011082P07AtanSeries : QI := ⟨((36317160050573050070820639959580434322853029539110270601956781910544029220583588307305512779196345112592575425305933957252002514474956286863915121824593 : Rat) / (45045 * 2 ^ 494)), ((36317160052668438892319275696115344083612407324455722611685667910263234657648934187731492547684291394512920095969456905791026969822153916199550368427183 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS000G011082P07AtanShifted : QI := ⟨((36317160050573050070820639959580434322853029539110270601956781910544029220583588307305512779196345112592575425305933957252002514474956286863915121824593 : Rat) / (45045 * 2 ^ 494)), ((36317160052668438892319275696115344083612407324455722611685667910263234657648934187731492547684291394512920095969456905791026969822153916199550368427183 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS000G011082P07AtanPositive : QI := ⟨((68333575588832553985900060127408088012916783711479335824170690930029548562692846279761565909965955873017889670680906087795396574893207282851417808594348946045294164813 : Rat) / (859165191650390625 * 2 ^ 494)), ((68333575588872520356158737755091263450773195892061055981937224396846116465014529577731477735467419104064830523521617929527900352210865458460091980873025216783668135091 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS000G011082P07AtanValue : QI := ⟨((854888441485 : Rat) / 549755813888), ((427444220743 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_5b01515111cf7463 : q11EdgeS000G011082P07AtanSeries.lo = N3.frac (36317160050573050070820639959580434322853029539110270601956781910544029220583588307305512779196345112592575425305933957252002514474956286863915121824593) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G011082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_53d55b4b18493f82 : q11EdgeS000G011082P07AtanSeries.hi = N3.frac (36317160052668438892319275696115344083612407324455722611685667910263234657648934187731492547684291394512920095969456905791026969822153916199550368427183) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G011082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P07AtanSeries_exact : atser q11EdgeS000G011082P07AtanRatio = q11EdgeS000G011082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G011082P07AtanRatio q11EdgeS000G011082P07AtanDown q11EdgeS000G011082P07AtanUp q11EdgeS000G011082P07AtanH0 q11EdgeS000G011082P07AtanP6 q11EdgeS000G011082P07AtanSeries
    q11EdgeS000G011082P07AtanDown_exact q11EdgeS000G011082P07AtanUp_exact q11EdgeS000G011082P07AtanH0_exact q11EdgeS000G011082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P07AtanDown = N3.frac (4333344727) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G011082P07AtanUp = N3.frac (17333378909) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G011082P07AtanH0 = N3.frac (8532290189932464882904992464862004874321743430891932376574011129424481880868438903678217778175174909085744607432827093) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1c225b95a4ddd1aa
  have hBridge7 : q11EdgeS000G011082P07AtanP6 = N3.frac (43840840708798478102533183337330510540158258705553225772070534253979084411859505419974335124280397301249928417396321) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_83988f619174fe57
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (4333344727 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4333344727 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G011082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (4333344727 : Int) * (8532290189932464882904992464862004874321743430891932376574011129424481880868438903678217778175174909085744607432827093 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (36973354703777675186449021539584501604790424597702444070867569452930893103168291903975665913813049874589415785487726290154288611 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G011082P07AtanDown * q11EdgeS000G011082P07AtanH0) = N3.frac (36973354703777675186449021539584501604790424597702444070867569452930893103168291903975665913813049874589415785487726290154288611) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4333344727 : Int) * (43840840708798478102533183337330510540158258705553225772070534253979084411859505419974335124280397301249928417396321 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (189977475912718827591237135357345430105412712107210916517242353481553144204419284076473705586131349314836407816651802674549367 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G011082P07AtanDown * q11EdgeS000G011082P07AtanP6) = N3.frac (189977475912718827591237135357345430105412712107210916517242353481553144204419284076473705586131349314836407816651802674549367) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (189977475912718827591237135357345430105412712107210916517242353481553144204419284076473705586131349314836407816651802674549367 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (189977475912718827591237135357345430105412712107210916517242353481553144204419284076473705586131349314836407816651802674549367 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G011082P07AtanDown * q11EdgeS000G011082P07AtanP6) / (13 : Rat)) = N3.frac (189977475912718827591237135357345430105412712107210916517242353481553144204419284076473705586131349314836407816651802674549367) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((36973354703777675186449021539584501604790424597702444070867569452930893103168291903975665913813049874589415785487726290154288611 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (189977475912718827591237135357345430105412712107210916517242353481553144204419284076473705586131349314836407816651802674549367 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (36317160050573050070820639959580434322853029539110270601956781910544029220583588307305512779196345112592575425305933957252002514474956286863915121824593 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G011082P07AtanDown * q11EdgeS000G011082P07AtanH0) - ((q11EdgeS000G011082P07AtanDown * q11EdgeS000G011082P07AtanP6) / (13 : Rat))) = N3.frac (36317160050573050070820639959580434322853029539110270601956781910544029220583588307305512779196345112592575425305933957252002514474956286863915121824593) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((36973354703777675186449021539584501604790424597702444070867569452930893103168291903975665913813049874589415785487726290154288611 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (189977475912718827591237135357345430105412712107210916517242353481553144204419284076473705586131349314836407816651802674549367 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (36317160050573050070821956503488509464328236812458297005787412420638932192235052796815139942485681738231225388085645847502754330781125683856449748937903 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G011082P07AtanDown * q11EdgeS000G011082P07AtanH0) + ((q11EdgeS000G011082P07AtanDown * q11EdgeS000G011082P07AtanP6) / (13 : Rat))) = N3.frac (36317160050573050070821956503488509464328236812458297005787412420638932192235052796815139942485681738231225388085645847502754330781125683856449748937903) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((17333378909 : Int) * 274877906944 - (4333344727 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G011082P07AtanUp - q11EdgeS000G011082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((36317160050573050070821956503488509464328236812458297005787412420638932192235052796815139942485681738231225388085645847502754330781125683856449748937903 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (36317160052668438892319275696115344083612407324455722611685667910263234657648934187731492547684291394512920095969456905791026969822153916199550368427183 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G011082P07AtanDown * q11EdgeS000G011082P07AtanH0) + ((q11EdgeS000G011082P07AtanDown * q11EdgeS000G011082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G011082P07AtanUp - q11EdgeS000G011082P07AtanDown)) = N3.frac (36317160052668438892319275696115344083612407324455722611685667910263234657648934187731492547684291394512920095969456905791026969822153916199550368427183) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G011082P07AtanSeries.lo = N3.frac (36317160050573050070820639959580434322853029539110270601956781910544029220583588307305512779196345112592575425305933957252002514474956286863915121824593) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5b01515111cf7463
  have hBridge52 : q11EdgeS000G011082P07AtanSeries.hi = N3.frac (36317160052668438892319275696115344083612407324455722611685667910263234657648934187731492547684291394512920095969456905791026969822153916199550368427183) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_53d55b4b18493f82
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (36317160050573050070820639959580434322853029539110270601956781910544029220583588307305512779196345112592575425305933957252002514474956286863915121824593 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (36317160050573050070820639959580434322853029539110270601956781910544029220583588307305512779196345112592575425305933957252002514474956286863915121824593 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G011082P07AtanDown * q11EdgeS000G011082P07AtanH0) - ((q11EdgeS000G011082P07AtanDown * q11EdgeS000G011082P07AtanP6) / (13 : Rat))) = q11EdgeS000G011082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (36317160052668438892319275696115344083612407324455722611685667910263234657648934187731492547684291394512920095969456905791026969822153916199550368427183 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (36317160052668438892319275696115344083612407324455722611685667910263234657648934187731492547684291394512920095969456905791026969822153916199550368427183 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G011082P07AtanDown * q11EdgeS000G011082P07AtanH0) + ((q11EdgeS000G011082P07AtanDown * q11EdgeS000G011082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G011082P07AtanUp - q11EdgeS000G011082P07AtanDown)) = q11EdgeS000G011082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0c9cba34f6c6c07c : q11EdgeS000G011082P07AtanShifted.lo = N3.frac (36317160050573050070820639959580434322853029539110270601956781910544029220583588307305512779196345112592575425305933957252002514474956286863915121824593) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G011082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9618894eb27a63fe : q11EdgeS000G011082P07AtanShifted.hi = N3.frac (36317160052668438892319275696115344083612407324455722611685667910263234657648934187731492547684291394512920095969456905791026969822153916199550368427183) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G011082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P07AtanShifted_exact : atanS q11EdgeS000G011082P07AtanReduced = q11EdgeS000G011082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G011082P07AtanReduced q11EdgeS000G011082P07AtanRatio q11EdgeS000G011082P07AtanIndex q11EdgeS000G011082P07AtanSeries q11EdgeS000G011082P07AtanShifted
    q11EdgeS000G011082P07AtanIndex_exact q11EdgeS000G011082P07AtanRatio_exact q11EdgeS000G011082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P07AtanSeries.lo = N3.frac (36317160050573050070820639959580434322853029539110270601956781910544029220583588307305512779196345112592575425305933957252002514474956286863915121824593) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5b01515111cf7463
  have hBridge5 : q11EdgeS000G011082P07AtanSeries.hi = N3.frac (36317160052668438892319275696115344083612407324455722611685667910263234657648934187731492547684291394512920095969456905791026969822153916199550368427183) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_53d55b4b18493f82
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (36317160050573050070820639959580434322853029539110270601956781910544029220583588307305512779196345112592575425305933957252002514474956286863915121824593 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (36317160050573050070820639959580434322853029539110270601956781910544029220583588307305512779196345112592575425305933957252002514474956286863915121824593 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G011082P07AtanSeries.lo) = N3.frac (36317160050573050070820639959580434322853029539110270601956781910544029220583588307305512779196345112592575425305933957252002514474956286863915121824593) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (36317160052668438892319275696115344083612407324455722611685667910263234657648934187731492547684291394512920095969456905791026969822153916199550368427183 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (36317160052668438892319275696115344083612407324455722611685667910263234657648934187731492547684291394512920095969456905791026969822153916199550368427183 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G011082P07AtanSeries.hi) = N3.frac (36317160052668438892319275696115344083612407324455722611685667910263234657648934187731492547684291394512920095969456905791026969822153916199550368427183) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G011082P07AtanShifted.lo = N3.frac (36317160050573050070820639959580434322853029539110270601956781910544029220583588307305512779196345112592575425305933957252002514474956286863915121824593) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0c9cba34f6c6c07c
  have hBridge17 : q11EdgeS000G011082P07AtanShifted.hi = N3.frac (36317160052668438892319275696115344083612407324455722611685667910263234657648934187731492547684291394512920095969456905791026969822153916199550368427183) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9618894eb27a63fe
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (36317160050573050070820639959580434322853029539110270601956781910544029220583588307305512779196345112592575425305933957252002514474956286863915121824593 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (36317160050573050070820639959580434322853029539110270601956781910544029220583588307305512779196345112592575425305933957252002514474956286863915121824593 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G011082P07AtanSeries.lo) = q11EdgeS000G011082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (36317160052668438892319275696115344083612407324455722611685667910263234657648934187731492547684291394512920095969456905791026969822153916199550368427183 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (36317160052668438892319275696115344083612407324455722611685667910263234657648934187731492547684291394512920095969456905791026969822153916199550368427183 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G011082P07AtanSeries.hi) = q11EdgeS000G011082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G011082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2acdbf25a4c9792e : q11EdgeS000G011082P07AtanPositive.lo = N3.frac (68333575588832553985900060127408088012916783711479335824170690930029548562692846279761565909965955873017889670680906087795396574893207282851417808594348946045294164813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G011082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c3c4144064aa7f33 : q11EdgeS000G011082P07AtanPositive.hi = N3.frac (68333575588872520356158737755091263450773195892061055981937224396846116465014529577731477735467419104064830523521617929527900352210865458460091980873025216783668135091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G011082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P07AtanPositive_exact : atanP q11EdgeS000G011082P07AtanMagnitude = q11EdgeS000G011082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G011082P07AtanMagnitude q11EdgeS000G011082P07AtanReduced q11EdgeS000G011082P07AtanShifted q11EdgeS000G011082P07AtanPositive
    q11EdgeS000G011082P07AtanReduced_exact q11EdgeS000G011082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P07AtanMagnitude = N3.frac (200203247692096041643) (3156127378125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3156127378125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3156127378124999999 rfl
  have hInt7 : (1 : Int) * 3156127378125000000 < (200203247692096041643 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197047120313971041642 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G011082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G011082P07AtanShifted.lo = N3.frac (36317160050573050070820639959580434322853029539110270601956781910544029220583588307305512779196345112592575425305933957252002514474956286863915121824593) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0c9cba34f6c6c07c
  have hBridge24 : q11EdgeS000G011082P07AtanShifted.hi = N3.frac (36317160052668438892319275696115344083612407324455722611685667910263234657648934187731492547684291394512920095969456905791026969822153916199550368427183) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9618894eb27a63fe
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (36317160052668438892319275696115344083612407324455722611685667910263234657648934187731492547684291394512920095969456905791026969822153916199550368427183 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68333575588832553985900060127408088012916783711479335824170690930029548562692846279761565909965955873017889670680906087795396574893207282851417808594348946045294164813 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G011082P07AtanShifted.hi) = N3.frac (68333575588832553985900060127408088012916783711479335824170690930029548562692846279761565909965955873017889670680906087795396574893207282851417808594348946045294164813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (36317160050573050070820639959580434322853029539110270601956781910544029220583588307305512779196345112592575425305933957252002514474956286863915121824593 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68333575588872520356158737755091263450773195892061055981937224396846116465014529577731477735467419104064830523521617929527900352210865458460091980873025216783668135091 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G011082P07AtanShifted.lo) = N3.frac (68333575588872520356158737755091263450773195892061055981937224396846116465014529577731477735467419104064830523521617929527900352210865458460091980873025216783668135091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G011082P07AtanPositive.lo = N3.frac (68333575588832553985900060127408088012916783711479335824170690930029548562692846279761565909965955873017889670680906087795396574893207282851417808594348946045294164813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2acdbf25a4c9792e
  have hBridge46 : q11EdgeS000G011082P07AtanPositive.hi = N3.frac (68333575588872520356158737755091263450773195892061055981937224396846116465014529577731477735467419104064830523521617929527900352210865458460091980873025216783668135091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c3c4144064aa7f33
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (68333575588832553985900060127408088012916783711479335824170690930029548562692846279761565909965955873017889670680906087795396574893207282851417808594348946045294164813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68333575588832553985900060127408088012916783711479335824170690930029548562692846279761565909965955873017889670680906087795396574893207282851417808594348946045294164813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G011082P07AtanShifted.hi) = q11EdgeS000G011082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (68333575588872520356158737755091263450773195892061055981937224396846116465014529577731477735467419104064830523521617929527900352210865458460091980873025216783668135091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68333575588872520356158737755091263450773195892061055981937224396846116465014529577731477735467419104064830523521617929527900352210865458460091980873025216783668135091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G011082P07AtanShifted.lo) = q11EdgeS000G011082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G011082P07AtanValue_exact : atanI q11EdgeS000G011082P07AtanArgument = q11EdgeS000G011082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G011082P07AtanArgument q11EdgeS000G011082P07AtanMagnitude q11EdgeS000G011082P07AtanPositive q11EdgeS000G011082P07AtanValue
    q11EdgeS000G011082P07AtanMagnitude_exact q11EdgeS000G011082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P07AtanArgument = N3.frac (200203247692096041643) (3156127378125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3156127378125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3156127378124999999 rfl
  have hInt7 : (0 : Int) * 3156127378125000000 ≤ (200203247692096041643 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200203247692096041643 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G011082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G011082P07AtanPositive.lo = N3.frac (68333575588832553985900060127408088012916783711479335824170690930029548562692846279761565909965955873017889670680906087795396574893207282851417808594348946045294164813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2acdbf25a4c9792e
  have hBridge10 : q11EdgeS000G011082P07AtanPositive.hi = N3.frac (68333575588872520356158737755091263450773195892061055981937224396846116465014529577731477735467419104064830523521617929527900352210865458460091980873025216783668135091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c3c4144064aa7f33
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1709776882970 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (68333575588832553985900060127408088012916783711479335824170690930029548562692846279761565909965955873017889670680906087795396574893207282851417808594348946045294164813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 40182880094981102931331339185849709053343360305054874735756499295116087041884964999429868445828179330970421521591449029820425766504439976711726509211384978296052645888 rfl
  have hInt13 : (68333575588832553985900060127408088012916783711479335824170690930029548562692846279761565909965955873017889670680906087795396574893207282851417808594348946045294164813 : Int) * 1099511627776 < ((1709776882970 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3760608482826356463226175569160658522420890737552508230009352344360434825345141987544877933076506869309079763522226385281278628643541526920098796388615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS000G011082P07AtanPositive.lo) = N3.frac (1709776882970) 1099511627776 := root129_rdn_cert (1709776882970 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1709776882972 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (68333575588872520356158737755091263450773195892061055981937224396846116465014529577731477735467419104064830523521617929527900352210865458460091980873025216783668135091 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 40182880336590596139936129716924630308179898518440232446255702742987337705904645540760626705157810902775670982341889781325689063204257220416702737706226466087675887615 rfl
  have hInt17 : (68333575588872520356158737755091263450773195892061055981937224396846116465014529577731477735467419104064830523521617929527900352210865458460091980873025216783668135091 : Int) * 1099511627776 ≤ (1709776882972 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3760608241216863254621385038085737267584352524167150519510148896489184161325461446214119673746875297503830302771785633776015331943724283215122567893773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS000G011082P07AtanPositive.hi) = N3.frac (1709776882972) 1099511627776 := root129_rup_cert (1709776882972 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G011082P07AtanValue.lo = N3.frac (854888441485) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G011082P07AtanValue.hi = N3.frac (427444220743) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1709776882970 : Int) * 549755813888 = (854888441485 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G011082P07AtanPositive.lo) = q11EdgeS000G011082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1709776882972 : Int) * 274877906944 = (427444220743 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G011082P07AtanPositive.hi) = q11EdgeS000G011082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G011082P07 : EV := ⟨⟨((-128114386395 : Rat) / 137438953472), ((-512457545579 : Rat) / 549755813888)⟩, ⟨((545186785007 : Rat) / 2199023255552), ((545186785009 : Rat) / 2199023255552)⟩, ⟨((854888441485 : Rat) / 549755813888), ((427444220743 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G011082P07AtU_exact : edge q11EdgeS000G011082P07U q11EdgeS000G011082Y = q11EdgeS000G011082P07 := by
  refine q11Edge082_exact q11EdgeS000G011082P07U q11EdgeS000G011082Y q11EdgeS000G011082P07LogArgument q11EdgeS000G011082P07AtanArgument q11EdgeS000G011082P07LogValue q11EdgeS000G011082P07AtanValue q11EdgeS000G011082P07
    q11EdgeS000G011082P07LogArgument_exact q11EdgeS000G011082P07AtanArgument_exact q11EdgeS000G011082P07LogValue_exact q11EdgeS000G011082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P07U = N3.frac (200203247692096041643) (156262156765922175625) := rfl
  have hBridge5 : q11EdgeS000G011082Y = N3.frac (5049803805000000) (250019450825475481) := rfl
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
  have hInt17 : 0 < (156262156765922175625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156262156765922175624 rfl
  have hInt18 : (0 : Int) * 156262156765922175625 ≤ (200203247692096041643 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200203247692096041643 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G011082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250019450825475481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250019450825475480 rfl
  have hInt22 : (0 : Int) * 250019450825475481 ≤ (5049803805000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5049803805000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G011082P07LogValue.lo = N3.frac (545186785007) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G011082P07LogValue.hi = N3.frac (545186785009) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (545186785007 : Int) * (2199023255552 : Int) = (545186785007 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P07LogValue.lo) = N3.frac (545186785007) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (545186785009 : Int) * (2199023255552 : Int) = (545186785009 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P07LogValue.hi) = N3.frac (545186785009) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G011082P07AtanValue.lo = N3.frac (854888441485) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G011082P07AtanValue.hi = N3.frac (427444220743) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((545186785007 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1653836470545 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1653836470545) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (156262156765922175625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (68724823338195033250871640064000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (200203247692096041643 : Int) * (-1653836470545 : Int) * (68724823338195033250871640064000 : Int) = (-66220686510948506880804892581087 : Int) * 156262156765922175625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G011082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P07LogValue.lo) - (1 : Rat))) = N3.frac (-66220686510948506880804892581087) (68724823338195033250871640064000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2147650729318594789089738752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5049803805000000 : Int) * (854888441485 : Int) * (2147650729318594789089738752 : Int) = (67453420385335513287890625 : Int) * 250019450825475481 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G011082Y * q11EdgeS000G011082P07AtanValue.lo) = N3.frac (67453420385335513287890625) (2147650729318594789089738752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (68724823338195033250871640064000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2147650729318594789089738752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (68724823338195033250871640064000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-66220686510948506880804892581087 : Int) * 2147650729318594789089738752 + (67453420385335513287890625 : Int) * 68724823338195033250871640064000) * (68724823338195033250871640064000 : Int) = (-64062177058617770455592392581087 : Int) * 68724823338195033250871640064000 * 2147650729318594789089738752 := rfl
  have hBridge57 : ((q11EdgeS000G011082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082P07AtanValue.lo)) = N3.frac (-64062177058617770455592392581087) (68724823338195033250871640064000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((545186785009 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1653836470543 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1653836470543) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (156262156765922175625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (343624116690975166254358200320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (200203247692096041643 : Int) * (-1653836470543 : Int) * (343624116690975166254358200320000 : Int) = (-331103432554342127908640270822149 : Int) * 156262156765922175625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G011082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P07LogValue.hi) - (1 : Rat))) = N3.frac (-331103432554342127908640270822149) (343624116690975166254358200320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1073825364659297394544869376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5049803805000000 : Int) * (427444220743 : Int) * (1073825364659297394544869376 : Int) = (33726710192707208236171875 : Int) * 250019450825475481 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G011082Y * q11EdgeS000G011082P07AtanValue.hi) = N3.frac (33726710192707208236171875) (1073825364659297394544869376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (343624116690975166254358200320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1073825364659297394544869376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (343624116690975166254358200320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-331103432554342127908640270822149 : Int) * 1073825364659297394544869376 + (33726710192707208236171875 : Int) * 343624116690975166254358200320000) * (343624116690975166254358200320000 : Int) = (-320310885292675821273065270822149 : Int) * 343624116690975166254358200320000 * 1073825364659297394544869376 := rfl
  have hBridge77 : ((q11EdgeS000G011082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082P07AtanValue.hi)) = N3.frac (-320310885292675821273065270822149) (343624116690975166254358200320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (68724823338195033250871640064000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1024915091160 : Int) * 68724823338195033250871640064000 ≤ (-64062177058617770455592392581087 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25909451948025436459874792767488 rfl
  have hInt80 : (-64062177058617770455592392581087 : Int) * 1099511627776 < ((-1024915091160 : Int)+1) * 68724823338195033250871640064000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42815371390169596790996847296511 rfl
  have hBridge81 : (rdn ((q11EdgeS000G011082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082P07AtanValue.lo))) = N3.frac (-1024915091160) 1099511627776 := root129_rdn_cert (-1024915091160 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (343624116690975166254358200320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1024915091158 : Int)-1) * 343624116690975166254358200320000 < (-320310885292675821273065270822149 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 240055535565070955256658186469375 rfl
  have hInt84 : (-320310885292675821273065270822149 : Int) * 1099511627776 ≤ (-1024915091158 : Int) * 343624116690975166254358200320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 103568581125904210997700013850624 rfl
  have hBridge85 : (rup ((q11EdgeS000G011082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082P07AtanValue.hi))) = N3.frac (-1024915091158) 1099511627776 := root129_rup_cert (-1024915091158 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G011082P07.g.lo = N3.frac (-128114386395) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1024915091160 : Int) * 137438953472 = (-128114386395 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G011082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082P07AtanValue.lo))) = q11EdgeS000G011082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G011082P07.g.hi = N3.frac (-512457545579) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1024915091158 : Int) * 549755813888 = (-512457545579 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G011082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082P07AtanValue.hi))) = q11EdgeS000G011082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G011082P07.l.lo = N3.frac (545186785007) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (545186785007 : Int) * 2199023255552 = (545186785007 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P07LogValue.lo) = q11EdgeS000G011082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G011082P07.l.hi = N3.frac (545186785009) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (545186785009 : Int) * 2199023255552 = (545186785009 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P07LogValue.hi) = q11EdgeS000G011082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G011082P07.a.lo = N3.frac (854888441485) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (854888441485 : Int) * 549755813888 = (854888441485 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G011082P07AtanValue.lo = q11EdgeS000G011082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G011082P07.a.hi = N3.frac (427444220743) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (427444220743 : Int) * 274877906944 = (427444220743 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G011082P07AtanValue.hi = q11EdgeS000G011082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G011082P07_exact : edge (q11EdgeS000G011082X - pinnedEdge 7) q11EdgeS000G011082Y = q11EdgeS000G011082P07 := by
  rw [q11EdgeS000G011082P07U_exact]
  exact q11EdgeS000G011082P07AtU_exact

end Li2Lean.P0.Q11Data
end
