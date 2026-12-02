/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G039.Coordinates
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
def q11EdgeS004G039082P07U : Rat := ((454396447686067910867 : Rat) / 896705263734262930625)
def q11EdgeS004G039082P07LogArgument : Rat := ((1097007115137747598224645719919409856691689 : Rat) / 804080330008734038173624810040013562890625)
def q11EdgeS004G039082P07AtanArgument : Rat := ((454396447686067910867 : Rat) / 943679491918750000000)
theorem q11EdgeS004G039082P07U_exact : q11EdgeS004G039082X - pinnedEdge 7 = q11EdgeS004G039082P07U := by
  have hBridge1 : q11EdgeS004G039082X = N3.frac (11705518955096909662561) (7173642109874103445000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (896705263734262930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11705518955096909662561 : Int) * 32 - (36 : Int) * 7173642109874103445000) * (896705263734262930625 : Int) = (454396447686067910867 : Int) * 7173642109874103445000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G039082X - pinnedEdge 7) = N3.frac (454396447686067910867) (896705263734262930625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G039082P07U = N3.frac (454396447686067910867) (896705263734262930625) := rfl
  have hInt9 : (896705263734262930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (896705263734262930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (454396447686067910867 : Int) * 896705263734262930625 = (454396447686067910867 : Int) * 896705263734262930625 := rfl
  have hBridge12 : (q11EdgeS004G039082X - pinnedEdge 7) = q11EdgeS004G039082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G039082P07LogArgument_exact : q11EdgeS004G039082P07U ^ 2 + q11EdgeS004G039082Y ^ 2 = q11EdgeS004G039082P07LogArgument := by
  have hBridge1 : q11EdgeS004G039082P07U = N3.frac (454396447686067910867) (896705263734262930625) := rfl
  have hInt2 : (896705263734262930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (896705263734262930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (804080330008734038173624810040013562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (454396447686067910867 : Int) * (454396447686067910867 : Int) * (804080330008734038173624810040013562890625 : Int) = (206476131669717451668044157419409856691689 : Int) * 896705263734262930625 * 896705263734262930625 := rfl
  have hBridge6 : (q11EdgeS004G039082P07U * q11EdgeS004G039082P07U) = N3.frac (206476131669717451668044157419409856691689) (804080330008734038173624810040013562890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P07U ^ 2) = (q11EdgeS004G039082P07U * q11EdgeS004G039082P07U) := pow_two q11EdgeS004G039082P07U
  have hBridge8 : (q11EdgeS004G039082P07U ^ 2) = N3.frac (206476131669717451668044157419409856691689) (804080330008734038173624810040013562890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082Y = N3.frac (1509887187070000000) (1434728421974820689) := rfl
  have hInt10 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2058445644822359137724479513702434721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1509887187070000000 : Int) * (1509887187070000000 : Int) * (2058445644822359137724479513702434721 : Int) = (2279759317678157175184900000000000000 : Int) * 1434728421974820689 * 1434728421974820689 := rfl
  have hBridge14 : (q11EdgeS004G039082Y * q11EdgeS004G039082Y) = N3.frac (2279759317678157175184900000000000000) (2058445644822359137724479513702434721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G039082Y ^ 2) = (q11EdgeS004G039082Y * q11EdgeS004G039082Y) := pow_two q11EdgeS004G039082Y
  have hBridge16 : (q11EdgeS004G039082Y ^ 2) = N3.frac (2279759317678157175184900000000000000) (2058445644822359137724479513702434721) := hBridge15.trans hBridge14
  have hInt17 : (804080330008734038173624810040013562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2058445644822359137724479513702434721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (804080330008734038173624810040013562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((206476131669717451668044157419409856691689 : Int) * 2058445644822359137724479513702434721 + (2279759317678157175184900000000000000 : Int) * 804080330008734038173624810040013562890625) * (804080330008734038173624810040013562890625 : Int) = (1097007115137747598224645719919409856691689 : Int) * 804080330008734038173624810040013562890625 * 2058445644822359137724479513702434721 := rfl
  have hBridge21 : ((q11EdgeS004G039082P07U ^ 2) + (q11EdgeS004G039082Y ^ 2)) = N3.frac (1097007115137747598224645719919409856691689) (804080330008734038173624810040013562890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G039082P07LogArgument = N3.frac (1097007115137747598224645719919409856691689) (804080330008734038173624810040013562890625) := rfl
  have hInt23 : (804080330008734038173624810040013562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (804080330008734038173624810040013562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1097007115137747598224645719919409856691689 : Int) * 804080330008734038173624810040013562890625 = (1097007115137747598224645719919409856691689 : Int) * 804080330008734038173624810040013562890625 := rfl
  have hBridge26 : ((q11EdgeS004G039082P07U ^ 2) + (q11EdgeS004G039082Y ^ 2)) = q11EdgeS004G039082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G039082P07AtanArgument_exact : q11EdgeS004G039082P07U / q11EdgeS004G039082Y = q11EdgeS004G039082P07AtanArgument := by
  have hBridge1 : q11EdgeS004G039082P07U = N3.frac (454396447686067910867) (896705263734262930625) := rfl
  have hBridge2 : q11EdgeS004G039082Y = N3.frac (1509887187070000000) (1434728421974820689) := rfl
  have hInt3 : (896705263734262930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (943679491918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1509887187070000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (454396447686067910867 : Int) * 1434728421974820689 * (943679491918750000000 : Int) = (454396447686067910867 : Int) * 896705263734262930625 * (1509887187070000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G039082P07U / q11EdgeS004G039082Y) = N3.frac (454396447686067910867) (943679491918750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G039082P07AtanArgument = N3.frac (454396447686067910867) (943679491918750000000) := rfl
  have hInt10 : (943679491918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (943679491918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (454396447686067910867 : Int) * 943679491918750000000 = (454396447686067910867 : Int) * 943679491918750000000 := rfl
  have hBridge13 : (q11EdgeS004G039082P07U / q11EdgeS004G039082Y) = q11EdgeS004G039082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G039082P07LogK : Int := 1
def q11EdgeS004G039082P07LogDown : Rat := ((750032076293 : Rat) / 1099511627776)
def q11EdgeS004G039082P07LogUp : Rat := ((375016038147 : Rat) / 549755813888)
def q11EdgeS004G039082P07LogY : Rat := ((-349479551483 : Rat) / 1849543704069)
theorem q11EdgeS004G039082P07LogK_exact : logRed q11EdgeS004G039082P07LogArgument = q11EdgeS004G039082P07LogK := by
  have hBridge1 : q11EdgeS004G039082P07LogArgument = N3.frac (1097007115137747598224645719919409856691689) (804080330008734038173624810040013562890625) := rfl
  have hInt2 : (804080330008734038173624810040013562890625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (269600168204163274452181968603553868208209 : Int) * 1097007115137747598224645719919409856691689 + (-367815617077821247917371985686581163907768 : Int) * 804080330008734038173624810040013562890625 = 1 := rfl
  have hBridge4 : q11EdgeS004G039082P07LogArgument.num = (1097007115137747598224645719919409856691689 : Int) ∧ q11EdgeS004G039082P07LogArgument.den = (804080330008734038173624810040013562890625 : Nat) := N3.canonical hInt2 (269600168204163274452181968603553868208209) (-367815617077821247917371985686581163907768) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 1097007115137747598224645719919409856691689 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1097007115137747598224645719919409856691689 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1097007115137747598224645719919409856691689 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 139 ≤ 804080330008734038173624810040013562890625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (804080330008734038173624810040013562890625 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 804080330008734038173624810040013562890625 = 139 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (804080330008734038173624810040013562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (804080330008734038173624810040013562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1097007115137747598224645719919409856691689 : Int) * 1 * (804080330008734038173624810040013562890625 : Int) = (1097007115137747598224645719919409856691689 : Int) * 804080330008734038173624810040013562890625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G039082P07LogArgument / pow2z (0 : Int)) = N3.frac (1097007115137747598224645719919409856691689) (804080330008734038173624810040013562890625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (804080330008734038173624810040013562890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 804080330008734038173624810040013562890624 rfl
  have hInt41 : (4 : Int) * 804080330008734038173624810040013562890625 < (1097007115137747598224645719919409856691689 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74700025378306641979437919598175318512566 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G039082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (139 : Int) - 139 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G039082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G039082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1097007115137747598224645719919409856691689 : Int) - (Nat.log2 804080330008734038173624810040013562890625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G039082P07LogArgument (0) he hBridge42
theorem q11EdgeS004G039082P07LogDown_exact : rdn (q11EdgeS004G039082P07LogArgument / pow2z q11EdgeS004G039082P07LogK) = q11EdgeS004G039082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G039082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G039082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G039082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P07LogArgument = N3.frac (1097007115137747598224645719919409856691689) (804080330008734038173624810040013562890625) := rfl
  have hInt10 : (804080330008734038173624810040013562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1608160660017468076347249620080027125781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1097007115137747598224645719919409856691689 : Int) * 1 * (1608160660017468076347249620080027125781250 : Int) = (1097007115137747598224645719919409856691689 : Int) * 804080330008734038173624810040013562890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P07LogArgument / pow2z q11EdgeS004G039082P07LogK) = N3.frac (1097007115137747598224645719919409856691689) (1608160660017468076347249620080027125781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1608160660017468076347249620080027125781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (750032076293 : Int) * 1608160660017468076347249620080027125781250 ≤ (1097007115137747598224645719919409856691689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1335861234642387420923549098905851331847414 rfl
  have hInt18 : (1097007115137747598224645719919409856691689 : Int) * 1099511627776 < ((750032076293 : Int)+1) * 1608160660017468076347249620080027125781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 272299425375080655423700521174175793933835 rfl
  have hBridge19 : (rdn (q11EdgeS004G039082P07LogArgument / pow2z q11EdgeS004G039082P07LogK)) = N3.frac (750032076293) 1099511627776 := root129_rdn_cert (750032076293 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G039082P07LogDown = N3.frac (750032076293) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (750032076293 : Int) * 1099511627776 = (750032076293 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G039082P07LogArgument / pow2z q11EdgeS004G039082P07LogK)) = q11EdgeS004G039082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G039082P07LogUp_exact : rup (q11EdgeS004G039082P07LogArgument / pow2z q11EdgeS004G039082P07LogK) = q11EdgeS004G039082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G039082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G039082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G039082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P07LogArgument = N3.frac (1097007115137747598224645719919409856691689) (804080330008734038173624810040013562890625) := rfl
  have hInt10 : (804080330008734038173624810040013562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1608160660017468076347249620080027125781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1097007115137747598224645719919409856691689 : Int) * 1 * (1608160660017468076347249620080027125781250 : Int) = (1097007115137747598224645719919409856691689 : Int) * 804080330008734038173624810040013562890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P07LogArgument / pow2z q11EdgeS004G039082P07LogK) = N3.frac (1097007115137747598224645719919409856691689) (1608160660017468076347249620080027125781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1608160660017468076347249620080027125781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((750032076294 : Int)-1) * 1608160660017468076347249620080027125781250 < (1097007115137747598224645719919409856691689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1335861234642387420923549098905851331847413 rfl
  have hInt18 : (1097007115137747598224645719919409856691689 : Int) * 1099511627776 ≤ (750032076294 : Int) * 1608160660017468076347249620080027125781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 272299425375080655423700521174175793933836 rfl
  have hBridge19 : (rup (q11EdgeS004G039082P07LogArgument / pow2z q11EdgeS004G039082P07LogK)) = N3.frac (750032076294) 1099511627776 := root129_rup_cert (750032076294 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G039082P07LogUp = N3.frac (375016038147) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (750032076294 : Int) * 549755813888 = (375016038147 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G039082P07LogArgument / pow2z q11EdgeS004G039082P07LogK)) = q11EdgeS004G039082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G039082P07LogY_exact : logCoordinate q11EdgeS004G039082P07LogDown = q11EdgeS004G039082P07LogY := by
  have hBridge1 : q11EdgeS004G039082P07LogDown = N3.frac (750032076293) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((750032076293 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-349479551483 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G039082P07LogDown - (1 : Rat)) = N3.frac (-349479551483) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((750032076293 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1849543704069 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G039082P07LogDown + (1 : Rat)) = N3.frac (1849543704069) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1849543704069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1849543704069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-349479551483 : Int) * 1099511627776 * (1849543704069 : Int) = (-349479551483 : Int) * 1099511627776 * (1849543704069 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G039082P07LogDown - (1 : Rat)) / (q11EdgeS004G039082P07LogDown + (1 : Rat))) = N3.frac (-349479551483) (1849543704069) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G039082P07LogDown = ((q11EdgeS004G039082P07LogDown - (1 : Rat)) / (q11EdgeS004G039082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G039082P07LogDown = N3.frac (-349479551483) (1849543704069) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G039082P07LogY = N3.frac (-349479551483) (1849543704069) := rfl
  have hInt23 : (1849543704069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1849543704069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-349479551483 : Int) * 1849543704069 = (-349479551483 : Int) * 1849543704069 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G039082P07LogDown = q11EdgeS004G039082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G039082P07LogH0 : Rat := ((6760726411982003838599863453385023897129415571349640027296628039476955817411182243342661189657221712677805480932892408985796 : Rat) / 6679484483817735669034249931942121848417263909795431743857138535786448072715361012974011269574310987217353276424107567189755)
def q11EdgeS004G039082P07LogH1 : Rat := ((665176171073194396918138185297561625118791040545426420682728224171596050091193175087406020570865969 : Rat) / 1952602087803699233171376045256551304416991443622647864243453239184705071749796693635256413110203955)
def q11EdgeS004G039082P07LogH2 : Rat := ((117154757981052814491014390303274600977109206999706628866755394438816820256 : Rat) / 570800774001678449120196754753580946440115878777273685903516585846705946155)
def q11EdgeS004G039082P07LogH3 : Rat := ((4903720831453926028715888979749799976734479243845 : Rat) / 33372239601299676294976609850820517522881063587271)
def q11EdgeS004G039082P07LogH4 : Rat := ((478125366148356453657012 : Rat) / 4180992338430449235413819)
def q11EdgeS004G039082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G039082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G039082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G039082P07LogP1 : Rat := ((122135956904758847499289 : Rat) / 3420811913261276647156761)
def q11EdgeS004G039082P07LogP2 : Rat := ((14917191969041110396156314798809689168855505521 : Rat) / 11701954145910276103433356700937064585945308011121)
def q11EdgeS004G039082P07LogP3 : Rat := ((1821925515470819835371374832046236626427594197095599456210790783074569 : Rat) / 40030184150767060068169642541160222217878256433730881868558306020418339081)
def q11EdgeS004G039082P07LogP4 : Rat := ((222522616241224600303772465235551621200659151375656756697897461655567918847767682752461481441 : Rat) / 136935730832986699469161436940069831738334464877432447622268149241524771265570157735459540659676641)
def q11EdgeS004G039082P07LogP5 : Rat := ((27178012667572398981756078227362677300627891884897015943450687758225651618057391518319302193534707510264799134195449 : Rat) / 468431379384620423542661683538798155603288637829809498919851273938270384320298045065709881242873757545113086918054296919801)
def q11EdgeS004G039082P07LogP6 : Rat := ((3319412583923612567284085931646884838264157283037386628373872058263794474973192139850236787330666705203729949780104361898118004800614535761 : Rat) / 1602415643144322334066473069872815716735520938944791855561484982757629386751408536819837280529295610453848477370676825376392729470822142826691924561)
theorem q11EdgeS004G039082P07LogH6_exact : hsum (q11EdgeS004G039082P07LogY ^ 2) 6 0 = q11EdgeS004G039082P07LogH6 := by
  have hBridge1 : q11EdgeS004G039082P07LogY = N3.frac (-349479551483) (1849543704069) := rfl
  have hInt2 : (1849543704069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849543704069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3420811913261276647156761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349479551483 : Int) * (-349479551483 : Int) * (3420811913261276647156761 : Int) = (122135956904758847499289 : Int) * 1849543704069 * 1849543704069 := rfl
  have hBridge6 : (q11EdgeS004G039082P07LogY * q11EdgeS004G039082P07LogY) = N3.frac (122135956904758847499289) (3420811913261276647156761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P07LogY ^ 2) = (q11EdgeS004G039082P07LogY * q11EdgeS004G039082P07LogY) := pow_two q11EdgeS004G039082P07LogY
  have hBridge8 : (q11EdgeS004G039082P07LogY ^ 2) = N3.frac (122135956904758847499289) (3420811913261276647156761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G039082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G039082P07LogH5_exact : hsum (q11EdgeS004G039082P07LogY ^ 2) 5 1 = q11EdgeS004G039082P07LogH5 := by
  have hBridge1 : q11EdgeS004G039082P07LogY = N3.frac (-349479551483) (1849543704069) := rfl
  have hInt2 : (1849543704069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849543704069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3420811913261276647156761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349479551483 : Int) * (-349479551483 : Int) * (3420811913261276647156761 : Int) = (122135956904758847499289 : Int) * 1849543704069 * 1849543704069 := rfl
  have hBridge6 : (q11EdgeS004G039082P07LogY * q11EdgeS004G039082P07LogY) = N3.frac (122135956904758847499289) (3420811913261276647156761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P07LogY ^ 2) = (q11EdgeS004G039082P07LogY * q11EdgeS004G039082P07LogY) := pow_two q11EdgeS004G039082P07LogY
  have hBridge8 : (q11EdgeS004G039082P07LogY ^ 2) = N3.frac (122135956904758847499289) (3420811913261276647156761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3420811913261276647156761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122135956904758847499289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3420811913261276647156761 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G039082P07LogY ^ 2) * q11EdgeS004G039082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G039082P07LogY ^ 2) * q11EdgeS004G039082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G039082P07LogY ^ 2) * q11EdgeS004G039082P07LogH6)) = q11EdgeS004G039082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082P07LogY ^ 2) 5 0 q11EdgeS004G039082P07LogH6 q11EdgeS004G039082P07LogH5 q11EdgeS004G039082P07LogH6_exact hBridge32
theorem q11EdgeS004G039082P07LogH4_exact : hsum (q11EdgeS004G039082P07LogY ^ 2) 4 2 = q11EdgeS004G039082P07LogH4 := by
  have hBridge1 : q11EdgeS004G039082P07LogY = N3.frac (-349479551483) (1849543704069) := rfl
  have hInt2 : (1849543704069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849543704069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3420811913261276647156761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349479551483 : Int) * (-349479551483 : Int) * (3420811913261276647156761 : Int) = (122135956904758847499289 : Int) * 1849543704069 * 1849543704069 := rfl
  have hBridge6 : (q11EdgeS004G039082P07LogY * q11EdgeS004G039082P07LogY) = N3.frac (122135956904758847499289) (3420811913261276647156761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P07LogY ^ 2) = (q11EdgeS004G039082P07LogY * q11EdgeS004G039082P07LogY) := pow_two q11EdgeS004G039082P07LogY
  have hBridge8 : (q11EdgeS004G039082P07LogY ^ 2) = N3.frac (122135956904758847499289) (3420811913261276647156761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P07LogH4 = N3.frac (478125366148356453657012) (4180992338430449235413819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3420811913261276647156761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37628931045874043118724371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122135956904758847499289 : Int) * (1 : Int) * (37628931045874043118724371 : Int) = (122135956904758847499289 : Int) * 3420811913261276647156761 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G039082P07LogY ^ 2) * q11EdgeS004G039082P07LogH5) = N3.frac (122135956904758847499289) (37628931045874043118724371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37628931045874043118724371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4180992338430449235413819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37628931045874043118724371 + (122135956904758847499289 : Int) * 9) * (4180992338430449235413819 : Int) = (478125366148356453657012 : Int) * 9 * 37628931045874043118724371 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G039082P07LogY ^ 2) * q11EdgeS004G039082P07LogH5)) = N3.frac (478125366148356453657012) (4180992338430449235413819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4180992338430449235413819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4180992338430449235413819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (478125366148356453657012 : Int) * 4180992338430449235413819 = (478125366148356453657012 : Int) * 4180992338430449235413819 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G039082P07LogY ^ 2) * q11EdgeS004G039082P07LogH5)) = q11EdgeS004G039082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082P07LogY ^ 2) 4 1 q11EdgeS004G039082P07LogH5 q11EdgeS004G039082P07LogH4 q11EdgeS004G039082P07LogH5_exact hBridge32
theorem q11EdgeS004G039082P07LogH3_exact : hsum (q11EdgeS004G039082P07LogY ^ 2) 3 3 = q11EdgeS004G039082P07LogH3 := by
  have hBridge1 : q11EdgeS004G039082P07LogY = N3.frac (-349479551483) (1849543704069) := rfl
  have hInt2 : (1849543704069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849543704069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3420811913261276647156761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349479551483 : Int) * (-349479551483 : Int) * (3420811913261276647156761 : Int) = (122135956904758847499289 : Int) * 1849543704069 * 1849543704069 := rfl
  have hBridge6 : (q11EdgeS004G039082P07LogY * q11EdgeS004G039082P07LogY) = N3.frac (122135956904758847499289) (3420811913261276647156761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P07LogY ^ 2) = (q11EdgeS004G039082P07LogY * q11EdgeS004G039082P07LogY) := pow_two q11EdgeS004G039082P07LogY
  have hBridge8 : (q11EdgeS004G039082P07LogY ^ 2) = N3.frac (122135956904758847499289) (3420811913261276647156761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P07LogH3 = N3.frac (4903720831453926028715888979749799976734479243845) (33372239601299676294976609850820517522881063587271) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082P07LogH4 = N3.frac (478125366148356453657012) (4180992338430449235413819) := rfl
  have hInt19 : (3420811913261276647156761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4180992338430449235413819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4767462800185668042139515692974359646125866226753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122135956904758847499289 : Int) * (478125366148356453657012 : Int) * (4767462800185668042139515692974359646125866226753 : Int) = (19465433038322569510910469539348618658373288156 : Int) * 3420811913261276647156761 * 4180992338430449235413819 := rfl
  have hBridge23 : ((q11EdgeS004G039082P07LogY ^ 2) * q11EdgeS004G039082P07LogH4) = N3.frac (19465433038322569510910469539348618658373288156) (4767462800185668042139515692974359646125866226753) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4767462800185668042139515692974359646125866226753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33372239601299676294976609850820517522881063587271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4767462800185668042139515692974359646125866226753 + (19465433038322569510910469539348618658373288156 : Int) * 7) * (33372239601299676294976609850820517522881063587271 : Int) = (4903720831453926028715888979749799976734479243845 : Int) * 7 * 4767462800185668042139515692974359646125866226753 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G039082P07LogY ^ 2) * q11EdgeS004G039082P07LogH4)) = N3.frac (4903720831453926028715888979749799976734479243845) (33372239601299676294976609850820517522881063587271) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33372239601299676294976609850820517522881063587271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33372239601299676294976609850820517522881063587271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4903720831453926028715888979749799976734479243845 : Int) * 33372239601299676294976609850820517522881063587271 = (4903720831453926028715888979749799976734479243845 : Int) * 33372239601299676294976609850820517522881063587271 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G039082P07LogY ^ 2) * q11EdgeS004G039082P07LogH4)) = q11EdgeS004G039082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082P07LogY ^ 2) 3 2 q11EdgeS004G039082P07LogH4 q11EdgeS004G039082P07LogH3 q11EdgeS004G039082P07LogH4_exact hBridge32
theorem q11EdgeS004G039082P07LogH2_exact : hsum (q11EdgeS004G039082P07LogY ^ 2) 2 4 = q11EdgeS004G039082P07LogH2 := by
  have hBridge1 : q11EdgeS004G039082P07LogY = N3.frac (-349479551483) (1849543704069) := rfl
  have hInt2 : (1849543704069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849543704069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3420811913261276647156761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349479551483 : Int) * (-349479551483 : Int) * (3420811913261276647156761 : Int) = (122135956904758847499289 : Int) * 1849543704069 * 1849543704069 := rfl
  have hBridge6 : (q11EdgeS004G039082P07LogY * q11EdgeS004G039082P07LogY) = N3.frac (122135956904758847499289) (3420811913261276647156761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P07LogY ^ 2) = (q11EdgeS004G039082P07LogY * q11EdgeS004G039082P07LogY) := pow_two q11EdgeS004G039082P07LogY
  have hBridge8 : (q11EdgeS004G039082P07LogY ^ 2) = N3.frac (122135956904758847499289) (3420811913261276647156761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P07LogH2 = N3.frac (117154757981052814491014390303274600977109206999706628866755394438816820256) (570800774001678449120196754753580946440115878777273685903516585846705946155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082P07LogH3 = N3.frac (4903720831453926028715888979749799976734479243845) (33372239601299676294976609850820517522881063587271) := rfl
  have hInt19 : (3420811913261276647156761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33372239601299676294976609850820517522881063587271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (114160154800335689824039350950716189288023175755454737180703317169341189231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122135956904758847499289 : Int) * (4903720831453926028715888979749799976734479243845 : Int) * (114160154800335689824039350950716189288023175755454737180703317169341189231 : Int) = (598920636143424933395007870511682337817206248850378337210415453895126205 : Int) * 3420811913261276647156761 * 33372239601299676294976609850820517522881063587271 := rfl
  have hBridge23 : ((q11EdgeS004G039082P07LogY ^ 2) * q11EdgeS004G039082P07LogH3) = N3.frac (598920636143424933395007870511682337817206248850378337210415453895126205) (114160154800335689824039350950716189288023175755454737180703317169341189231) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (114160154800335689824039350950716189288023175755454737180703317169341189231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (570800774001678449120196754753580946440115878777273685903516585846705946155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 114160154800335689824039350950716189288023175755454737180703317169341189231 + (598920636143424933395007870511682337817206248850378337210415453895126205 : Int) * 5) * (570800774001678449120196754753580946440115878777273685903516585846705946155 : Int) = (117154757981052814491014390303274600977109206999706628866755394438816820256 : Int) * 5 * 114160154800335689824039350950716189288023175755454737180703317169341189231 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G039082P07LogY ^ 2) * q11EdgeS004G039082P07LogH3)) = N3.frac (117154757981052814491014390303274600977109206999706628866755394438816820256) (570800774001678449120196754753580946440115878777273685903516585846705946155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (570800774001678449120196754753580946440115878777273685903516585846705946155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (570800774001678449120196754753580946440115878777273685903516585846705946155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (117154757981052814491014390303274600977109206999706628866755394438816820256 : Int) * 570800774001678449120196754753580946440115878777273685903516585846705946155 = (117154757981052814491014390303274600977109206999706628866755394438816820256 : Int) * 570800774001678449120196754753580946440115878777273685903516585846705946155 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G039082P07LogY ^ 2) * q11EdgeS004G039082P07LogH3)) = q11EdgeS004G039082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082P07LogY ^ 2) 2 3 q11EdgeS004G039082P07LogH3 q11EdgeS004G039082P07LogH2 q11EdgeS004G039082P07LogH3_exact hBridge32
theorem q11EdgeS004G039082P07LogH1_exact : hsum (q11EdgeS004G039082P07LogY ^ 2) 1 5 = q11EdgeS004G039082P07LogH1 := by
  have hBridge1 : q11EdgeS004G039082P07LogY = N3.frac (-349479551483) (1849543704069) := rfl
  have hInt2 : (1849543704069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849543704069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3420811913261276647156761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349479551483 : Int) * (-349479551483 : Int) * (3420811913261276647156761 : Int) = (122135956904758847499289 : Int) * 1849543704069 * 1849543704069 := rfl
  have hBridge6 : (q11EdgeS004G039082P07LogY * q11EdgeS004G039082P07LogY) = N3.frac (122135956904758847499289) (3420811913261276647156761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P07LogY ^ 2) = (q11EdgeS004G039082P07LogY * q11EdgeS004G039082P07LogY) := pow_two q11EdgeS004G039082P07LogY
  have hBridge8 : (q11EdgeS004G039082P07LogY ^ 2) = N3.frac (122135956904758847499289) (3420811913261276647156761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P07LogH1 = N3.frac (665176171073194396918138185297561625118791040545426420682728224171596050091193175087406020570865969) (1952602087803699233171376045256551304416991443622647864243453239184705071749796693635256413110203955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082P07LogH2 = N3.frac (117154757981052814491014390303274600977109206999706628866755394438816820256) (570800774001678449120196754753580946440115878777273685903516585846705946155) := rfl
  have hInt19 : (3420811913261276647156761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (570800774001678449120196754753580946440115878777273685903516585846705946155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1952602087803699233171376045256551304416991443622647864243453239184705071749796693635256413110203955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122135956904758847499289 : Int) * (117154757981052814491014390303274600977109206999706628866755394438816820256 : Int) * (1952602087803699233171376045256551304416991443622647864243453239184705071749796693635256413110203955 : Int) = (14308808471961319194346170212044523646460559337877132601577144443361026174594277208987216200797984 : Int) * 3420811913261276647156761 * 570800774001678449120196754753580946440115878777273685903516585846705946155 := rfl
  have hBridge23 : ((q11EdgeS004G039082P07LogY ^ 2) * q11EdgeS004G039082P07LogH2) = N3.frac (14308808471961319194346170212044523646460559337877132601577144443361026174594277208987216200797984) (1952602087803699233171376045256551304416991443622647864243453239184705071749796693635256413110203955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1952602087803699233171376045256551304416991443622647864243453239184705071749796693635256413110203955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1952602087803699233171376045256551304416991443622647864243453239184705071749796693635256413110203955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1952602087803699233171376045256551304416991443622647864243453239184705071749796693635256413110203955 + (14308808471961319194346170212044523646460559337877132601577144443361026174594277208987216200797984 : Int) * 3) * (1952602087803699233171376045256551304416991443622647864243453239184705071749796693635256413110203955 : Int) = (665176171073194396918138185297561625118791040545426420682728224171596050091193175087406020570865969 : Int) * 3 * 1952602087803699233171376045256551304416991443622647864243453239184705071749796693635256413110203955 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G039082P07LogY ^ 2) * q11EdgeS004G039082P07LogH2)) = N3.frac (665176171073194396918138185297561625118791040545426420682728224171596050091193175087406020570865969) (1952602087803699233171376045256551304416991443622647864243453239184705071749796693635256413110203955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1952602087803699233171376045256551304416991443622647864243453239184705071749796693635256413110203955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1952602087803699233171376045256551304416991443622647864243453239184705071749796693635256413110203955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (665176171073194396918138185297561625118791040545426420682728224171596050091193175087406020570865969 : Int) * 1952602087803699233171376045256551304416991443622647864243453239184705071749796693635256413110203955 = (665176171073194396918138185297561625118791040545426420682728224171596050091193175087406020570865969 : Int) * 1952602087803699233171376045256551304416991443622647864243453239184705071749796693635256413110203955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G039082P07LogY ^ 2) * q11EdgeS004G039082P07LogH2)) = q11EdgeS004G039082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082P07LogY ^ 2) 1 4 q11EdgeS004G039082P07LogH2 q11EdgeS004G039082P07LogH1 q11EdgeS004G039082P07LogH2_exact hBridge32
theorem q11EdgeS004G039082P07LogH0_exact : hsum (q11EdgeS004G039082P07LogY ^ 2) 0 6 = q11EdgeS004G039082P07LogH0 := by
  have hBridge1 : q11EdgeS004G039082P07LogY = N3.frac (-349479551483) (1849543704069) := rfl
  have hInt2 : (1849543704069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849543704069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3420811913261276647156761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349479551483 : Int) * (-349479551483 : Int) * (3420811913261276647156761 : Int) = (122135956904758847499289 : Int) * 1849543704069 * 1849543704069 := rfl
  have hBridge6 : (q11EdgeS004G039082P07LogY * q11EdgeS004G039082P07LogY) = N3.frac (122135956904758847499289) (3420811913261276647156761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P07LogY ^ 2) = (q11EdgeS004G039082P07LogY * q11EdgeS004G039082P07LogY) := pow_two q11EdgeS004G039082P07LogY
  have hBridge8 : (q11EdgeS004G039082P07LogY ^ 2) = N3.frac (122135956904758847499289) (3420811913261276647156761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P07LogH0 = N3.frac (6760726411982003838599863453385023897129415571349640027296628039476955817411182243342661189657221712677805480932892408985796) (6679484483817735669034249931942121848417263909795431743857138535786448072715361012974011269574310987217353276424107567189755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082P07LogH1 = N3.frac (665176171073194396918138185297561625118791040545426420682728224171596050091193175087406020570865969) (1952602087803699233171376045256551304416991443622647864243453239184705071749796693635256413110203955) := rfl
  have hInt19 : (3420811913261276647156761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1952602087803699233171376045256551304416991443622647864243453239184705071749796693635256413110203955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6679484483817735669034249931942121848417263909795431743857138535786448072715361012974011269574310987217353276424107567189755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122135956904758847499289 : Int) * (665176171073194396918138185297561625118791040545426420682728224171596050091193175087406020570865969 : Int) * (6679484483817735669034249931942121848417263909795431743857138535786448072715361012974011269574310987217353276424107567189755 : Int) = (81241928164268169565613521442902048712151661554208283439489503690507744695821230368649920082910725460452204508784841796041 : Int) * 3420811913261276647156761 * 1952602087803699233171376045256551304416991443622647864243453239184705071749796693635256413110203955 := rfl
  have hBridge23 : ((q11EdgeS004G039082P07LogY ^ 2) * q11EdgeS004G039082P07LogH1) = N3.frac (81241928164268169565613521442902048712151661554208283439489503690507744695821230368649920082910725460452204508784841796041) (6679484483817735669034249931942121848417263909795431743857138535786448072715361012974011269574310987217353276424107567189755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6679484483817735669034249931942121848417263909795431743857138535786448072715361012974011269574310987217353276424107567189755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6679484483817735669034249931942121848417263909795431743857138535786448072715361012974011269574310987217353276424107567189755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6679484483817735669034249931942121848417263909795431743857138535786448072715361012974011269574310987217353276424107567189755 + (81241928164268169565613521442902048712151661554208283439489503690507744695821230368649920082910725460452204508784841796041 : Int) * 1) * (6679484483817735669034249931942121848417263909795431743857138535786448072715361012974011269574310987217353276424107567189755 : Int) = (6760726411982003838599863453385023897129415571349640027296628039476955817411182243342661189657221712677805480932892408985796 : Int) * 1 * 6679484483817735669034249931942121848417263909795431743857138535786448072715361012974011269574310987217353276424107567189755 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G039082P07LogY ^ 2) * q11EdgeS004G039082P07LogH1)) = N3.frac (6760726411982003838599863453385023897129415571349640027296628039476955817411182243342661189657221712677805480932892408985796) (6679484483817735669034249931942121848417263909795431743857138535786448072715361012974011269574310987217353276424107567189755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6679484483817735669034249931942121848417263909795431743857138535786448072715361012974011269574310987217353276424107567189755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6679484483817735669034249931942121848417263909795431743857138535786448072715361012974011269574310987217353276424107567189755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6760726411982003838599863453385023897129415571349640027296628039476955817411182243342661189657221712677805480932892408985796 : Int) * 6679484483817735669034249931942121848417263909795431743857138535786448072715361012974011269574310987217353276424107567189755 = (6760726411982003838599863453385023897129415571349640027296628039476955817411182243342661189657221712677805480932892408985796 : Int) * 6679484483817735669034249931942121848417263909795431743857138535786448072715361012974011269574310987217353276424107567189755 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G039082P07LogY ^ 2) * q11EdgeS004G039082P07LogH1)) = q11EdgeS004G039082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082P07LogY ^ 2) 0 5 q11EdgeS004G039082P07LogH1 q11EdgeS004G039082P07LogH0 q11EdgeS004G039082P07LogH1_exact hBridge32
theorem q11EdgeS004G039082P07LogP0_exact : (q11EdgeS004G039082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G039082P07LogP0 := by
  have hBridge1 : q11EdgeS004G039082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G039082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G039082P07LogP1_exact : (q11EdgeS004G039082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G039082P07LogP1 := by
  have hBridge1 : q11EdgeS004G039082P07LogP1 = N3.frac (122135956904758847499289) (3420811913261276647156761) := rfl
  have hBridge2 : q11EdgeS004G039082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G039082P07LogY = N3.frac (-349479551483) (1849543704069) := rfl
  have hInt4 : (1849543704069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849543704069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3420811913261276647156761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349479551483 : Int) * (-349479551483 : Int) * (3420811913261276647156761 : Int) = (122135956904758847499289 : Int) * 1849543704069 * 1849543704069 := rfl
  have hBridge8 : (q11EdgeS004G039082P07LogY * q11EdgeS004G039082P07LogY) = N3.frac (122135956904758847499289) (3420811913261276647156761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P07LogY ^ 2) = (q11EdgeS004G039082P07LogY * q11EdgeS004G039082P07LogY) := pow_two q11EdgeS004G039082P07LogY
  have hBridge10 : (q11EdgeS004G039082P07LogY ^ 2) = N3.frac (122135956904758847499289) (3420811913261276647156761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3420811913261276647156761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3420811913261276647156761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (122135956904758847499289 : Int) * (3420811913261276647156761 : Int) = (122135956904758847499289 : Int) * 1 * 3420811913261276647156761 := rfl
  have hBridge15 : (q11EdgeS004G039082P07LogP0 * (q11EdgeS004G039082P07LogY ^ 2)) = N3.frac (122135956904758847499289) (3420811913261276647156761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3420811913261276647156761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3420811913261276647156761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (122135956904758847499289 : Int) * 3420811913261276647156761 = (122135956904758847499289 : Int) * 3420811913261276647156761 := rfl
  have hBridge19 : (q11EdgeS004G039082P07LogP0 * (q11EdgeS004G039082P07LogY ^ 2)) = q11EdgeS004G039082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P07LogY ^ 2) 0 q11EdgeS004G039082P07LogP0 q11EdgeS004G039082P07LogP1 q11EdgeS004G039082P07LogP0_exact hBridge19
theorem q11EdgeS004G039082P07LogP2_exact : (q11EdgeS004G039082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G039082P07LogP2 := by
  have hBridge1 : q11EdgeS004G039082P07LogP2 = N3.frac (14917191969041110396156314798809689168855505521) (11701954145910276103433356700937064585945308011121) := rfl
  have hBridge2 : q11EdgeS004G039082P07LogP1 = N3.frac (122135956904758847499289) (3420811913261276647156761) := rfl
  have hBridge3 : q11EdgeS004G039082P07LogY = N3.frac (-349479551483) (1849543704069) := rfl
  have hInt4 : (1849543704069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849543704069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3420811913261276647156761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349479551483 : Int) * (-349479551483 : Int) * (3420811913261276647156761 : Int) = (122135956904758847499289 : Int) * 1849543704069 * 1849543704069 := rfl
  have hBridge8 : (q11EdgeS004G039082P07LogY * q11EdgeS004G039082P07LogY) = N3.frac (122135956904758847499289) (3420811913261276647156761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P07LogY ^ 2) = (q11EdgeS004G039082P07LogY * q11EdgeS004G039082P07LogY) := pow_two q11EdgeS004G039082P07LogY
  have hBridge10 : (q11EdgeS004G039082P07LogY ^ 2) = N3.frac (122135956904758847499289) (3420811913261276647156761) := hBridge9.trans hBridge8
  have hInt11 : (3420811913261276647156761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3420811913261276647156761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11701954145910276103433356700937064585945308011121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (122135956904758847499289 : Int) * (122135956904758847499289 : Int) * (11701954145910276103433356700937064585945308011121 : Int) = (14917191969041110396156314798809689168855505521 : Int) * 3420811913261276647156761 * 3420811913261276647156761 := rfl
  have hBridge15 : (q11EdgeS004G039082P07LogP1 * (q11EdgeS004G039082P07LogY ^ 2)) = N3.frac (14917191969041110396156314798809689168855505521) (11701954145910276103433356700937064585945308011121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11701954145910276103433356700937064585945308011121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11701954145910276103433356700937064585945308011121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14917191969041110396156314798809689168855505521 : Int) * 11701954145910276103433356700937064585945308011121 = (14917191969041110396156314798809689168855505521 : Int) * 11701954145910276103433356700937064585945308011121 := rfl
  have hBridge19 : (q11EdgeS004G039082P07LogP1 * (q11EdgeS004G039082P07LogY ^ 2)) = q11EdgeS004G039082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P07LogY ^ 2) 1 q11EdgeS004G039082P07LogP1 q11EdgeS004G039082P07LogP2 q11EdgeS004G039082P07LogP1_exact hBridge19
theorem q11EdgeS004G039082P07LogP3_exact : (q11EdgeS004G039082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G039082P07LogP3 := by
  have hBridge1 : q11EdgeS004G039082P07LogP3 = N3.frac (1821925515470819835371374832046236626427594197095599456210790783074569) (40030184150767060068169642541160222217878256433730881868558306020418339081) := rfl
  have hBridge2 : q11EdgeS004G039082P07LogP2 = N3.frac (14917191969041110396156314798809689168855505521) (11701954145910276103433356700937064585945308011121) := rfl
  have hBridge3 : q11EdgeS004G039082P07LogY = N3.frac (-349479551483) (1849543704069) := rfl
  have hInt4 : (1849543704069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849543704069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3420811913261276647156761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349479551483 : Int) * (-349479551483 : Int) * (3420811913261276647156761 : Int) = (122135956904758847499289 : Int) * 1849543704069 * 1849543704069 := rfl
  have hBridge8 : (q11EdgeS004G039082P07LogY * q11EdgeS004G039082P07LogY) = N3.frac (122135956904758847499289) (3420811913261276647156761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P07LogY ^ 2) = (q11EdgeS004G039082P07LogY * q11EdgeS004G039082P07LogY) := pow_two q11EdgeS004G039082P07LogY
  have hBridge10 : (q11EdgeS004G039082P07LogY ^ 2) = N3.frac (122135956904758847499289) (3420811913261276647156761) := hBridge9.trans hBridge8
  have hInt11 : (11701954145910276103433356700937064585945308011121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3420811913261276647156761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40030184150767060068169642541160222217878256433730881868558306020418339081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14917191969041110396156314798809689168855505521 : Int) * (122135956904758847499289 : Int) * (40030184150767060068169642541160222217878256433730881868558306020418339081 : Int) = (1821925515470819835371374832046236626427594197095599456210790783074569 : Int) * 11701954145910276103433356700937064585945308011121 * 3420811913261276647156761 := rfl
  have hBridge15 : (q11EdgeS004G039082P07LogP2 * (q11EdgeS004G039082P07LogY ^ 2)) = N3.frac (1821925515470819835371374832046236626427594197095599456210790783074569) (40030184150767060068169642541160222217878256433730881868558306020418339081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40030184150767060068169642541160222217878256433730881868558306020418339081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40030184150767060068169642541160222217878256433730881868558306020418339081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1821925515470819835371374832046236626427594197095599456210790783074569 : Int) * 40030184150767060068169642541160222217878256433730881868558306020418339081 = (1821925515470819835371374832046236626427594197095599456210790783074569 : Int) * 40030184150767060068169642541160222217878256433730881868558306020418339081 := rfl
  have hBridge19 : (q11EdgeS004G039082P07LogP2 * (q11EdgeS004G039082P07LogY ^ 2)) = q11EdgeS004G039082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P07LogY ^ 2) 2 q11EdgeS004G039082P07LogP2 q11EdgeS004G039082P07LogP3 q11EdgeS004G039082P07LogP2_exact hBridge19
theorem q11EdgeS004G039082P07LogP4_exact : (q11EdgeS004G039082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G039082P07LogP4 := by
  have hBridge1 : q11EdgeS004G039082P07LogP4 = N3.frac (222522616241224600303772465235551621200659151375656756697897461655567918847767682752461481441) (136935730832986699469161436940069831738334464877432447622268149241524771265570157735459540659676641) := rfl
  have hBridge2 : q11EdgeS004G039082P07LogP3 = N3.frac (1821925515470819835371374832046236626427594197095599456210790783074569) (40030184150767060068169642541160222217878256433730881868558306020418339081) := rfl
  have hBridge3 : q11EdgeS004G039082P07LogY = N3.frac (-349479551483) (1849543704069) := rfl
  have hInt4 : (1849543704069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849543704069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3420811913261276647156761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349479551483 : Int) * (-349479551483 : Int) * (3420811913261276647156761 : Int) = (122135956904758847499289 : Int) * 1849543704069 * 1849543704069 := rfl
  have hBridge8 : (q11EdgeS004G039082P07LogY * q11EdgeS004G039082P07LogY) = N3.frac (122135956904758847499289) (3420811913261276647156761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P07LogY ^ 2) = (q11EdgeS004G039082P07LogY * q11EdgeS004G039082P07LogY) := pow_two q11EdgeS004G039082P07LogY
  have hBridge10 : (q11EdgeS004G039082P07LogY ^ 2) = N3.frac (122135956904758847499289) (3420811913261276647156761) := hBridge9.trans hBridge8
  have hInt11 : (40030184150767060068169642541160222217878256433730881868558306020418339081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3420811913261276647156761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (136935730832986699469161436940069831738334464877432447622268149241524771265570157735459540659676641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1821925515470819835371374832046236626427594197095599456210790783074569 : Int) * (122135956904758847499289 : Int) * (136935730832986699469161436940069831738334464877432447622268149241524771265570157735459540659676641 : Int) = (222522616241224600303772465235551621200659151375656756697897461655567918847767682752461481441 : Int) * 40030184150767060068169642541160222217878256433730881868558306020418339081 * 3420811913261276647156761 := rfl
  have hBridge15 : (q11EdgeS004G039082P07LogP3 * (q11EdgeS004G039082P07LogY ^ 2)) = N3.frac (222522616241224600303772465235551621200659151375656756697897461655567918847767682752461481441) (136935730832986699469161436940069831738334464877432447622268149241524771265570157735459540659676641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (136935730832986699469161436940069831738334464877432447622268149241524771265570157735459540659676641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (136935730832986699469161436940069831738334464877432447622268149241524771265570157735459540659676641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (222522616241224600303772465235551621200659151375656756697897461655567918847767682752461481441 : Int) * 136935730832986699469161436940069831738334464877432447622268149241524771265570157735459540659676641 = (222522616241224600303772465235551621200659151375656756697897461655567918847767682752461481441 : Int) * 136935730832986699469161436940069831738334464877432447622268149241524771265570157735459540659676641 := rfl
  have hBridge19 : (q11EdgeS004G039082P07LogP3 * (q11EdgeS004G039082P07LogY ^ 2)) = q11EdgeS004G039082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P07LogY ^ 2) 3 q11EdgeS004G039082P07LogP3 q11EdgeS004G039082P07LogP4 q11EdgeS004G039082P07LogP3_exact hBridge19
theorem q11EdgeS004G039082P07LogP5_exact : (q11EdgeS004G039082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G039082P07LogP5 := by
  have hBridge1 : q11EdgeS004G039082P07LogP5 = N3.frac (27178012667572398981756078227362677300627891884897015943450687758225651618057391518319302193534707510264799134195449) (468431379384620423542661683538798155603288637829809498919851273938270384320298045065709881242873757545113086918054296919801) := rfl
  have hBridge2 : q11EdgeS004G039082P07LogP4 = N3.frac (222522616241224600303772465235551621200659151375656756697897461655567918847767682752461481441) (136935730832986699469161436940069831738334464877432447622268149241524771265570157735459540659676641) := rfl
  have hBridge3 : q11EdgeS004G039082P07LogY = N3.frac (-349479551483) (1849543704069) := rfl
  have hInt4 : (1849543704069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849543704069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3420811913261276647156761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349479551483 : Int) * (-349479551483 : Int) * (3420811913261276647156761 : Int) = (122135956904758847499289 : Int) * 1849543704069 * 1849543704069 := rfl
  have hBridge8 : (q11EdgeS004G039082P07LogY * q11EdgeS004G039082P07LogY) = N3.frac (122135956904758847499289) (3420811913261276647156761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P07LogY ^ 2) = (q11EdgeS004G039082P07LogY * q11EdgeS004G039082P07LogY) := pow_two q11EdgeS004G039082P07LogY
  have hBridge10 : (q11EdgeS004G039082P07LogY ^ 2) = N3.frac (122135956904758847499289) (3420811913261276647156761) := hBridge9.trans hBridge8
  have hInt11 : (136935730832986699469161436940069831738334464877432447622268149241524771265570157735459540659676641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3420811913261276647156761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (468431379384620423542661683538798155603288637829809498919851273938270384320298045065709881242873757545113086918054296919801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (222522616241224600303772465235551621200659151375656756697897461655567918847767682752461481441 : Int) * (122135956904758847499289 : Int) * (468431379384620423542661683538798155603288637829809498919851273938270384320298045065709881242873757545113086918054296919801 : Int) = (27178012667572398981756078227362677300627891884897015943450687758225651618057391518319302193534707510264799134195449 : Int) * 136935730832986699469161436940069831738334464877432447622268149241524771265570157735459540659676641 * 3420811913261276647156761 := rfl
  have hBridge15 : (q11EdgeS004G039082P07LogP4 * (q11EdgeS004G039082P07LogY ^ 2)) = N3.frac (27178012667572398981756078227362677300627891884897015943450687758225651618057391518319302193534707510264799134195449) (468431379384620423542661683538798155603288637829809498919851273938270384320298045065709881242873757545113086918054296919801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (468431379384620423542661683538798155603288637829809498919851273938270384320298045065709881242873757545113086918054296919801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (468431379384620423542661683538798155603288637829809498919851273938270384320298045065709881242873757545113086918054296919801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27178012667572398981756078227362677300627891884897015943450687758225651618057391518319302193534707510264799134195449 : Int) * 468431379384620423542661683538798155603288637829809498919851273938270384320298045065709881242873757545113086918054296919801 = (27178012667572398981756078227362677300627891884897015943450687758225651618057391518319302193534707510264799134195449 : Int) * 468431379384620423542661683538798155603288637829809498919851273938270384320298045065709881242873757545113086918054296919801 := rfl
  have hBridge19 : (q11EdgeS004G039082P07LogP4 * (q11EdgeS004G039082P07LogY ^ 2)) = q11EdgeS004G039082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P07LogY ^ 2) 4 q11EdgeS004G039082P07LogP4 q11EdgeS004G039082P07LogP5 q11EdgeS004G039082P07LogP4_exact hBridge19
theorem q11EdgeS004G039082P07LogP6_exact : (q11EdgeS004G039082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G039082P07LogP6 := by
  have hBridge1 : q11EdgeS004G039082P07LogP6 = N3.frac (3319412583923612567284085931646884838264157283037386628373872058263794474973192139850236787330666705203729949780104361898118004800614535761) (1602415643144322334066473069872815716735520938944791855561484982757629386751408536819837280529295610453848477370676825376392729470822142826691924561) := rfl
  have hBridge2 : q11EdgeS004G039082P07LogP5 = N3.frac (27178012667572398981756078227362677300627891884897015943450687758225651618057391518319302193534707510264799134195449) (468431379384620423542661683538798155603288637829809498919851273938270384320298045065709881242873757545113086918054296919801) := rfl
  have hBridge3 : q11EdgeS004G039082P07LogY = N3.frac (-349479551483) (1849543704069) := rfl
  have hInt4 : (1849543704069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849543704069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3420811913261276647156761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349479551483 : Int) * (-349479551483 : Int) * (3420811913261276647156761 : Int) = (122135956904758847499289 : Int) * 1849543704069 * 1849543704069 := rfl
  have hBridge8 : (q11EdgeS004G039082P07LogY * q11EdgeS004G039082P07LogY) = N3.frac (122135956904758847499289) (3420811913261276647156761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P07LogY ^ 2) = (q11EdgeS004G039082P07LogY * q11EdgeS004G039082P07LogY) := pow_two q11EdgeS004G039082P07LogY
  have hBridge10 : (q11EdgeS004G039082P07LogY ^ 2) = N3.frac (122135956904758847499289) (3420811913261276647156761) := hBridge9.trans hBridge8
  have hInt11 : (468431379384620423542661683538798155603288637829809498919851273938270384320298045065709881242873757545113086918054296919801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3420811913261276647156761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1602415643144322334066473069872815716735520938944791855561484982757629386751408536819837280529295610453848477370676825376392729470822142826691924561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27178012667572398981756078227362677300627891884897015943450687758225651618057391518319302193534707510264799134195449 : Int) * (122135956904758847499289 : Int) * (1602415643144322334066473069872815716735520938944791855561484982757629386751408536819837280529295610453848477370676825376392729470822142826691924561 : Int) = (3319412583923612567284085931646884838264157283037386628373872058263794474973192139850236787330666705203729949780104361898118004800614535761 : Int) * 468431379384620423542661683538798155603288637829809498919851273938270384320298045065709881242873757545113086918054296919801 * 3420811913261276647156761 := rfl
  have hBridge15 : (q11EdgeS004G039082P07LogP5 * (q11EdgeS004G039082P07LogY ^ 2)) = N3.frac (3319412583923612567284085931646884838264157283037386628373872058263794474973192139850236787330666705203729949780104361898118004800614535761) (1602415643144322334066473069872815716735520938944791855561484982757629386751408536819837280529295610453848477370676825376392729470822142826691924561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1602415643144322334066473069872815716735520938944791855561484982757629386751408536819837280529295610453848477370676825376392729470822142826691924561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1602415643144322334066473069872815716735520938944791855561484982757629386751408536819837280529295610453848477370676825376392729470822142826691924561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3319412583923612567284085931646884838264157283037386628373872058263794474973192139850236787330666705203729949780104361898118004800614535761 : Int) * 1602415643144322334066473069872815716735520938944791855561484982757629386751408536819837280529295610453848477370676825376392729470822142826691924561 = (3319412583923612567284085931646884838264157283037386628373872058263794474973192139850236787330666705203729949780104361898118004800614535761 : Int) * 1602415643144322334066473069872815716735520938944791855561484982757629386751408536819837280529295610453848477370676825376392729470822142826691924561 := rfl
  have hBridge19 : (q11EdgeS004G039082P07LogP5 * (q11EdgeS004G039082P07LogY ^ 2)) = q11EdgeS004G039082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P07LogY ^ 2) 5 q11EdgeS004G039082P07LogP5 q11EdgeS004G039082P07LogP6 q11EdgeS004G039082P07LogP5_exact hBridge19
def q11EdgeS004G039082P07LogPositive : QI := ⟨((170777118195 : Rat) / 549755813888), ((170777119089 : Rat) / 549755813888)⟩
theorem q11EdgeS004G039082P07LogPositive_exact : logPos q11EdgeS004G039082P07LogArgument q11EdgeS004G039082P07LogK = q11EdgeS004G039082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G039082P07LogArgument q11EdgeS004G039082P07LogK q11EdgeS004G039082P07LogDown q11EdgeS004G039082P07LogUp q11EdgeS004G039082P07LogY q11EdgeS004G039082P07LogH0 q11EdgeS004G039082P07LogP6 q11EdgeS004G039082P07LogPositive
    q11EdgeS004G039082P07LogDown_exact q11EdgeS004G039082P07LogUp_exact q11EdgeS004G039082P07LogY_exact q11EdgeS004G039082P07LogH0_exact q11EdgeS004G039082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082P07LogDown = N3.frac (750032076293) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G039082P07LogUp = N3.frac (375016038147) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G039082P07LogY = N3.frac (-349479551483) (1849543704069) := rfl
  have hBridge7 : q11EdgeS004G039082P07LogH0 = N3.frac (6760726411982003838599863453385023897129415571349640027296628039476955817411182243342661189657221712677805480932892408985796) (6679484483817735669034249931942121848417263909795431743857138535786448072715361012974011269574310987217353276424107567189755) := rfl
  have hBridge8 : q11EdgeS004G039082P07LogP6 = N3.frac (3319412583923612567284085931646884838264157283037386628373872058263794474973192139850236787330666705203729949780104361898118004800614535761) (1602415643144322334066473069872815716735520938944791855561484982757629386751408536819837280529295610453848477370676825376392729470822142826691924561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (750032076293 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 750032076292 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G039082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1849543704069 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1849543704068 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-349479551483 : Int) * 1 < (0 : Int) * 1849543704069 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 349479551482 rfl
  have hBridge16 : q11EdgeS004G039082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G039082P07LogY) = N3.frac (349479551483) (1849543704069) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-349479551483) (1849543704069))
  have hInt18 : (1849543704069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6679484483817735669034249931942121848417263909795431743857138535786448072715361012974011269574310987217353276424107567189755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12353998473471667319581948483149343202444999236809355919588596044645746280382895062650504769161420424146507690071977160787831755688613095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-349479551483 : Int) * (6760726411982003838599863453385023897129415571349640027296628039476955817411182243342661189657221712677805480932892408985796 : Int) * (12353998473471667319581948483149343202444999236809355919588596044645746280382895062650504769161420424146507690071977160787831755688613095 : Int) = (-2362735634158742578581464602394041629678024885081188381713129444234688136983067612592166995241037042658528554365146347514251384997735468 : Int) * 1849543704069 * 6679484483817735669034249931942121848417263909795431743857138535786448072715361012974011269574310987217353276424107567189755 := rfl
  have hBridge22 : (q11EdgeS004G039082P07LogY * q11EdgeS004G039082P07LogH0) = N3.frac (-2362735634158742578581464602394041629678024885081188381713129444234688136983067612592166995241037042658528554365146347514251384997735468) (12353998473471667319581948483149343202444999236809355919588596044645746280382895062650504769161420424146507690071977160787831755688613095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (12353998473471667319581948483149343202444999236809355919588596044645746280382895062650504769161420424146507690071977160787831755688613095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12353998473471667319581948483149343202444999236809355919588596044645746280382895062650504769161420424146507690071977160787831755688613095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2362735634158742578581464602394041629678024885081188381713129444234688136983067612592166995241037042658528554365146347514251384997735468 : Int) * (12353998473471667319581948483149343202444999236809355919588596044645746280382895062650504769161420424146507690071977160787831755688613095 : Int) = (-4725471268317485157162929204788083259356049770162376763426258888469376273966135225184333990482074085317057108730292695028502769995470936 : Int) * 1 * 12353998473471667319581948483149343202444999236809355919588596044645746280382895062650504769161420424146507690071977160787831755688613095 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G039082P07LogY * q11EdgeS004G039082P07LogH0)) = N3.frac (-4725471268317485157162929204788083259356049770162376763426258888469376273966135225184333990482074085317057108730292695028502769995470936) (12353998473471667319581948483149343202444999236809355919588596044645746280382895062650504769161420424146507690071977160787831755688613095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1849543704069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1602415643144322334066473069872815716735520938944791855561484982757629386751408536819837280529295610453848477370676825376392729470822142826691924561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2963737764079258815696188224919405031461654470240259124831412572783664454041725100092829413548009256226273431012237341532191303975105444302383540074482256738709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (349479551483 : Int) * (3319412583923612567284085931646884838264157283037386628373872058263794474973192139850236787330666705203729949780104361898118004800614535761 : Int) * (2963737764079258815696188224919405031461654470240259124831412572783664454041725100092829413548009256226273431012237341532191303975105444302383540074482256738709 : Int) = (1160066821016650216347504510835583508810710683550873762804562408558056936811324657483641763227668256945960924987804986873086194859525608800524544083563 : Int) * 1849543704069 * 1602415643144322334066473069872815716735520938944791855561484982757629386751408536819837280529295610453848477370676825376392729470822142826691924561 := rfl
  have hBridge32 : ((-q11EdgeS004G039082P07LogY) * q11EdgeS004G039082P07LogP6) = N3.frac (1160066821016650216347504510835583508810710683550873762804562408558056936811324657483641763227668256945960924987804986873086194859525608800524544083563) (2963737764079258815696188224919405031461654470240259124831412572783664454041725100092829413548009256226273431012237341532191303975105444302383540074482256738709) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1849543704069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1849543704069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3420811913261276647156761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-349479551483 : Int) * (-349479551483 : Int) * (3420811913261276647156761 : Int) = (122135956904758847499289 : Int) * 1849543704069 * 1849543704069 := rfl
  have hBridge37 : (q11EdgeS004G039082P07LogY * q11EdgeS004G039082P07LogY) = N3.frac (122135956904758847499289) (3420811913261276647156761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G039082P07LogY ^ 2) = (q11EdgeS004G039082P07LogY * q11EdgeS004G039082P07LogY) := pow_two q11EdgeS004G039082P07LogY
  have hBridge39 : (q11EdgeS004G039082P07LogY ^ 2) = N3.frac (122135956904758847499289) (3420811913261276647156761) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3420811913261276647156761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3420811913261276647156761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3420811913261276647156761 - (122135956904758847499289 : Int) * 1) * (3420811913261276647156761 : Int) = (3298675956356517799657472 : Int) * 1 * 3420811913261276647156761 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G039082P07LogY ^ 2)) = N3.frac (3298675956356517799657472) (3420811913261276647156761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2963737764079258815696188224919405031461654470240259124831412572783664454041725100092829413548009256226273431012237341532191303975105444302383540074482256738709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3420811913261276647156761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2857921087509779366365936006370261575912457235534643328059444439204980091357049812780773059199677048046730874231973167162055270482964650526522292654125212499968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3298675956356517799657472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1160066821016650216347504510835583508810710683550873762804562408558056936811324657483641763227668256945960924987804986873086194859525608800524544083563 : Int) * 3420811913261276647156761 * (2857921087509779366365936006370261575912457235534643328059444439204980091357049812780773059199677048046730874231973167162055270482964650526522292654125212499968 : Int) = (1160066821016650216347504510835583508810710683550873762804562408558056936811324657483641763227668256945960924987804986873086194859525608800524544083563 : Int) * 2963737764079258815696188224919405031461654470240259124831412572783664454041725100092829413548009256226273431012237341532191303975105444302383540074482256738709 * (3298675956356517799657472 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G039082P07LogY) * q11EdgeS004G039082P07LogP6) / ((1 : Rat) - (q11EdgeS004G039082P07LogY ^ 2))) = N3.frac (1160066821016650216347504510835583508810710683550873762804562408558056936811324657483641763227668256945960924987804986873086194859525608800524544083563) (2857921087509779366365936006370261575912457235534643328059444439204980091357049812780773059199677048046730874231973167162055270482964650526522292654125212499968) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2857921087509779366365936006370261575912457235534643328059444439204980091357049812780773059199677048046730874231973167162055270482964650526522292654125212499968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1428960543754889683182968003185130787956228617767321664029722219602490045678524906390386529599838524023365437115986583581027635241482325263261146327062606249984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1160066821016650216347504510835583508810710683550873762804562408558056936811324657483641763227668256945960924987804986873086194859525608800524544083563 : Int) * (1428960543754889683182968003185130787956228617767321664029722219602490045678524906390386529599838524023365437115986583581027635241482325263261146327062606249984 : Int) = (1160066821016650216347504510835583508810710683550873762804562408558056936811324657483641763227668256945960924987804986873086194859525608800524544083563 : Int) * 1 * 2857921087509779366365936006370261575912457235534643328059444439204980091357049812780773059199677048046730874231973167162055270482964650526522292654125212499968 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G039082P07LogY) * q11EdgeS004G039082P07LogP6) / ((1 : Rat) - (q11EdgeS004G039082P07LogY ^ 2)))) = N3.frac (1160066821016650216347504510835583508810710683550873762804562408558056936811324657483641763227668256945960924987804986873086194859525608800524544083563) (1428960543754889683182968003185130787956228617767321664029722219602490045678524906390386529599838524023365437115986583581027635241482325263261146327062606249984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G039082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G039082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G039082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G039082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((375016038147 : Int) * 1099511627776 - (750032076293 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G039082P07LogUp - q11EdgeS004G039082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (750032076293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (750032076293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (750032076293 : Int) = (1 : Int) * 1099511627776 * (750032076293 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G039082P07LogUp - q11EdgeS004G039082P07LogDown) / q11EdgeS004G039082P07LogDown) = N3.frac (1) (750032076293) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (12353998473471667319581948483149343202444999236809355919588596044645746280382895062650504769161420424146507690071977160787831755688613095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1428960543754889683182968003185130787956228617767321664029722219602490045678524906390386529599838524023365437115986583581027635241482325263261146327062606249984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (550149809345632528025442681226275353363148017840418840651443054546958667586232088960298813895937831748995693289654834678695639567970695226355541335919103406243840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4725471268317485157162929204788083259356049770162376763426258888469376273966135225184333990482074085317057108730292695028502769995470936 : Int) * 1428960543754889683182968003185130787956228617767321664029722219602490045678524906390386529599838524023365437115986583581027635241482325263261146327062606249984 - (1160066821016650216347504510835583508810710683550873762804562408558056936811324657483641763227668256945960924987804986873086194859525608800524544083563 : Int) * 12353998473471667319581948483149343202444999236809355919588596044645746280382895062650504769161420424146507690071977160787831755688613095) * (550149809345632528025442681226275353363148017840418840651443054546958667586232088960298813895937831748995693289654834678695639567970695226355541335919103406243840 : Int) = (-210435279592533497088223085192508773809122738846766794103194130810211526774896017709651835258256250666563540290808603859275869447249121951132131606288253243827947 : Int) * 12353998473471667319581948483149343202444999236809355919588596044645746280382895062650504769161420424146507690071977160787831755688613095 * 1428960543754889683182968003185130787956228617767321664029722219602490045678524906390386529599838524023365437115986583581027635241482325263261146327062606249984 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G039082P07LogY * q11EdgeS004G039082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G039082P07LogY) * q11EdgeS004G039082P07LogP6) / ((1 : Rat) - (q11EdgeS004G039082P07LogY ^ 2))))) = N3.frac (-210435279592533497088223085192508773809122738846766794103194130810211526774896017709651835258256250666563540290808603859275869447249121951132131606288253243827947) (550149809345632528025442681226275353363148017840418840651443054546958667586232088960298813895937831748995693289654834678695639567970695226355541335919103406243840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G039082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (550149809345632528025442681226275353363148017840418840651443054546958667586232088960298813895937831748995693289654834678695639567970695226355541335919103406243840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (52466374334872486879867809412601027809443284782449611725944810347267023810027321716337090863794120001697129563298686473722042042538709185252718099204931584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-210435279592533497088223085192508773809122738846766794103194130810211526774896017709651835258256250666563540290808603859275869447249121951132131606288253243827947 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 550149809345632528025442681226275353363148017840418840651443054546958667586232088960298813895937831748995693289654834678695639567970695226355541335919103406243840) * (52466374334872486879867809412601027809443284782449611725944810347267023810027321716337090863794120001697129563298686473722042042538709185252718099204931584000000000000000000000 : Int) = (16298247303102792763579105544463096186227004563453497288517622874932074572077802796990508569060007099276189878763966343851511593520965141631291645945335811322414491773760379653 : Int) * 550149809345632528025442681226275353363148017840418840651443054546958667586232088960298813895937831748995693289654834678695639567970695226355541335919103406243840 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G039082P07LogY * q11EdgeS004G039082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G039082P07LogY) * q11EdgeS004G039082P07LogP6) / ((1 : Rat) - (q11EdgeS004G039082P07LogY ^ 2))))) + ((q11EdgeS004G039082P07LogK : Rat) * L2.lo)) = N3.frac (16298247303102792763579105544463096186227004563453497288517622874932074572077802796990508569060007099276189878763966343851511593520965141631291645945335811322414491773760379653) (52466374334872486879867809412601027809443284782449611725944810347267023810027321716337090863794120001697129563298686473722042042538709185252718099204931584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (12353998473471667319581948483149343202444999236809355919588596044645746280382895062650504769161420424146507690071977160787831755688613095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1428960543754889683182968003185130787956228617767321664029722219602490045678524906390386529599838524023365437115986583581027635241482325263261146327062606249984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (550149809345632528025442681226275353363148017840418840651443054546958667586232088960298813895937831748995693289654834678695639567970695226355541335919103406243840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4725471268317485157162929204788083259356049770162376763426258888469376273966135225184333990482074085317057108730292695028502769995470936 : Int) * 1428960543754889683182968003185130787956228617767321664029722219602490045678524906390386529599838524023365437115986583581027635241482325263261146327062606249984 + (1160066821016650216347504510835583508810710683550873762804562408558056936811324657483641763227668256945960924987804986873086194859525608800524544083563 : Int) * 12353998473471667319581948483149343202444999236809355919588596044645746280382895062650504769161420424146507690071977160787831755688613095) * (550149809345632528025442681226275353363148017840418840651443054546958667586232088960298813895937831748995693289654834678695639567970695226355541335919103406243840 : Int) = (-210435278699282044905402418604930300465723437062519567769021333450698472185192176364931848995852092981258982442418691618666029554972751909297412829884354299484437 : Int) * 12353998473471667319581948483149343202444999236809355919588596044645746280382895062650504769161420424146507690071977160787831755688613095 * 1428960543754889683182968003185130787956228617767321664029722219602490045678524906390386529599838524023365437115986583581027635241482325263261146327062606249984 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G039082P07LogY * q11EdgeS004G039082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G039082P07LogY) * q11EdgeS004G039082P07LogP6) / ((1 : Rat) - (q11EdgeS004G039082P07LogY ^ 2))))) = N3.frac (-210435278699282044905402418604930300465723437062519567769021333450698472185192176364931848995852092981258982442418691618666029554972751909297412829884354299484437) (550149809345632528025442681226275353363148017840418840651443054546958667586232088960298813895937831748995693289654834678695639567970695226355541335919103406243840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (550149809345632528025442681226275353363148017840418840651443054546958667586232088960298813895937831748995693289654834678695639567970695226355541335919103406243840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (750032076293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (550149809345632528025442681226275353363148017840418840651443054546958667586232088960298813895937831748995693289654834678695639567970695226355541335919103406243840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-210435278699282044905402418604930300465723437062519567769021333450698472185192176364931848995852092981258982442418691618666029554972751909297412829884354299484437 : Int) * 750032076293 + (1 : Int) * 550149809345632528025442681226275353363148017840418840651443054546958667586232088960298813895937831748995693289654834678695639567970695226355541335919103406243840) * (550149809345632528025442681226275353363148017840418840651443054546958667586232088960298813895937831748995693289654834678695639567970695226355541335919103406243840 : Int) = (-210435278698548543196962529792158304752990638406142586351066665489016890260722248543182871906520451481273631319577796192351925523549083625594789039563303055841557 : Int) * 550149809345632528025442681226275353363148017840418840651443054546958667586232088960298813895937831748995693289654834678695639567970695226355541335919103406243840 * 750032076293 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G039082P07LogY * q11EdgeS004G039082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G039082P07LogY) * q11EdgeS004G039082P07LogP6) / ((1 : Rat) - (q11EdgeS004G039082P07LogY ^ 2))))) + ((q11EdgeS004G039082P07LogUp - q11EdgeS004G039082P07LogDown) / q11EdgeS004G039082P07LogDown)) = N3.frac (-210435278698548543196962529792158304752990638406142586351066665489016890260722248543182871906520451481273631319577796192351925523549083625594789039563303055841557) (550149809345632528025442681226275353363148017840418840651443054546958667586232088960298813895937831748995693289654834678695639567970695226355541335919103406243840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G039082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (550149809345632528025442681226275353363148017840418840651443054546958667586232088960298813895937831748995693289654834678695639567970695226355541335919103406243840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (52466374334872486879867809412601027809443284782449611725944810347267023810027321716337090863794120001697129563298686473722042042538709185252718099204931584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-210435278698548543196962529792158304752990638406142586351066665489016890260722248543182871906520451481273631319577796192351925523549083625594789039563303055841557 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 550149809345632528025442681226275353363148017840418840651443054546958667586232088960298813895937831748995693289654834678695639567970695226355541335919103406243840) * (52466374334872486879867809412601027809443284782449611725944810347267023810027321716337090863794120001697129563298686473722042042538709185252718099204931584000000000000000000000 : Int) = (16298247388359841741603655525551362709984704827607023890832630403145103990529609077223502841227406627231264931514243433797585089098748073933388795440739185347067501315836404987 : Int) * 550149809345632528025442681226275353363148017840418840651443054546958667586232088960298813895937831748995693289654834678695639567970695226355541335919103406243840 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G039082P07LogY * q11EdgeS004G039082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G039082P07LogY) * q11EdgeS004G039082P07LogP6) / ((1 : Rat) - (q11EdgeS004G039082P07LogY ^ 2))))) + ((q11EdgeS004G039082P07LogUp - q11EdgeS004G039082P07LogDown) / q11EdgeS004G039082P07LogDown)) + ((q11EdgeS004G039082P07LogK : Rat) * L2.hi)) = N3.frac (16298247388359841741603655525551362709984704827607023890832630403145103990529609077223502841227406627231264931514243433797585089098748073933388795440739185347067501315836404987) (52466374334872486879867809412601027809443284782449611725944810347267023810027321716337090863794120001697129563298686473722042042538709185252718099204931584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (52466374334872486879867809412601027809443284782449611725944810347267023810027321716337090863794120001697129563298686473722042042538709185252718099204931584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (341554236390 : Int) * 52466374334872486879867809412601027809443284782449611725944810347267023810027321716337090863794120001697129563298686473722042042538709185252718099204931584000000000000000000000 ≤ (16298247303102792763579105544463096186227004563453497288517622874932074572077802796990508569060007099276189878763966343851511593520965141631291645945335811322414491773760379653 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31087322660912556871727134495755854528450677070944191834499137316053297976180492971998760595590972951647701600100970479587325272304682104873774926740427244739036556845780041728 rfl
  have hInt115 : (16298247303102792763579105544463096186227004563453497288517622874932074572077802796990508569060007099276189878763966343851511593520965141631291645945335811322414491773760379653 : Int) * 1099511627776 < ((341554236390 : Int)+1) * 52466374334872486879867809412601027809443284782449611725944810347267023810027321716337090863794120001697129563298686473722042042538709185252718099204931584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21379051673959930008140674916845173280992607711505419891445673031213725833846828744338330268203147050049427963197715994134716770234027080378943172464504339260963443154219958271 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G039082P07LogY * q11EdgeS004G039082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G039082P07LogY) * q11EdgeS004G039082P07LogP6) / ((1 : Rat) - (q11EdgeS004G039082P07LogY ^ 2))))) + ((q11EdgeS004G039082P07LogK : Rat) * L2.lo))) = N3.frac (341554236390) 1099511627776 := root129_rdn_cert (341554236390 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (52466374334872486879867809412601027809443284782449611725944810347267023810027321716337090863794120001697129563298686473722042042538709185252718099204931584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((341554238178 : Int)-1) * 52466374334872486879867809412601027809443284782449611725944810347267023810027321716337090863794120001697129563298686473722042042538709185252718099204931584000000000000000000000 < (16298247388359841741603655525551362709984704827607023890832630403145103990529609077223502841227406627231264931514243433797585089098748073933388795440739185347067501315836404987 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14793087449708705144181655648677152707049988115780574830325267124001922443755730610879213538317117768583400786995875120756644772300615878447112451096473511924307534176334118911 rfl
  have hInt119 : (16298247388359841741603655525551362709984704827607023890832630403145103990529609077223502841227406627231264931514243433797585089098748073933388795440739185347067501315836404987 : Int) * 1099511627776 ≤ (341554238178 : Int) * 52466374334872486879867809412601027809443284782449611725944810347267023810027321716337090863794120001697129563298686473722042042538709185252718099204931584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37673286885163781735686153763923875102393296666669036895619543223265101366271591105457877325477002233113728776302811352965397270238093306805605648108458072075692465823665881088 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G039082P07LogY * q11EdgeS004G039082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G039082P07LogY) * q11EdgeS004G039082P07LogP6) / ((1 : Rat) - (q11EdgeS004G039082P07LogY ^ 2))))) + ((q11EdgeS004G039082P07LogUp - q11EdgeS004G039082P07LogDown) / q11EdgeS004G039082P07LogDown)) + ((q11EdgeS004G039082P07LogK : Rat) * L2.hi))) = N3.frac (341554238178) 1099511627776 := root129_rup_cert (341554238178 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G039082P07LogPositive.lo = N3.frac (170777118195) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G039082P07LogPositive.hi = N3.frac (170777119089) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (341554236390 : Int) * 549755813888 = (170777118195 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G039082P07LogY * q11EdgeS004G039082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G039082P07LogY) * q11EdgeS004G039082P07LogP6) / ((1 : Rat) - (q11EdgeS004G039082P07LogY ^ 2))))) + ((q11EdgeS004G039082P07LogK : Rat) * L2.lo))) = q11EdgeS004G039082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (341554238178 : Int) * 549755813888 = (170777119089 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G039082P07LogY * q11EdgeS004G039082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G039082P07LogY) * q11EdgeS004G039082P07LogP6) / ((1 : Rat) - (q11EdgeS004G039082P07LogY ^ 2))))) + ((q11EdgeS004G039082P07LogUp - q11EdgeS004G039082P07LogDown) / q11EdgeS004G039082P07LogDown)) + ((q11EdgeS004G039082P07LogK : Rat) * L2.hi))) = q11EdgeS004G039082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G039082P07LogValue : QI := ⟨((170777118195 : Rat) / 549755813888), ((170777119089 : Rat) / 549755813888)⟩
theorem q11EdgeS004G039082P07LogValue_exact : logI q11EdgeS004G039082P07LogArgument = q11EdgeS004G039082P07LogValue := by
  refine q11LogI082_exact q11EdgeS004G039082P07LogArgument q11EdgeS004G039082P07LogK q11EdgeS004G039082P07LogPositive q11EdgeS004G039082P07LogValue q11EdgeS004G039082P07LogK_exact q11EdgeS004G039082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082P07LogArgument = N3.frac (1097007115137747598224645719919409856691689) (804080330008734038173624810040013562890625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (804080330008734038173624810040013562890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 804080330008734038173624810040013562890624 rfl
  have hInt7 : (0 : Int) * 804080330008734038173624810040013562890625 < (1097007115137747598224645719919409856691689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1097007115137747598224645719919409856691688 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G039082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G039082P07LogPositive.lo = N3.frac (170777118195) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G039082P07LogPositive.hi = N3.frac (170777119089) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G039082P07LogValue.lo = N3.frac (170777118195) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G039082P07LogValue.hi = N3.frac (170777119089) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (170777118195 : Int) * 549755813888 = (170777118195 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G039082P07LogPositive.lo = q11EdgeS004G039082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (170777119089 : Int) * 549755813888 = (170777119089 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G039082P07LogPositive.hi = q11EdgeS004G039082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G039082P07AtanMagnitude : Rat := ((454396447686067910867 : Rat) / 943679491918750000000)
def q11EdgeS004G039082P07AtanReduced : Rat := ((454396447686067910867 : Rat) / 943679491918750000000)
def q11EdgeS004G039082P07AtanRatio : Rat := ((-34886596546614178266 : Rat) / 2341755431523567910867)
def q11EdgeS004G039082P07AtanDown : Rat := ((-4095028247 : Rat) / 274877906944)
def q11EdgeS004G039082P07AtanUp : Rat := ((-16380112987 : Rat) / 1099511627776)
def q11EdgeS004G039082P07AtanIndex : Nat := 2
theorem q11EdgeS004G039082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G039082P07AtanArgument = q11EdgeS004G039082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS004G039082P07AtanArgument = N3.frac (454396447686067910867) (943679491918750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (943679491918750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 943679491918749999999 rfl
  have hInt5 : (0 : Int) * 943679491918750000000 ≤ (454396447686067910867 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 454396447686067910867 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G039082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G039082P07AtanMagnitude = N3.frac (454396447686067910867) (943679491918750000000) := rfl
  have hInt8 : (943679491918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (943679491918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (454396447686067910867 : Int) * 943679491918750000000 = (454396447686067910867 : Int) * 943679491918750000000 := rfl
  have hBridge11 : q11EdgeS004G039082P07AtanArgument = q11EdgeS004G039082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G039082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS004G039082P07AtanMagnitude = q11EdgeS004G039082P07AtanReduced := by
  have hBridge1 : q11EdgeS004G039082P07AtanMagnitude = N3.frac (454396447686067910867) (943679491918750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (943679491918750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 943679491918749999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (454396447686067910867 : Int) * 1 ≤ (1 : Int) * 943679491918750000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 489283044232682089133 rfl
  have hBridge6 : q11EdgeS004G039082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G039082P07AtanReduced = N3.frac (454396447686067910867) (943679491918750000000) := rfl
  have hInt8 : (943679491918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (943679491918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (454396447686067910867 : Int) * 943679491918750000000 = (454396447686067910867 : Int) * 943679491918750000000 := rfl
  have hBridge11 : q11EdgeS004G039082P07AtanMagnitude = q11EdgeS004G039082P07AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G039082P07AtanIndex_exact : atIdx q11EdgeS004G039082P07AtanReduced = q11EdgeS004G039082P07AtanIndex := by
  have hBridge1 : q11EdgeS004G039082P07AtanReduced = N3.frac (454396447686067910867) (943679491918750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (943679491918750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 943679491918749999999 rfl
  have hInt12 : (1 : Int) * 943679491918750000000 ≤ (454396447686067910867 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2691492089569793286936 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G039082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (943679491918750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 943679491918749999999 rfl
  have hInt24 : (3 : Int) * 943679491918750000000 ≤ (454396447686067910867 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 804133105732293286936 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G039082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (943679491918750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 943679491918749999999 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (454396447686067910867 : Int) * 8 < (5 : Int) * 943679491918750000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1083225878105206713063 rfl
  have hBridge37 : q11EdgeS004G039082P07AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G039082P07AtanIndex]
theorem q11EdgeS004G039082P07AtanRatio_exact : (q11EdgeS004G039082P07AtanReduced - (q11EdgeS004G039082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS004G039082P07AtanReduced * ((q11EdgeS004G039082P07AtanIndex : Rat) / 4)) = q11EdgeS004G039082P07AtanRatio := by
  have hBridge1 : q11EdgeS004G039082P07AtanReduced = N3.frac (454396447686067910867) (943679491918750000000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G039082P07AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G039082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G039082P07AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G039082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (943679491918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (943679491918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((454396447686067910867 : Int) * 2 - (1 : Int) * 943679491918750000000) * (943679491918750000000 : Int) = (-17443298273307089133 : Int) * 943679491918750000000 * 2 := rfl
  have hBridge16 : (q11EdgeS004G039082P07AtanReduced - ((q11EdgeS004G039082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-17443298273307089133) (943679491918750000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (943679491918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1887358983837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (454396447686067910867 : Int) * (1 : Int) * (1887358983837500000000 : Int) = (454396447686067910867 : Int) * 943679491918750000000 * 2 := rfl
  have hBridge22 : (q11EdgeS004G039082P07AtanReduced * ((q11EdgeS004G039082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (454396447686067910867) (1887358983837500000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1887358983837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1887358983837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1887358983837500000000 + (454396447686067910867 : Int) * 1) * (1887358983837500000000 : Int) = (2341755431523567910867 : Int) * 1 * 1887358983837500000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G039082P07AtanReduced * ((q11EdgeS004G039082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2341755431523567910867) (1887358983837500000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (943679491918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1887358983837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2341755431523567910867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2341755431523567910867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-17443298273307089133 : Int) * 1887358983837500000000 * (2341755431523567910867 : Int) = (-34886596546614178266 : Int) * 943679491918750000000 * (2341755431523567910867 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G039082P07AtanReduced - ((q11EdgeS004G039082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G039082P07AtanReduced * ((q11EdgeS004G039082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-34886596546614178266) (2341755431523567910867) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G039082P07AtanRatio = N3.frac (-34886596546614178266) (2341755431523567910867) := rfl
  have hInt35 : (2341755431523567910867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2341755431523567910867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-34886596546614178266 : Int) * 2341755431523567910867 = (-34886596546614178266 : Int) * 2341755431523567910867 := rfl
  have hBridge38 : ((q11EdgeS004G039082P07AtanReduced - ((q11EdgeS004G039082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G039082P07AtanReduced * ((q11EdgeS004G039082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G039082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G039082P07AtanDown_exact : rdn q11EdgeS004G039082P07AtanRatio = q11EdgeS004G039082P07AtanDown := by
  have hBridge1 : q11EdgeS004G039082P07AtanRatio = N3.frac (-34886596546614178266) (2341755431523567910867) := rfl
  have hInt2 : 0 < (2341755431523567910867 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-16380112988 : Int) * 2341755431523567910867 ≤ (-34886596546614178266 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2086403958202271924180 rfl
  have hInt4 : (-34886596546614178266 : Int) * 1099511627776 < ((-16380112988 : Int)+1) * 2341755431523567910867 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 255351473321295986686 rfl
  have hBridge5 : (rdn q11EdgeS004G039082P07AtanRatio) = N3.frac (-16380112988) 1099511627776 := root129_rdn_cert (-16380112988 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G039082P07AtanDown = N3.frac (-4095028247) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-16380112988 : Int) * 274877906944 = (-4095028247 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G039082P07AtanRatio) = q11EdgeS004G039082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G039082P07AtanUp_exact : rup q11EdgeS004G039082P07AtanRatio = q11EdgeS004G039082P07AtanUp := by
  have hBridge1 : q11EdgeS004G039082P07AtanRatio = N3.frac (-34886596546614178266) (2341755431523567910867) := rfl
  have hInt2 : 0 < (2341755431523567910867 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-16380112987 : Int)-1) * 2341755431523567910867 < (-34886596546614178266 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2086403958202271924179 rfl
  have hInt4 : (-34886596546614178266 : Int) * 1099511627776 ≤ (-16380112987 : Int) * 2341755431523567910867 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 255351473321295986687 rfl
  have hBridge5 : (rup q11EdgeS004G039082P07AtanRatio) = N3.frac (-16380112987) 1099511627776 := root129_rup_cert (-16380112987 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G039082P07AtanUp = N3.frac (-16380112987) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-16380112987 : Int) * 1099511627776 = (-16380112987 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G039082P07AtanRatio) = q11EdgeS004G039082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G039082P07AtanH0 : Rat := ((8532365781945282813148628777904974797679181112547010082943590537200068657611424915104209251933539046273963414566422613 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS004G039082P07AtanH1 : Rat := ((37639412771733892930414330473101997876420476540689003715311451664646623293342796545387815479803 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS004G039082P07AtanH2 : Rat := ((298884507736956352093955927171505030413448108254726032894358573154588853 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS004G039082P07AtanH3 : Rat := ((565092541240369954799033344054536455660801372959 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G039082P07AtanH4 : Rat := ((830985577677964006573415 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G039082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G039082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G039082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G039082P07AtanP1 : Rat := ((16769256343727893009 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G039082P07AtanP2 : Rat := ((281207958321658182565927040406551074081 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G039082P07AtanP3 : Rat := ((4715648338992235419209022402390157872102261190408000999729 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G039082P07AtanP4 : Rat := ((79077915823435445490175073231034684973946407017401653576245876316414749994561 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G039082P07AtanP5 : Rat := ((1326077841570925174431318230095116909443290764647675327420785000529820743200848233215946739924049 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G039082P07AtanP6 : Rat := ((22237339257040228855980050660004734817348949257282807074096907919105330261751516172835939869049419250799863458073441 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G039082P07AtanH6_exact : hsum (-q11EdgeS004G039082P07AtanDown ^ 2) 6 0 = q11EdgeS004G039082P07AtanH6 := by
  have hBridge1 : q11EdgeS004G039082P07AtanDown = N3.frac (-4095028247) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4095028247 : Int) * (-4095028247 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (16769256343727893009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G039082P07AtanDown * q11EdgeS004G039082P07AtanDown) = N3.frac (16769256343727893009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P07AtanDown ^ 2) = (q11EdgeS004G039082P07AtanDown * q11EdgeS004G039082P07AtanDown) := pow_two q11EdgeS004G039082P07AtanDown
  have hBridge8 : (q11EdgeS004G039082P07AtanDown ^ 2) = N3.frac (16769256343727893009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P07AtanDown ^ 2)) = N3.frac (-16769256343727893009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16769256343727893009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G039082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G039082P07AtanH5_exact : hsum (-q11EdgeS004G039082P07AtanDown ^ 2) 5 1 = q11EdgeS004G039082P07AtanH5 := by
  have hBridge1 : q11EdgeS004G039082P07AtanDown = N3.frac (-4095028247) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4095028247 : Int) * (-4095028247 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (16769256343727893009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G039082P07AtanDown * q11EdgeS004G039082P07AtanDown) = N3.frac (16769256343727893009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P07AtanDown ^ 2) = (q11EdgeS004G039082P07AtanDown * q11EdgeS004G039082P07AtanDown) := pow_two q11EdgeS004G039082P07AtanDown
  have hBridge8 : (q11EdgeS004G039082P07AtanDown ^ 2) = N3.frac (16769256343727893009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P07AtanDown ^ 2)) = N3.frac (-16769256343727893009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16769256343727893009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-16769256343727893009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G039082P07AtanDown ^ 2)) * q11EdgeS004G039082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G039082P07AtanDown ^ 2)) * q11EdgeS004G039082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G039082P07AtanDown ^ 2)) * q11EdgeS004G039082P07AtanH6)) = q11EdgeS004G039082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082P07AtanDown ^ 2) 5 0 q11EdgeS004G039082P07AtanH6 q11EdgeS004G039082P07AtanH5 q11EdgeS004G039082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3ac26944db4702ce : q11EdgeS004G039082P07AtanH4 = N3.frac (830985577677964006573415) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G039082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P07AtanH4_exact : hsum (-q11EdgeS004G039082P07AtanDown ^ 2) 4 2 = q11EdgeS004G039082P07AtanH4 := by
  have hBridge1 : q11EdgeS004G039082P07AtanDown = N3.frac (-4095028247) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4095028247 : Int) * (-4095028247 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (16769256343727893009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G039082P07AtanDown * q11EdgeS004G039082P07AtanDown) = N3.frac (16769256343727893009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P07AtanDown ^ 2) = (q11EdgeS004G039082P07AtanDown * q11EdgeS004G039082P07AtanDown) := pow_two q11EdgeS004G039082P07AtanDown
  have hBridge8 : (q11EdgeS004G039082P07AtanDown ^ 2) = N3.frac (16769256343727893009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P07AtanDown ^ 2)) = N3.frac (-16769256343727893009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16769256343727893009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P07AtanH4 = N3.frac (830985577677964006573415) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3ac26944db4702ce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-16769256343727893009 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-16769256343727893009 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G039082P07AtanDown ^ 2)) * q11EdgeS004G039082P07AtanH5) = N3.frac (-16769256343727893009) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-16769256343727893009 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830985577677964006573415 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G039082P07AtanDown ^ 2)) * q11EdgeS004G039082P07AtanH5)) = N3.frac (830985577677964006573415) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830985577677964006573415 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830985577677964006573415 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G039082P07AtanDown ^ 2)) * q11EdgeS004G039082P07AtanH5)) = q11EdgeS004G039082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082P07AtanDown ^ 2) 4 1 q11EdgeS004G039082P07AtanH5 q11EdgeS004G039082P07AtanH4 q11EdgeS004G039082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a5b65a339a6511ad : q11EdgeS004G039082P07AtanH3 = N3.frac (565092541240369954799033344054536455660801372959) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G039082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P07AtanH3_exact : hsum (-q11EdgeS004G039082P07AtanDown ^ 2) 3 3 = q11EdgeS004G039082P07AtanH3 := by
  have hBridge1 : q11EdgeS004G039082P07AtanDown = N3.frac (-4095028247) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4095028247 : Int) * (-4095028247 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (16769256343727893009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G039082P07AtanDown * q11EdgeS004G039082P07AtanDown) = N3.frac (16769256343727893009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P07AtanDown ^ 2) = (q11EdgeS004G039082P07AtanDown * q11EdgeS004G039082P07AtanDown) := pow_two q11EdgeS004G039082P07AtanDown
  have hBridge8 : (q11EdgeS004G039082P07AtanDown ^ 2) = N3.frac (16769256343727893009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P07AtanDown ^ 2)) = N3.frac (-16769256343727893009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16769256343727893009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P07AtanH3 = N3.frac (565092541240369954799033344054536455660801372959) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a5b65a339a6511ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082P07AtanH4 = N3.frac (830985577677964006573415) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3ac26944db4702ce
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-16769256343727893009 : Int) * (830985577677964006573415 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-13935010170022585721128549637659763823755735 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082P07AtanDown ^ 2)) * q11EdgeS004G039082P07AtanH4) = N3.frac (-13935010170022585721128549637659763823755735) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-13935010170022585721128549637659763823755735 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565092541240369954799033344054536455660801372959 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G039082P07AtanDown ^ 2)) * q11EdgeS004G039082P07AtanH4)) = N3.frac (565092541240369954799033344054536455660801372959) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565092541240369954799033344054536455660801372959 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565092541240369954799033344054536455660801372959 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G039082P07AtanDown ^ 2)) * q11EdgeS004G039082P07AtanH4)) = q11EdgeS004G039082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082P07AtanDown ^ 2) 3 2 q11EdgeS004G039082P07AtanH4 q11EdgeS004G039082P07AtanH3 q11EdgeS004G039082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_713b46e135e51de2 : q11EdgeS004G039082P07AtanH2 = N3.frac (298884507736956352093955927171505030413448108254726032894358573154588853) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G039082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P07AtanH2_exact : hsum (-q11EdgeS004G039082P07AtanDown ^ 2) 2 4 = q11EdgeS004G039082P07AtanH2 := by
  have hBridge1 : q11EdgeS004G039082P07AtanDown = N3.frac (-4095028247) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4095028247 : Int) * (-4095028247 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (16769256343727893009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G039082P07AtanDown * q11EdgeS004G039082P07AtanDown) = N3.frac (16769256343727893009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P07AtanDown ^ 2) = (q11EdgeS004G039082P07AtanDown * q11EdgeS004G039082P07AtanDown) := pow_two q11EdgeS004G039082P07AtanDown
  have hBridge8 : (q11EdgeS004G039082P07AtanDown ^ 2) = N3.frac (16769256343727893009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P07AtanDown ^ 2)) = N3.frac (-16769256343727893009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16769256343727893009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P07AtanH2 = N3.frac (298884507736956352093955927171505030413448108254726032894358573154588853) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_713b46e135e51de2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082P07AtanH3 = N3.frac (565092541240369954799033344054536455660801372959) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a5b65a339a6511ad
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-16769256343727893009 : Int) * (565092541240369954799033344054536455660801372959 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-9476181681988389862387222673726899168109820480766955223651457743631 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082P07AtanDown ^ 2)) * q11EdgeS004G039082P07AtanH3) = N3.frac (-9476181681988389862387222673726899168109820480766955223651457743631) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-9476181681988389862387222673726899168109820480766955223651457743631 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298884507736956352093955927171505030413448108254726032894358573154588853 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G039082P07AtanDown ^ 2)) * q11EdgeS004G039082P07AtanH3)) = N3.frac (298884507736956352093955927171505030413448108254726032894358573154588853) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298884507736956352093955927171505030413448108254726032894358573154588853 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298884507736956352093955927171505030413448108254726032894358573154588853 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G039082P07AtanDown ^ 2)) * q11EdgeS004G039082P07AtanH3)) = q11EdgeS004G039082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082P07AtanDown ^ 2) 2 3 q11EdgeS004G039082P07AtanH3 q11EdgeS004G039082P07AtanH2 q11EdgeS004G039082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d66f5bb2dd20cdb1 : q11EdgeS004G039082P07AtanH1 = N3.frac (37639412771733892930414330473101997876420476540689003715311451664646623293342796545387815479803) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G039082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P07AtanH1_exact : hsum (-q11EdgeS004G039082P07AtanDown ^ 2) 1 5 = q11EdgeS004G039082P07AtanH1 := by
  have hBridge1 : q11EdgeS004G039082P07AtanDown = N3.frac (-4095028247) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4095028247 : Int) * (-4095028247 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (16769256343727893009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G039082P07AtanDown * q11EdgeS004G039082P07AtanDown) = N3.frac (16769256343727893009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P07AtanDown ^ 2) = (q11EdgeS004G039082P07AtanDown * q11EdgeS004G039082P07AtanDown) := pow_two q11EdgeS004G039082P07AtanDown
  have hBridge8 : (q11EdgeS004G039082P07AtanDown ^ 2) = N3.frac (16769256343727893009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P07AtanDown ^ 2)) = N3.frac (-16769256343727893009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16769256343727893009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P07AtanH1 = N3.frac (37639412771733892930414330473101997876420476540689003715311451664646623293342796545387815479803) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d66f5bb2dd20cdb1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082P07AtanH2 = N3.frac (298884507736956352093955927171505030413448108254726032894358573154588853) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_713b46e135e51de2
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-16769256343727893009 : Int) * (298884507736956352093955927171505030413448108254726032894358573154588853 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-5012070927409943826545848703310539810659374257498196444423839422343126283665784881368028677 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082P07AtanDown ^ 2)) * q11EdgeS004G039082P07AtanH2) = N3.frac (-5012070927409943826545848703310539810659374257498196444423839422343126283665784881368028677) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-5012070927409943826545848703310539810659374257498196444423839422343126283665784881368028677 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37639412771733892930414330473101997876420476540689003715311451664646623293342796545387815479803 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G039082P07AtanDown ^ 2)) * q11EdgeS004G039082P07AtanH2)) = N3.frac (37639412771733892930414330473101997876420476540689003715311451664646623293342796545387815479803) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37639412771733892930414330473101997876420476540689003715311451664646623293342796545387815479803 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37639412771733892930414330473101997876420476540689003715311451664646623293342796545387815479803 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G039082P07AtanDown ^ 2)) * q11EdgeS004G039082P07AtanH2)) = q11EdgeS004G039082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082P07AtanDown ^ 2) 1 4 q11EdgeS004G039082P07AtanH2 q11EdgeS004G039082P07AtanH1 q11EdgeS004G039082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ba6ca68a4958822f : q11EdgeS004G039082P07AtanH0 = N3.frac (8532365781945282813148628777904974797679181112547010082943590537200068657611424915104209251933539046273963414566422613) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G039082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P07AtanH0_exact : hsum (-q11EdgeS004G039082P07AtanDown ^ 2) 0 6 = q11EdgeS004G039082P07AtanH0 := by
  have hBridge1 : q11EdgeS004G039082P07AtanDown = N3.frac (-4095028247) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4095028247 : Int) * (-4095028247 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (16769256343727893009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G039082P07AtanDown * q11EdgeS004G039082P07AtanDown) = N3.frac (16769256343727893009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P07AtanDown ^ 2) = (q11EdgeS004G039082P07AtanDown * q11EdgeS004G039082P07AtanDown) := pow_two q11EdgeS004G039082P07AtanDown
  have hBridge8 : (q11EdgeS004G039082P07AtanDown ^ 2) = N3.frac (16769256343727893009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P07AtanDown ^ 2)) = N3.frac (-16769256343727893009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16769256343727893009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P07AtanH0 = N3.frac (8532365781945282813148628777904974797679181112547010082943590537200068657611424915104209251933539046273963414566422613) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ba6ca68a4958822f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082P07AtanH1 = N3.frac (37639412771733892930414330473101997876420476540689003715311451664646623293342796545387815479803) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d66f5bb2dd20cdb1
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-16769256343727893009 : Int) * (37639412771733892930414330473101997876420476540689003715311451664646623293342796545387815479803 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-631184961396591260550843782376566983399923213163211083961753156895463528439757930192783889975497188221959584397227 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082P07AtanDown ^ 2)) * q11EdgeS004G039082P07AtanH1) = N3.frac (-631184961396591260550843782376566983399923213163211083961753156895463528439757930192783889975497188221959584397227) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-631184961396591260550843782376566983399923213163211083961753156895463528439757930192783889975497188221959584397227 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8532365781945282813148628777904974797679181112547010082943590537200068657611424915104209251933539046273963414566422613 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G039082P07AtanDown ^ 2)) * q11EdgeS004G039082P07AtanH1)) = N3.frac (8532365781945282813148628777904974797679181112547010082943590537200068657611424915104209251933539046273963414566422613) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8532365781945282813148628777904974797679181112547010082943590537200068657611424915104209251933539046273963414566422613 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8532365781945282813148628777904974797679181112547010082943590537200068657611424915104209251933539046273963414566422613 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G039082P07AtanDown ^ 2)) * q11EdgeS004G039082P07AtanH1)) = q11EdgeS004G039082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082P07AtanDown ^ 2) 0 5 q11EdgeS004G039082P07AtanH1 q11EdgeS004G039082P07AtanH0 q11EdgeS004G039082P07AtanH1_exact hBridge33
theorem q11EdgeS004G039082P07AtanP0_exact : (q11EdgeS004G039082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G039082P07AtanP0 := by
  have hBridge1 : q11EdgeS004G039082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G039082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d2ed542e48ee4cfa : q11EdgeS004G039082P07AtanP1 = N3.frac (16769256343727893009) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G039082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P07AtanP1_exact : (q11EdgeS004G039082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G039082P07AtanP1 := by
  have hBridge1 : q11EdgeS004G039082P07AtanP1 = N3.frac (16769256343727893009) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d2ed542e48ee4cfa
  have hBridge2 : q11EdgeS004G039082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G039082P07AtanDown = N3.frac (-4095028247) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4095028247 : Int) * (-4095028247 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (16769256343727893009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G039082P07AtanDown * q11EdgeS004G039082P07AtanDown) = N3.frac (16769256343727893009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P07AtanDown ^ 2) = (q11EdgeS004G039082P07AtanDown * q11EdgeS004G039082P07AtanDown) := pow_two q11EdgeS004G039082P07AtanDown
  have hBridge10 : (q11EdgeS004G039082P07AtanDown ^ 2) = N3.frac (16769256343727893009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (16769256343727893009 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (16769256343727893009 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P07AtanP0 * (q11EdgeS004G039082P07AtanDown ^ 2)) = N3.frac (16769256343727893009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16769256343727893009 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (16769256343727893009 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082P07AtanP0 * (q11EdgeS004G039082P07AtanDown ^ 2)) = q11EdgeS004G039082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P07AtanDown ^ 2) 0 q11EdgeS004G039082P07AtanP0 q11EdgeS004G039082P07AtanP1 q11EdgeS004G039082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bbdd2ed11825b558 : q11EdgeS004G039082P07AtanP2 = N3.frac (281207958321658182565927040406551074081) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G039082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P07AtanP2_exact : (q11EdgeS004G039082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G039082P07AtanP2 := by
  have hBridge1 : q11EdgeS004G039082P07AtanP2 = N3.frac (281207958321658182565927040406551074081) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_bbdd2ed11825b558
  have hBridge2 : q11EdgeS004G039082P07AtanP1 = N3.frac (16769256343727893009) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d2ed542e48ee4cfa
  have hBridge3 : q11EdgeS004G039082P07AtanDown = N3.frac (-4095028247) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4095028247 : Int) * (-4095028247 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (16769256343727893009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G039082P07AtanDown * q11EdgeS004G039082P07AtanDown) = N3.frac (16769256343727893009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P07AtanDown ^ 2) = (q11EdgeS004G039082P07AtanDown * q11EdgeS004G039082P07AtanDown) := pow_two q11EdgeS004G039082P07AtanDown
  have hBridge10 : (q11EdgeS004G039082P07AtanDown ^ 2) = N3.frac (16769256343727893009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16769256343727893009 : Int) * (16769256343727893009 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (281207958321658182565927040406551074081 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P07AtanP1 * (q11EdgeS004G039082P07AtanDown ^ 2)) = N3.frac (281207958321658182565927040406551074081) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (281207958321658182565927040406551074081 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (281207958321658182565927040406551074081 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082P07AtanP1 * (q11EdgeS004G039082P07AtanDown ^ 2)) = q11EdgeS004G039082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P07AtanDown ^ 2) 1 q11EdgeS004G039082P07AtanP1 q11EdgeS004G039082P07AtanP2 q11EdgeS004G039082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_011ae1eeef398145 : q11EdgeS004G039082P07AtanP3 = N3.frac (4715648338992235419209022402390157872102261190408000999729) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G039082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P07AtanP3_exact : (q11EdgeS004G039082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G039082P07AtanP3 := by
  have hBridge1 : q11EdgeS004G039082P07AtanP3 = N3.frac (4715648338992235419209022402390157872102261190408000999729) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_011ae1eeef398145
  have hBridge2 : q11EdgeS004G039082P07AtanP2 = N3.frac (281207958321658182565927040406551074081) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_bbdd2ed11825b558
  have hBridge3 : q11EdgeS004G039082P07AtanDown = N3.frac (-4095028247) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4095028247 : Int) * (-4095028247 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (16769256343727893009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G039082P07AtanDown * q11EdgeS004G039082P07AtanDown) = N3.frac (16769256343727893009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P07AtanDown ^ 2) = (q11EdgeS004G039082P07AtanDown * q11EdgeS004G039082P07AtanDown) := pow_two q11EdgeS004G039082P07AtanDown
  have hBridge10 : (q11EdgeS004G039082P07AtanDown ^ 2) = N3.frac (16769256343727893009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (281207958321658182565927040406551074081 : Int) * (16769256343727893009 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (4715648338992235419209022402390157872102261190408000999729 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P07AtanP2 * (q11EdgeS004G039082P07AtanDown ^ 2)) = N3.frac (4715648338992235419209022402390157872102261190408000999729) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4715648338992235419209022402390157872102261190408000999729 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (4715648338992235419209022402390157872102261190408000999729 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082P07AtanP2 * (q11EdgeS004G039082P07AtanDown ^ 2)) = q11EdgeS004G039082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P07AtanDown ^ 2) 2 q11EdgeS004G039082P07AtanP2 q11EdgeS004G039082P07AtanP3 q11EdgeS004G039082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_48a6261122911e47 : q11EdgeS004G039082P07AtanP4 = N3.frac (79077915823435445490175073231034684973946407017401653576245876316414749994561) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G039082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P07AtanP4_exact : (q11EdgeS004G039082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G039082P07AtanP4 := by
  have hBridge1 : q11EdgeS004G039082P07AtanP4 = N3.frac (79077915823435445490175073231034684973946407017401653576245876316414749994561) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_48a6261122911e47
  have hBridge2 : q11EdgeS004G039082P07AtanP3 = N3.frac (4715648338992235419209022402390157872102261190408000999729) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_011ae1eeef398145
  have hBridge3 : q11EdgeS004G039082P07AtanDown = N3.frac (-4095028247) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4095028247 : Int) * (-4095028247 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (16769256343727893009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G039082P07AtanDown * q11EdgeS004G039082P07AtanDown) = N3.frac (16769256343727893009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P07AtanDown ^ 2) = (q11EdgeS004G039082P07AtanDown * q11EdgeS004G039082P07AtanDown) := pow_two q11EdgeS004G039082P07AtanDown
  have hBridge10 : (q11EdgeS004G039082P07AtanDown ^ 2) = N3.frac (16769256343727893009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4715648338992235419209022402390157872102261190408000999729 : Int) * (16769256343727893009 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (79077915823435445490175073231034684973946407017401653576245876316414749994561 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P07AtanP3 * (q11EdgeS004G039082P07AtanDown ^ 2)) = N3.frac (79077915823435445490175073231034684973946407017401653576245876316414749994561) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (79077915823435445490175073231034684973946407017401653576245876316414749994561 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (79077915823435445490175073231034684973946407017401653576245876316414749994561 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082P07AtanP3 * (q11EdgeS004G039082P07AtanDown ^ 2)) = q11EdgeS004G039082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P07AtanDown ^ 2) 3 q11EdgeS004G039082P07AtanP3 q11EdgeS004G039082P07AtanP4 q11EdgeS004G039082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b878545429c2dde6 : q11EdgeS004G039082P07AtanP5 = N3.frac (1326077841570925174431318230095116909443290764647675327420785000529820743200848233215946739924049) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G039082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P07AtanP5_exact : (q11EdgeS004G039082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G039082P07AtanP5 := by
  have hBridge1 : q11EdgeS004G039082P07AtanP5 = N3.frac (1326077841570925174431318230095116909443290764647675327420785000529820743200848233215946739924049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b878545429c2dde6
  have hBridge2 : q11EdgeS004G039082P07AtanP4 = N3.frac (79077915823435445490175073231034684973946407017401653576245876316414749994561) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_48a6261122911e47
  have hBridge3 : q11EdgeS004G039082P07AtanDown = N3.frac (-4095028247) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4095028247 : Int) * (-4095028247 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (16769256343727893009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G039082P07AtanDown * q11EdgeS004G039082P07AtanDown) = N3.frac (16769256343727893009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P07AtanDown ^ 2) = (q11EdgeS004G039082P07AtanDown * q11EdgeS004G039082P07AtanDown) := pow_two q11EdgeS004G039082P07AtanDown
  have hBridge10 : (q11EdgeS004G039082P07AtanDown ^ 2) = N3.frac (16769256343727893009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (79077915823435445490175073231034684973946407017401653576245876316414749994561 : Int) * (16769256343727893009 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1326077841570925174431318230095116909443290764647675327420785000529820743200848233215946739924049 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P07AtanP4 * (q11EdgeS004G039082P07AtanDown ^ 2)) = N3.frac (1326077841570925174431318230095116909443290764647675327420785000529820743200848233215946739924049) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1326077841570925174431318230095116909443290764647675327420785000529820743200848233215946739924049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1326077841570925174431318230095116909443290764647675327420785000529820743200848233215946739924049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082P07AtanP4 * (q11EdgeS004G039082P07AtanDown ^ 2)) = q11EdgeS004G039082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P07AtanDown ^ 2) 4 q11EdgeS004G039082P07AtanP4 q11EdgeS004G039082P07AtanP5 q11EdgeS004G039082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_59c5b7dac3604f7d : q11EdgeS004G039082P07AtanP6 = N3.frac (22237339257040228855980050660004734817348949257282807074096907919105330261751516172835939869049419250799863458073441) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G039082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P07AtanP6_exact : (q11EdgeS004G039082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G039082P07AtanP6 := by
  have hBridge1 : q11EdgeS004G039082P07AtanP6 = N3.frac (22237339257040228855980050660004734817348949257282807074096907919105330261751516172835939869049419250799863458073441) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_59c5b7dac3604f7d
  have hBridge2 : q11EdgeS004G039082P07AtanP5 = N3.frac (1326077841570925174431318230095116909443290764647675327420785000529820743200848233215946739924049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b878545429c2dde6
  have hBridge3 : q11EdgeS004G039082P07AtanDown = N3.frac (-4095028247) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4095028247 : Int) * (-4095028247 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (16769256343727893009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G039082P07AtanDown * q11EdgeS004G039082P07AtanDown) = N3.frac (16769256343727893009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P07AtanDown ^ 2) = (q11EdgeS004G039082P07AtanDown * q11EdgeS004G039082P07AtanDown) := pow_two q11EdgeS004G039082P07AtanDown
  have hBridge10 : (q11EdgeS004G039082P07AtanDown ^ 2) = N3.frac (16769256343727893009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1326077841570925174431318230095116909443290764647675327420785000529820743200848233215946739924049 : Int) * (16769256343727893009 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (22237339257040228855980050660004734817348949257282807074096907919105330261751516172835939869049419250799863458073441 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P07AtanP5 * (q11EdgeS004G039082P07AtanDown ^ 2)) = N3.frac (22237339257040228855980050660004734817348949257282807074096907919105330261751516172835939869049419250799863458073441) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22237339257040228855980050660004734817348949257282807074096907919105330261751516172835939869049419250799863458073441 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (22237339257040228855980050660004734817348949257282807074096907919105330261751516172835939869049419250799863458073441 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082P07AtanP5 * (q11EdgeS004G039082P07AtanDown ^ 2)) = q11EdgeS004G039082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P07AtanDown ^ 2) 5 q11EdgeS004G039082P07AtanP5 q11EdgeS004G039082P07AtanP6 q11EdgeS004G039082P07AtanP5_exact hBridge19
def q11EdgeS004G039082P07AtanSeries : QI := ⟨((-34320166802696731643302679240602230005927476284209682965451532524050197933484386987253743950072820121799715076788742374017783835455958547401144299742703 : Rat) / (45045 * 2 ^ 494)), ((-34320166800601342821804728984625893173648996333392171371604417671279145572706034959995978771247766820526430084185457698319115367258772756939251948919313 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS004G039082P07AtanShifted : QI := ⟨((98598440889822284819571590030070341206521675410022175545846988352110152061380202403650020512998937291640747474376798722660053250046093198638310047577306510197636215617 : Rat) / (4295825958251953125 * 2 ^ 494)), ((19719688178004423333997208604881951705342876055294020206547238544480443084715880734744849985940578915208184639214989922746196028754758374683739138692854728794623912179 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS004G039082P07AtanPositive : QI := ⟨((98598440889822284819571590030070341206521675410022175545846988352110152061380202403650020512998937291640747474376798722660053250046093198638310047577306510197636215617 : Rat) / (4295825958251953125 * 2 ^ 494)), ((19719688178004423333997208604881951705342876055294020206547238544480443084715880734744849985940578915208184639214989922746196028754758374683739138692854728794623912179 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS004G039082P07AtanValue : QI := ⟨((246703517967 : Rat) / 549755813888), ((15418969873 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_6c300e8b1fa6e52c : q11EdgeS004G039082P07AtanSeries.lo = N3.frac (-34320166802696731643302679240602230005927476284209682965451532524050197933484386987253743950072820121799715076788742374017783835455958547401144299742703) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G039082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7280d650e80d0821 : q11EdgeS004G039082P07AtanSeries.hi = N3.frac (-34320166800601342821804728984625893173648996333392171371604417671279145572706034959995978771247766820526430084185457698319115367258772756939251948919313) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G039082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P07AtanSeries_exact : atser q11EdgeS004G039082P07AtanRatio = q11EdgeS004G039082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G039082P07AtanRatio q11EdgeS004G039082P07AtanDown q11EdgeS004G039082P07AtanUp q11EdgeS004G039082P07AtanH0 q11EdgeS004G039082P07AtanP6 q11EdgeS004G039082P07AtanSeries
    q11EdgeS004G039082P07AtanDown_exact q11EdgeS004G039082P07AtanUp_exact q11EdgeS004G039082P07AtanH0_exact q11EdgeS004G039082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082P07AtanDown = N3.frac (-4095028247) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G039082P07AtanUp = N3.frac (-16380112987) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G039082P07AtanH0 = N3.frac (8532365781945282813148628777904974797679181112547010082943590537200068657611424915104209251933539046273963414566422613) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ba6ca68a4958822f
  have hBridge7 : q11EdgeS004G039082P07AtanP6 = N3.frac (22237339257040228855980050660004734817348949257282807074096907919105330261751516172835939869049419250799863458073441) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_59c5b7dac3604f7d
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-4095028247 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4095028246 rfl
  have hBridge11 : q11EdgeS004G039082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-4095028247 : Int) * (8532365781945282813148628777904974797679181112547010082943590537200068657611424915104209251933539046273963414566422613 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-34940278890802175728247257854837961278319356699708892405047816157436185443258156577271313835266581761169320283294071857974549411 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G039082P07AtanDown * q11EdgeS004G039082P07AtanH0) = N3.frac (-34940278890802175728247257854837961278319356699708892405047816157436185443258156577271313835266581761169320283294071857974549411) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G039082P07AtanDown) = N3.frac (4095028247) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-4095028247) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (4095028247 : Int) * (22237339257040228855980050660004734817348949257282807074096907919105330261751516172835939869049419250799863458073441 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (91062532395701730780582802321210382230788332864342765435878259944094318390136362422840507860550852870971018204553841095487927 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G039082P07AtanDown) * q11EdgeS004G039082P07AtanP6) = N3.frac (91062532395701730780582802321210382230788332864342765435878259944094318390136362422840507860550852870971018204553841095487927) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (91062532395701730780582802321210382230788332864342765435878259944094318390136362422840507860550852870971018204553841095487927 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (91062532395701730780582802321210382230788332864342765435878259944094318390136362422840507860550852870971018204553841095487927 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G039082P07AtanDown) * q11EdgeS004G039082P07AtanP6) / (13 : Rat)) = N3.frac (91062532395701730780582802321210382230788332864342765435878259944094318390136362422840507860550852870971018204553841095487927) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-34940278890802175728247257854837961278319356699708892405047816157436185443258156577271313835266581761169320283294071857974549411 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (91062532395701730780582802321210382230788332864342765435878259944094318390136362422840507860550852870971018204553841095487927 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-34320166802696731643302679240602230005927476284209682965451532524050197933484386987253743950072820121799715076788742374017783835455958547401144299742703 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G039082P07AtanDown * q11EdgeS004G039082P07AtanH0) - (((-q11EdgeS004G039082P07AtanDown) * q11EdgeS004G039082P07AtanP6) / (13 : Rat))) = N3.frac (-34320166802696731643302679240602230005927476284209682965451532524050197933484386987253743950072820121799715076788742374017783835455958547401144299742703) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-34940278890802175728247257854837961278319356699708892405047816157436185443258156577271313835266581761169320283294071857974549411 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (91062532395701730780582802321210382230788332864342765435878259944094318390136362422840507860550852870971018204553841095487927 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-34320166802696731643302048177252727792933166845389596977502673160903448038119916350912331376446376476808124792069268756607388006299800989282352568408593 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G039082P07AtanDown * q11EdgeS004G039082P07AtanH0) + (((-q11EdgeS004G039082P07AtanDown) * q11EdgeS004G039082P07AtanP6) / (13 : Rat))) = N3.frac (-34320166802696731643302048177252727792933166845389596977502673160903448038119916350912331376446376476808124792069268756607388006299800989282352568408593) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-16380112987 : Int) * 274877906944 - (-4095028247 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS004G039082P07AtanUp - q11EdgeS004G039082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-34320166802696731643302048177252727792933166845389596977502673160903448038119916350912331376446376476808124792069268756607388006299800989282352568408593 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-34320166800601342821804728984625893173648996333392171371604417671279145572706034959995978771247766820526430084185457698319115367258772756939251948919313 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G039082P07AtanDown * q11EdgeS004G039082P07AtanH0) + (((-q11EdgeS004G039082P07AtanDown) * q11EdgeS004G039082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G039082P07AtanUp - q11EdgeS004G039082P07AtanDown)) = N3.frac (-34320166800601342821804728984625893173648996333392171371604417671279145572706034959995978771247766820526430084185457698319115367258772756939251948919313) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G039082P07AtanSeries.lo = N3.frac (-34320166802696731643302679240602230005927476284209682965451532524050197933484386987253743950072820121799715076788742374017783835455958547401144299742703) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6c300e8b1fa6e52c
  have hBridge53 : q11EdgeS004G039082P07AtanSeries.hi = N3.frac (-34320166800601342821804728984625893173648996333392171371604417671279145572706034959995978771247766820526430084185457698319115367258772756939251948919313) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7280d650e80d0821
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-34320166802696731643302679240602230005927476284209682965451532524050197933484386987253743950072820121799715076788742374017783835455958547401144299742703 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-34320166802696731643302679240602230005927476284209682965451532524050197933484386987253743950072820121799715076788742374017783835455958547401144299742703 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G039082P07AtanDown * q11EdgeS004G039082P07AtanH0) - (((-q11EdgeS004G039082P07AtanDown) * q11EdgeS004G039082P07AtanP6) / (13 : Rat))) = q11EdgeS004G039082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-34320166800601342821804728984625893173648996333392171371604417671279145572706034959995978771247766820526430084185457698319115367258772756939251948919313 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-34320166800601342821804728984625893173648996333392171371604417671279145572706034959995978771247766820526430084185457698319115367258772756939251948919313 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G039082P07AtanDown * q11EdgeS004G039082P07AtanH0) + (((-q11EdgeS004G039082P07AtanDown) * q11EdgeS004G039082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G039082P07AtanUp - q11EdgeS004G039082P07AtanDown)) = q11EdgeS004G039082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_61eea346cd3cd1e7 : q11EdgeS004G039082P07AtanShifted.lo = N3.frac (98598440889822284819571590030070341206521675410022175545846988352110152061380202403650020512998937291640747474376798722660053250046093198638310047577306510197636215617) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G039082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1e30d89a5c344230 : q11EdgeS004G039082P07AtanShifted.hi = N3.frac (19719688178004423333997208604881951705342876055294020206547238544480443084715880734744849985940578915208184639214989922746196028754758374683739138692854728794623912179) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G039082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P07AtanShifted_exact : atanS q11EdgeS004G039082P07AtanReduced = q11EdgeS004G039082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G039082P07AtanReduced q11EdgeS004G039082P07AtanRatio q11EdgeS004G039082P07AtanIndex q11EdgeS004G039082P07AtanSeries q11EdgeS004G039082P07AtanShifted
    q11EdgeS004G039082P07AtanIndex_exact q11EdgeS004G039082P07AtanRatio_exact q11EdgeS004G039082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G039082P07AtanSeries.lo = N3.frac (-34320166802696731643302679240602230005927476284209682965451532524050197933484386987253743950072820121799715076788742374017783835455958547401144299742703) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6c300e8b1fa6e52c
  have hBridge9 : q11EdgeS004G039082P07AtanSeries.hi = N3.frac (-34320166800601342821804728984625893173648996333392171371604417671279145572706034959995978771247766820526430084185457698319115367258772756939251948919313) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7280d650e80d0821
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-34320166802696731643302679240602230005927476284209682965451532524050197933484386987253743950072820121799715076788742374017783835455958547401144299742703 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (98598440889822284819571590030070341206521675410022175545846988352110152061380202403650020512998937291640747474376798722660053250046093198638310047577306510197636215617 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G039082P07AtanSeries.lo) = N3.frac (98598440889822284819571590030070341206521675410022175545846988352110152061380202403650020512998937291640747474376798722660053250046093198638310047577306510197636215617) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-34320166800601342821804728984625893173648996333392171371604417671279145572706034959995978771247766820526430084185457698319115367258772756939251948919313 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (19719688178004423333997208604881951705342876055294020206547238544480443084715880734744849985940578915208184639214989922746196028754758374683739138692854728794623912179 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G039082P07AtanSeries.hi) = N3.frac (19719688178004423333997208604881951705342876055294020206547238544480443084715880734744849985940578915208184639214989922746196028754758374683739138692854728794623912179) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G039082P07AtanShifted.lo = N3.frac (98598440889822284819571590030070341206521675410022175545846988352110152061380202403650020512998937291640747474376798722660053250046093198638310047577306510197636215617) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_61eea346cd3cd1e7
  have hBridge21 : q11EdgeS004G039082P07AtanShifted.hi = N3.frac (19719688178004423333997208604881951705342876055294020206547238544480443084715880734744849985940578915208184639214989922746196028754758374683739138692854728794623912179) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1e30d89a5c344230
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (98598440889822284819571590030070341206521675410022175545846988352110152061380202403650020512998937291640747474376798722660053250046093198638310047577306510197636215617 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (98598440889822284819571590030070341206521675410022175545846988352110152061380202403650020512998937291640747474376798722660053250046093198638310047577306510197636215617 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G039082P07AtanSeries.lo) = q11EdgeS004G039082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (19719688178004423333997208604881951705342876055294020206547238544480443084715880734744849985940578915208184639214989922746196028754758374683739138692854728794623912179 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (19719688178004423333997208604881951705342876055294020206547238544480443084715880734744849985940578915208184639214989922746196028754758374683739138692854728794623912179 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G039082P07AtanSeries.hi) = q11EdgeS004G039082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G039082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_733ebd1fde822c8f : q11EdgeS004G039082P07AtanPositive.lo = N3.frac (98598440889822284819571590030070341206521675410022175545846988352110152061380202403650020512998937291640747474376798722660053250046093198638310047577306510197636215617) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G039082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8dcc61b7f27c750c : q11EdgeS004G039082P07AtanPositive.hi = N3.frac (19719688178004423333997208604881951705342876055294020206547238544480443084715880734744849985940578915208184639214989922746196028754758374683739138692854728794623912179) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G039082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P07AtanPositive_exact : atanP q11EdgeS004G039082P07AtanMagnitude = q11EdgeS004G039082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G039082P07AtanMagnitude q11EdgeS004G039082P07AtanReduced q11EdgeS004G039082P07AtanShifted q11EdgeS004G039082P07AtanPositive
    q11EdgeS004G039082P07AtanReduced_exact q11EdgeS004G039082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082P07AtanMagnitude = N3.frac (454396447686067910867) (943679491918750000000) := rfl
  have hInt5 : 0 < (943679491918750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 943679491918749999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (454396447686067910867 : Int) * 1 ≤ (1 : Int) * 943679491918750000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 489283044232682089133 rfl
  have hBridge8 : q11EdgeS004G039082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G039082P07AtanShifted.lo = N3.frac (98598440889822284819571590030070341206521675410022175545846988352110152061380202403650020512998937291640747474376798722660053250046093198638310047577306510197636215617) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_61eea346cd3cd1e7
  have hBridge10 : q11EdgeS004G039082P07AtanShifted.hi = N3.frac (19719688178004423333997208604881951705342876055294020206547238544480443084715880734744849985940578915208184639214989922746196028754758374683739138692854728794623912179) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1e30d89a5c344230
  have hBridge11 : q11EdgeS004G039082P07AtanPositive.lo = N3.frac (98598440889822284819571590030070341206521675410022175545846988352110152061380202403650020512998937291640747474376798722660053250046093198638310047577306510197636215617) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_733ebd1fde822c8f
  have hBridge12 : q11EdgeS004G039082P07AtanPositive.hi = N3.frac (19719688178004423333997208604881951705342876055294020206547238544480443084715880734744849985940578915208184639214989922746196028754758374683739138692854728794623912179) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8dcc61b7f27c750c
  have hInt13 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (98598440889822284819571590030070341206521675410022175545846988352110152061380202403650020512998937291640747474376798722660053250046093198638310047577306510197636215617 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (98598440889822284819571590030070341206521675410022175545846988352110152061380202403650020512998937291640747474376798722660053250046093198638310047577306510197636215617 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G039082P07AtanShifted.lo = q11EdgeS004G039082P07AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt19 : (19719688178004423333997208604881951705342876055294020206547238544480443084715880734744849985940578915208184639214989922746196028754758374683739138692854728794623912179 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (19719688178004423333997208604881951705342876055294020206547238544480443084715880734744849985940578915208184639214989922746196028754758374683739138692854728794623912179 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G039082P07AtanShifted.hi = q11EdgeS004G039082P07AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G039082P07AtanValue_exact : atanI q11EdgeS004G039082P07AtanArgument = q11EdgeS004G039082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G039082P07AtanArgument q11EdgeS004G039082P07AtanMagnitude q11EdgeS004G039082P07AtanPositive q11EdgeS004G039082P07AtanValue
    q11EdgeS004G039082P07AtanMagnitude_exact q11EdgeS004G039082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082P07AtanArgument = N3.frac (454396447686067910867) (943679491918750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (943679491918750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 943679491918749999999 rfl
  have hInt7 : (0 : Int) * 943679491918750000000 ≤ (454396447686067910867 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 454396447686067910867 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G039082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G039082P07AtanPositive.lo = N3.frac (98598440889822284819571590030070341206521675410022175545846988352110152061380202403650020512998937291640747474376798722660053250046093198638310047577306510197636215617) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_733ebd1fde822c8f
  have hBridge10 : q11EdgeS004G039082P07AtanPositive.hi = N3.frac (19719688178004423333997208604881951705342876055294020206547238544480443084715880734744849985940578915208184639214989922746196028754758374683739138692854728794623912179) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8dcc61b7f27c750c
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (493407035934 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (98598440889822284819571590030070341206521675410022175545846988352110152061380202403650020512998937291640747474376798722660053250046093198638310047577306510197636215617 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 66399891208225583151495442774073708638304598454388221109419947994317334213016075429447690978558036222982690650377591841889854814033886754551629073084938900536182177792 rfl
  have hInt13 : (98598440889822284819571590030070341206521675410022175545846988352110152061380202403650020512998937291640747474376798722660053250046093198638310047577306510197636215617 : Int) * 1099511627776 < ((493407035934 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 153317551680811713821292131000978129240516656758648693719409310203065275123134459505426040915965394778414815775190785233618667161706020763607497454915061099463817822207 rfl
  have hBridge14 : (rdn q11EdgeS004G039082P07AtanPositive.lo) = N3.frac (493407035934) 1099511627776 := root129_rdn_cert (493407035934 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((493407035936 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (19719688178004423333997208604881951705342876055294020206547238544480443084715880734744849985940578915208184639214989922746196028754758374683739138692854728794623912179 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13279978289974727644295584112694118493599716493851550004390066740461996100645624560721007511128876953270926679093781511603733448902768012519371021275956077665561083903 rfl
  have hInt17 : (19719688178004423333997208604881951705342876055294020206547238544480443084715880734744849985940578915208184639214989922746196028754758374683739138692854728794623912179 : Int) * 1099511627776 ≤ (493407035936 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 30663510287832731750261930642316249082164534548755832961375784899014525766584482426253738867775809247008574606019893903497970946245213491112454284324043922334438916096 rfl
  have hBridge18 : (rup q11EdgeS004G039082P07AtanPositive.hi) = N3.frac (493407035936) 1099511627776 := root129_rup_cert (493407035936 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G039082P07AtanValue.lo = N3.frac (246703517967) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G039082P07AtanValue.hi = N3.frac (15418969873) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (493407035934 : Int) * 549755813888 = (246703517967 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G039082P07AtanPositive.lo) = q11EdgeS004G039082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (493407035936 : Int) * 34359738368 = (15418969873 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G039082P07AtanPositive.hi) = q11EdgeS004G039082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G039082P07 : EV := ⟨⟨((12156848171 : Rat) / 274877906944), ((48627393141 : Rat) / 1099511627776)⟩, ⟨((170777118195 : Rat) / 1099511627776), ((170777119089 : Rat) / 1099511627776)⟩, ⟨((246703517967 : Rat) / 549755813888), ((15418969873 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS004G039082P07AtU_exact : edge q11EdgeS004G039082P07U q11EdgeS004G039082Y = q11EdgeS004G039082P07 := by
  refine q11Edge082_exact q11EdgeS004G039082P07U q11EdgeS004G039082Y q11EdgeS004G039082P07LogArgument q11EdgeS004G039082P07AtanArgument q11EdgeS004G039082P07LogValue q11EdgeS004G039082P07AtanValue q11EdgeS004G039082P07
    q11EdgeS004G039082P07LogArgument_exact q11EdgeS004G039082P07AtanArgument_exact q11EdgeS004G039082P07LogValue_exact q11EdgeS004G039082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082P07U = N3.frac (454396447686067910867) (896705263734262930625) := rfl
  have hBridge5 : q11EdgeS004G039082Y = N3.frac (1509887187070000000) (1434728421974820689) := rfl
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
  have hInt17 : 0 < (896705263734262930625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 896705263734262930624 rfl
  have hInt18 : (0 : Int) * 896705263734262930625 ≤ (454396447686067910867 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 454396447686067910867 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G039082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1434728421974820689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1434728421974820688 rfl
  have hInt22 : (0 : Int) * 1434728421974820689 ≤ (1509887187070000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1509887187070000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G039082P07LogValue.lo = N3.frac (170777118195) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G039082P07LogValue.hi = N3.frac (170777119089) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (170777118195 : Int) * (1099511627776 : Int) = (170777118195 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P07LogValue.lo) = N3.frac (170777118195) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (170777119089 : Int) * (1099511627776 : Int) = (170777119089 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P07LogValue.hi) = N3.frac (170777119089) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G039082P07AtanValue.lo = N3.frac (246703517967) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G039082P07AtanValue.hi = N3.frac (15418969873) (34359738368) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((170777118195 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-928734509581 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P07LogValue.lo) - (1 : Rat)) = N3.frac (-928734509581) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (896705263734262930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (985937864163766815155069911040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (454396447686067910867 : Int) * (-928734509581 : Int) * (985937864163766815155069911040000 : Int) = (-422013661997068803445324465516727 : Int) * 896705263734262930625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G039082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P07LogValue.lo) - (1 : Rat))) = N3.frac (-422013661997068803445324465516727) (985937864163766815155069911040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (6162111651023542594719186944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1509887187070000000 : Int) * (246703517967 : Int) * (6162111651023542594719186944 : Int) = (2910113131120834649114765625 : Int) * 1434728421974820689 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G039082Y * q11EdgeS004G039082P07AtanValue.lo) = N3.frac (2910113131120834649114765625) (6162111651023542594719186944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (985937864163766815155069911040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (6162111651023542594719186944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (985937864163766815155069911040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-422013661997068803445324465516727 : Int) * 6162111651023542594719186944 + (2910113131120834649114765625 : Int) * 985937864163766815155069911040000) * (985937864163766815155069911040000 : Int) = (43604438982264740413038034483273 : Int) * 985937864163766815155069911040000 * 6162111651023542594719186944 := rfl
  have hBridge57 : ((q11EdgeS004G039082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082P07AtanValue.lo)) = N3.frac (43604438982264740413038034483273) (985937864163766815155069911040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((170777119089 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-928734508687 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P07LogValue.hi) - (1 : Rat)) = N3.frac (-928734508687) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (896705263734262930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (985937864163766815155069911040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (454396447686067910867 : Int) * (-928734508687 : Int) * (985937864163766815155069911040000 : Int) = (-422013661590838379213979753201629 : Int) * 896705263734262930625 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G039082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P07LogValue.hi) - (1 : Rat))) = N3.frac (-422013661590838379213979753201629) (985937864163766815155069911040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (385131978188971412169949184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1509887187070000000 : Int) * (15418969873 : Int) * (385131978188971412169949184 : Int) = (181882070695789415172734375 : Int) * 1434728421974820689 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS004G039082Y * q11EdgeS004G039082P07AtanValue.hi) = N3.frac (181882070695789415172734375) (385131978188971412169949184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (985937864163766815155069911040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (385131978188971412169949184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (985937864163766815155069911040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-422013661590838379213979753201629 : Int) * 385131978188971412169949184 + (181882070695789415172734375 : Int) * 985937864163766815155069911040000) * (985937864163766815155069911040000 : Int) = (43604439390382523628220246798371 : Int) * 985937864163766815155069911040000 * 385131978188971412169949184 := rfl
  have hBridge77 : ((q11EdgeS004G039082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082P07AtanValue.hi)) = N3.frac (43604439390382523628220246798371) (985937864163766815155069911040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (985937864163766815155069911040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (48627392684 : Int) * 985937864163766815155069911040000 ≤ (43604438982264740413038034483273 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 933433321355912950488088442830848 rfl
  have hInt80 : (43604438982264740413038034483273 : Int) * 1099511627776 < ((48627392684 : Int)+1) * 985937864163766815155069911040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52504542807853864666981468209151 rfl
  have hBridge81 : (rdn ((q11EdgeS004G039082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082P07AtanValue.lo))) = N3.frac (48627392684) 1099511627776 := root129_rdn_cert (48627392684 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (985937864163766815155069911040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((48627393141 : Int)-1) * 985937864163766815155069911040000 < (43604439390382523628220246798371 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76015409935930378790444409552895 rfl
  have hInt84 : (43604439390382523628220246798371 : Int) * 1099511627776 ≤ (48627393141 : Int) * 985937864163766815155069911040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 909922454227836436364625501487104 rfl
  have hBridge85 : (rup ((q11EdgeS004G039082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082P07AtanValue.hi))) = N3.frac (48627393141) 1099511627776 := root129_rup_cert (48627393141 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G039082P07.g.lo = N3.frac (12156848171) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (48627392684 : Int) * 274877906944 = (12156848171 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G039082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082P07AtanValue.lo))) = q11EdgeS004G039082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G039082P07.g.hi = N3.frac (48627393141) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (48627393141 : Int) * 1099511627776 = (48627393141 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G039082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082P07AtanValue.hi))) = q11EdgeS004G039082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G039082P07.l.lo = N3.frac (170777118195) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (170777118195 : Int) * 1099511627776 = (170777118195 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P07LogValue.lo) = q11EdgeS004G039082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G039082P07.l.hi = N3.frac (170777119089) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (170777119089 : Int) * 1099511627776 = (170777119089 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P07LogValue.hi) = q11EdgeS004G039082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G039082P07.a.lo = N3.frac (246703517967) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (246703517967 : Int) * 549755813888 = (246703517967 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G039082P07AtanValue.lo = q11EdgeS004G039082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G039082P07.a.hi = N3.frac (15418969873) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (15418969873 : Int) * 34359738368 = (15418969873 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS004G039082P07AtanValue.hi = q11EdgeS004G039082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G039082P07_exact : edge (q11EdgeS004G039082X - pinnedEdge 7) q11EdgeS004G039082Y = q11EdgeS004G039082P07 := by
  rw [q11EdgeS004G039082P07U_exact]
  exact q11EdgeS004G039082P07AtU_exact

end Li2Lean.P0.Q11Data
end
