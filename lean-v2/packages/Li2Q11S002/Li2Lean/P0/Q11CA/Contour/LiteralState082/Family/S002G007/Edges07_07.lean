/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G007.Coordinates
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
def q11EdgeS002G007082P07U : Rat := ((199318631484015511403 : Rat) / 156955864582798375625)
def q11EdgeS002G007082P07LogArgument : Rat := ((40306295678325304717846229489707623028409 : Rat) / 24635143426933741507690776631138594140625)
def q11EdgeS002G007082P07AtanArgument : Rat := ((199318631484015511403 : Rat) / 24049507721875000000)
theorem q11EdgeS002G007082P07U_exact : q11EdgeS002G007082X - pinnedEdge 7 = q11EdgeS002G007082P07U := by
  have hBridge1 : q11EdgeS002G007082X = N3.frac (3007151833117309471849) (1255646916662387005000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156955864582798375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007151833117309471849 : Int) * 32 - (36 : Int) * 1255646916662387005000) * (156955864582798375625 : Int) = (199318631484015511403 : Int) * 1255646916662387005000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G007082X - pinnedEdge 7) = N3.frac (199318631484015511403) (156955864582798375625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G007082P07U = N3.frac (199318631484015511403) (156955864582798375625) := rfl
  have hInt9 : (156955864582798375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (156955864582798375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (199318631484015511403 : Int) * 156955864582798375625 = (199318631484015511403 : Int) * 156955864582798375625 := rfl
  have hBridge12 : (q11EdgeS002G007082X - pinnedEdge 7) = q11EdgeS002G007082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G007082P07LogArgument_exact : q11EdgeS002G007082P07U ^ 2 + q11EdgeS002G007082Y ^ 2 = q11EdgeS002G007082P07LogArgument := by
  have hBridge1 : q11EdgeS002G007082P07U = N3.frac (199318631484015511403) (156955864582798375625) := rfl
  have hInt2 : (156955864582798375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (156955864582798375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24635143426933741507690776631138594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (199318631484015511403 : Int) * (199318631484015511403 : Int) * (24635143426933741507690776631138594140625 : Int) = (39727916856660779465492713864707623028409 : Int) * 156955864582798375625 * 156955864582798375625 := rfl
  have hBridge6 : (q11EdgeS002G007082P07U * q11EdgeS002G007082P07U) = N3.frac (39727916856660779465492713864707623028409) (24635143426933741507690776631138594140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P07U ^ 2) = (q11EdgeS002G007082P07U * q11EdgeS002G007082P07U) := pow_two q11EdgeS002G007082P07U
  have hBridge8 : (q11EdgeS002G007082P07U ^ 2) = N3.frac (39727916856660779465492713864707623028409) (24635143426933741507690776631138594140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082Y = N3.frac (38479212355000000) (251129383332477401) := rfl
  have hInt10 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63065967172950378259688388175714801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38479212355000000 : Int) * (38479212355000000 : Int) * (63065967172950378259688388175714801 : Int) = (1480649783461184646025000000000000 : Int) * 251129383332477401 * 251129383332477401 := rfl
  have hBridge14 : (q11EdgeS002G007082Y * q11EdgeS002G007082Y) = N3.frac (1480649783461184646025000000000000) (63065967172950378259688388175714801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G007082Y ^ 2) = (q11EdgeS002G007082Y * q11EdgeS002G007082Y) := pow_two q11EdgeS002G007082Y
  have hBridge16 : (q11EdgeS002G007082Y ^ 2) = N3.frac (1480649783461184646025000000000000) (63065967172950378259688388175714801) := hBridge15.trans hBridge14
  have hInt17 : (24635143426933741507690776631138594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63065967172950378259688388175714801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24635143426933741507690776631138594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((39727916856660779465492713864707623028409 : Int) * 63065967172950378259688388175714801 + (1480649783461184646025000000000000 : Int) * 24635143426933741507690776631138594140625) * (24635143426933741507690776631138594140625 : Int) = (40306295678325304717846229489707623028409 : Int) * 24635143426933741507690776631138594140625 * 63065967172950378259688388175714801 := rfl
  have hBridge21 : ((q11EdgeS002G007082P07U ^ 2) + (q11EdgeS002G007082Y ^ 2)) = N3.frac (40306295678325304717846229489707623028409) (24635143426933741507690776631138594140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G007082P07LogArgument = N3.frac (40306295678325304717846229489707623028409) (24635143426933741507690776631138594140625) := rfl
  have hInt23 : (24635143426933741507690776631138594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24635143426933741507690776631138594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40306295678325304717846229489707623028409 : Int) * 24635143426933741507690776631138594140625 = (40306295678325304717846229489707623028409 : Int) * 24635143426933741507690776631138594140625 := rfl
  have hBridge26 : ((q11EdgeS002G007082P07U ^ 2) + (q11EdgeS002G007082Y ^ 2)) = q11EdgeS002G007082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G007082P07AtanArgument_exact : q11EdgeS002G007082P07U / q11EdgeS002G007082Y = q11EdgeS002G007082P07AtanArgument := by
  have hBridge1 : q11EdgeS002G007082P07U = N3.frac (199318631484015511403) (156955864582798375625) := rfl
  have hBridge2 : q11EdgeS002G007082Y = N3.frac (38479212355000000) (251129383332477401) := rfl
  have hInt3 : (156955864582798375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24049507721875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (38479212355000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (199318631484015511403 : Int) * 251129383332477401 * (24049507721875000000 : Int) = (199318631484015511403 : Int) * 156955864582798375625 * (38479212355000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G007082P07U / q11EdgeS002G007082Y) = N3.frac (199318631484015511403) (24049507721875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G007082P07AtanArgument = N3.frac (199318631484015511403) (24049507721875000000) := rfl
  have hInt10 : (24049507721875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24049507721875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (199318631484015511403 : Int) * 24049507721875000000 = (199318631484015511403 : Int) * 24049507721875000000 := rfl
  have hBridge13 : (q11EdgeS002G007082P07U / q11EdgeS002G007082Y) = q11EdgeS002G007082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G007082P07LogK : Int := 1
def q11EdgeS002G007082P07LogDown : Rat := ((899471945481 : Rat) / 1099511627776)
def q11EdgeS002G007082P07LogUp : Rat := ((449735972741 : Rat) / 549755813888)
def q11EdgeS002G007082P07LogY : Rat := ((-200039682295 : Rat) / 1998983573257)
theorem q11EdgeS002G007082P07LogK_exact : logRed q11EdgeS002G007082P07LogArgument = q11EdgeS002G007082P07LogK := by
  have hBridge1 : q11EdgeS002G007082P07LogArgument = N3.frac (40306295678325304717846229489707623028409) (24635143426933741507690776631138594140625) := rfl
  have hInt2 : (24635143426933741507690776631138594140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1233766693921755572171542683744916515636 : Int) * 40306295678325304717846229489707623028409 + (2018602623961654484808683124235934703493 : Int) * 24635143426933741507690776631138594140625 = 1 := rfl
  have hBridge4 : q11EdgeS002G007082P07LogArgument.num = (40306295678325304717846229489707623028409 : Int) ∧ q11EdgeS002G007082P07LogArgument.den = (24635143426933741507690776631138594140625 : Nat) := N3.canonical hInt2 (-1233766693921755572171542683744916515636) (2018602623961654484808683124235934703493) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 40306295678325304717846229489707623028409 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (40306295678325304717846229489707623028409 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 40306295678325304717846229489707623028409 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24635143426933741507690776631138594140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24635143426933741507690776631138594140625 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24635143426933741507690776631138594140625 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (24635143426933741507690776631138594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24635143426933741507690776631138594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40306295678325304717846229489707623028409 : Int) * 1 * (24635143426933741507690776631138594140625 : Int) = (40306295678325304717846229489707623028409 : Int) * 24635143426933741507690776631138594140625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G007082P07LogArgument / pow2z (0 : Int)) = N3.frac (40306295678325304717846229489707623028409) (24635143426933741507690776631138594140625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (24635143426933741507690776631138594140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24635143426933741507690776631138594140624 rfl
  have hInt41 : (4 : Int) * 24635143426933741507690776631138594140625 < (40306295678325304717846229489707623028409 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22378313327240948122775581944568492522726 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G007082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (134 : Int) - 134 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G007082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G007082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 40306295678325304717846229489707623028409 : Int) - (Nat.log2 24635143426933741507690776631138594140625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G007082P07LogArgument (0) he hBridge42
theorem q11EdgeS002G007082P07LogDown_exact : rdn (q11EdgeS002G007082P07LogArgument / pow2z q11EdgeS002G007082P07LogK) = q11EdgeS002G007082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G007082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G007082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G007082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P07LogArgument = N3.frac (40306295678325304717846229489707623028409) (24635143426933741507690776631138594140625) := rfl
  have hInt10 : (24635143426933741507690776631138594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49270286853867483015381553262277188281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40306295678325304717846229489707623028409 : Int) * 1 * (49270286853867483015381553262277188281250 : Int) = (40306295678325304717846229489707623028409 : Int) * 24635143426933741507690776631138594140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P07LogArgument / pow2z q11EdgeS002G007082P07LogK) = N3.frac (40306295678325304717846229489707623028409) (49270286853867483015381553262277188281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49270286853867483015381553262277188281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (899471945481 : Int) * 49270286853867483015381553262277188281250 ≤ (40306295678325304717846229489707623028409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41086175160350222752397642659290186957134 rfl
  have hInt18 : (40306295678325304717846229489707623028409 : Int) * 1099511627776 < ((899471945481 : Int)+1) * 49270286853867483015381553262277188281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8184111693517260262983910602987001324115 rfl
  have hBridge19 : (rdn (q11EdgeS002G007082P07LogArgument / pow2z q11EdgeS002G007082P07LogK)) = N3.frac (899471945481) 1099511627776 := root129_rdn_cert (899471945481 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G007082P07LogDown = N3.frac (899471945481) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (899471945481 : Int) * 1099511627776 = (899471945481 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G007082P07LogArgument / pow2z q11EdgeS002G007082P07LogK)) = q11EdgeS002G007082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G007082P07LogUp_exact : rup (q11EdgeS002G007082P07LogArgument / pow2z q11EdgeS002G007082P07LogK) = q11EdgeS002G007082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G007082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G007082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G007082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P07LogArgument = N3.frac (40306295678325304717846229489707623028409) (24635143426933741507690776631138594140625) := rfl
  have hInt10 : (24635143426933741507690776631138594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49270286853867483015381553262277188281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40306295678325304717846229489707623028409 : Int) * 1 * (49270286853867483015381553262277188281250 : Int) = (40306295678325304717846229489707623028409 : Int) * 24635143426933741507690776631138594140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P07LogArgument / pow2z q11EdgeS002G007082P07LogK) = N3.frac (40306295678325304717846229489707623028409) (49270286853867483015381553262277188281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49270286853867483015381553262277188281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((899471945482 : Int)-1) * 49270286853867483015381553262277188281250 < (40306295678325304717846229489707623028409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41086175160350222752397642659290186957133 rfl
  have hInt18 : (40306295678325304717846229489707623028409 : Int) * 1099511627776 ≤ (899471945482 : Int) * 49270286853867483015381553262277188281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8184111693517260262983910602987001324116 rfl
  have hBridge19 : (rup (q11EdgeS002G007082P07LogArgument / pow2z q11EdgeS002G007082P07LogK)) = N3.frac (899471945482) 1099511627776 := root129_rup_cert (899471945482 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G007082P07LogUp = N3.frac (449735972741) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (899471945482 : Int) * 549755813888 = (449735972741 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G007082P07LogArgument / pow2z q11EdgeS002G007082P07LogK)) = q11EdgeS002G007082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G007082P07LogY_exact : logCoordinate q11EdgeS002G007082P07LogDown = q11EdgeS002G007082P07LogY := by
  have hBridge1 : q11EdgeS002G007082P07LogDown = N3.frac (899471945481) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((899471945481 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-200039682295 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G007082P07LogDown - (1 : Rat)) = N3.frac (-200039682295) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((899471945481 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1998983573257 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G007082P07LogDown + (1 : Rat)) = N3.frac (1998983573257) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1998983573257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1998983573257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-200039682295 : Int) * 1099511627776 * (1998983573257 : Int) = (-200039682295 : Int) * 1099511627776 * (1998983573257 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G007082P07LogDown - (1 : Rat)) / (q11EdgeS002G007082P07LogDown + (1 : Rat))) = N3.frac (-200039682295) (1998983573257) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G007082P07LogDown = ((q11EdgeS002G007082P07LogDown - (1 : Rat)) / (q11EdgeS002G007082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G007082P07LogDown = N3.frac (-200039682295) (1998983573257) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G007082P07LogY = N3.frac (-200039682295) (1998983573257) := rfl
  have hInt23 : (1998983573257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1998983573257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-200039682295 : Int) * 1998983573257 = (-200039682295 : Int) * 1998983573257 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G007082P07LogDown = q11EdgeS002G007082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G007082P07LogH0 : Rat := ((708404829499099153284885432564591643160069807068719816297361039814996770063502209128887866015092915097444171962163143315414332 : Rat) / 706033791915204743743589058522313328727216067750127982777227376245415699034232511104578274613494267916231109125330740213767557)
def q11EdgeS002G007082P07LogH1 : Rat := ((59252424542861570906816762160243546802343776557199870461341558738630317618523919857046852360070873991 : Rat) / 176687992744672272041850419032445535588333085847442240309064055239727361771119303586272703712467471093)
def q11EdgeS002G007082P07LogH2 : Rat := ((44535695623658898709902326062151853534914987921116799075695009735362870497632 : Rat) / 221084650179822748187333090195651765084496004098004034645895466181155638913785)
def q11EdgeS002G007082P07LogH3 : Rat := ((1593195659150839730681223535648267905097178848088399 : Rat) / 11065476897633372426967039003987477170085646417095893)
def q11EdgeS002G007082P07LogH4 : Rat := ((44315431458098723569671764 : Rat) / 395597597288981064673216851)
def q11EdgeS002G007082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G007082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G007082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G007082P07LogP1 : Rat := ((40015874492684536467025 : Rat) / 3995935326151323885588049)
def q11EdgeS002G007082P07LogP2 : Rat := ((1601270211414280908763807583427287068912350625 : Rat) / 15967499130784087196200633483387412943846531626401)
def q11EdgeS002G007082P07LogP3 : Rat := ((64076227808828298514798133812380221760997395589831485706225550640625 : Rat) / 63805093846990692117556447386912486315871862654546618945424376964258481649)
def q11EdgeS002G007082P07LogP4 : Rat := ((2564066289962735877550616507922190398972188953871830224567503178719286621920818662937890625 : Rat) / 254961028491590580146970301634120541974506617384476537242516674227600810636535791610783122240212801)
def q11EdgeS002G007082P07LogP5 : Rat := ((102603354850072115112359940994759406741942218115955733138339535538038069747144093206411907368046625455443369140625 : Rat) / 1018807780541420986642985654433352566705939491702926382073921177843312697019094532618439068706340934944056434524286782415249)
def q11EdgeS002G007082P07LogP6 : Rat := ((4105762970208860973519152641020302034840628500775187411767428416715517752151748221951589287541198326575768401109618533903986347900390625 : Rat) / 4071090000823289478783344650320413800915578523986750387664827876044455964750148012715819445649671805466988850777165516592349725220971480034869759201)
theorem q11EdgeS002G007082P07LogH6_exact : hsum (q11EdgeS002G007082P07LogY ^ 2) 6 0 = q11EdgeS002G007082P07LogH6 := by
  have hBridge1 : q11EdgeS002G007082P07LogY = N3.frac (-200039682295) (1998983573257) := rfl
  have hInt2 : (1998983573257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1998983573257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3995935326151323885588049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-200039682295 : Int) * (-200039682295 : Int) * (3995935326151323885588049 : Int) = (40015874492684536467025 : Int) * 1998983573257 * 1998983573257 := rfl
  have hBridge6 : (q11EdgeS002G007082P07LogY * q11EdgeS002G007082P07LogY) = N3.frac (40015874492684536467025) (3995935326151323885588049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P07LogY ^ 2) = (q11EdgeS002G007082P07LogY * q11EdgeS002G007082P07LogY) := pow_two q11EdgeS002G007082P07LogY
  have hBridge8 : (q11EdgeS002G007082P07LogY ^ 2) = N3.frac (40015874492684536467025) (3995935326151323885588049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G007082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G007082P07LogH5_exact : hsum (q11EdgeS002G007082P07LogY ^ 2) 5 1 = q11EdgeS002G007082P07LogH5 := by
  have hBridge1 : q11EdgeS002G007082P07LogY = N3.frac (-200039682295) (1998983573257) := rfl
  have hInt2 : (1998983573257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1998983573257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3995935326151323885588049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-200039682295 : Int) * (-200039682295 : Int) * (3995935326151323885588049 : Int) = (40015874492684536467025 : Int) * 1998983573257 * 1998983573257 := rfl
  have hBridge6 : (q11EdgeS002G007082P07LogY * q11EdgeS002G007082P07LogY) = N3.frac (40015874492684536467025) (3995935326151323885588049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P07LogY ^ 2) = (q11EdgeS002G007082P07LogY * q11EdgeS002G007082P07LogY) := pow_two q11EdgeS002G007082P07LogY
  have hBridge8 : (q11EdgeS002G007082P07LogY ^ 2) = N3.frac (40015874492684536467025) (3995935326151323885588049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3995935326151323885588049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40015874492684536467025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3995935326151323885588049 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G007082P07LogY ^ 2) * q11EdgeS002G007082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G007082P07LogY ^ 2) * q11EdgeS002G007082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G007082P07LogY ^ 2) * q11EdgeS002G007082P07LogH6)) = q11EdgeS002G007082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082P07LogY ^ 2) 5 0 q11EdgeS002G007082P07LogH6 q11EdgeS002G007082P07LogH5 q11EdgeS002G007082P07LogH6_exact hBridge32
theorem q11EdgeS002G007082P07LogH4_exact : hsum (q11EdgeS002G007082P07LogY ^ 2) 4 2 = q11EdgeS002G007082P07LogH4 := by
  have hBridge1 : q11EdgeS002G007082P07LogY = N3.frac (-200039682295) (1998983573257) := rfl
  have hInt2 : (1998983573257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1998983573257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3995935326151323885588049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-200039682295 : Int) * (-200039682295 : Int) * (3995935326151323885588049 : Int) = (40015874492684536467025 : Int) * 1998983573257 * 1998983573257 := rfl
  have hBridge6 : (q11EdgeS002G007082P07LogY * q11EdgeS002G007082P07LogY) = N3.frac (40015874492684536467025) (3995935326151323885588049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P07LogY ^ 2) = (q11EdgeS002G007082P07LogY * q11EdgeS002G007082P07LogY) := pow_two q11EdgeS002G007082P07LogY
  have hBridge8 : (q11EdgeS002G007082P07LogY ^ 2) = N3.frac (40015874492684536467025) (3995935326151323885588049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P07LogH4 = N3.frac (44315431458098723569671764) (395597597288981064673216851) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3995935326151323885588049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43955288587664562741468539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40015874492684536467025 : Int) * (1 : Int) * (43955288587664562741468539 : Int) = (40015874492684536467025 : Int) * 3995935326151323885588049 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G007082P07LogY ^ 2) * q11EdgeS002G007082P07LogH5) = N3.frac (40015874492684536467025) (43955288587664562741468539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43955288587664562741468539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (395597597288981064673216851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43955288587664562741468539 + (40015874492684536467025 : Int) * 9) * (395597597288981064673216851 : Int) = (44315431458098723569671764 : Int) * 9 * 43955288587664562741468539 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G007082P07LogY ^ 2) * q11EdgeS002G007082P07LogH5)) = N3.frac (44315431458098723569671764) (395597597288981064673216851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (395597597288981064673216851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (395597597288981064673216851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44315431458098723569671764 : Int) * 395597597288981064673216851 = (44315431458098723569671764 : Int) * 395597597288981064673216851 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G007082P07LogY ^ 2) * q11EdgeS002G007082P07LogH5)) = q11EdgeS002G007082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082P07LogY ^ 2) 4 1 q11EdgeS002G007082P07LogH5 q11EdgeS002G007082P07LogH4 q11EdgeS002G007082P07LogH5_exact hBridge32
theorem q11EdgeS002G007082P07LogH3_exact : hsum (q11EdgeS002G007082P07LogY ^ 2) 3 3 = q11EdgeS002G007082P07LogH3 := by
  have hBridge1 : q11EdgeS002G007082P07LogY = N3.frac (-200039682295) (1998983573257) := rfl
  have hInt2 : (1998983573257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1998983573257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3995935326151323885588049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-200039682295 : Int) * (-200039682295 : Int) * (3995935326151323885588049 : Int) = (40015874492684536467025 : Int) * 1998983573257 * 1998983573257 := rfl
  have hBridge6 : (q11EdgeS002G007082P07LogY * q11EdgeS002G007082P07LogY) = N3.frac (40015874492684536467025) (3995935326151323885588049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P07LogY ^ 2) = (q11EdgeS002G007082P07LogY * q11EdgeS002G007082P07LogY) := pow_two q11EdgeS002G007082P07LogY
  have hBridge8 : (q11EdgeS002G007082P07LogY ^ 2) = N3.frac (40015874492684536467025) (3995935326151323885588049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P07LogH3 = N3.frac (1593195659150839730681223535648267905097178848088399) (11065476897633372426967039003987477170085646417095893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082P07LogH4 = N3.frac (44315431458098723569671764) (395597597288981064673216851) := rfl
  have hInt19 : (3995935326151323885588049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (395597597288981064673216851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1580782413947624632423862714855353881440806631013699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40015874492684536467025 : Int) * (44315431458098723569671764 : Int) * (1580782413947624632423862714855353881440806631013699 : Int) = (1773320743316442608194402970416289093767459582100 : Int) * 3995935326151323885588049 * 395597597288981064673216851 := rfl
  have hBridge23 : ((q11EdgeS002G007082P07LogY ^ 2) * q11EdgeS002G007082P07LogH4) = N3.frac (1773320743316442608194402970416289093767459582100) (1580782413947624632423862714855353881440806631013699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1580782413947624632423862714855353881440806631013699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11065476897633372426967039003987477170085646417095893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1580782413947624632423862714855353881440806631013699 + (1773320743316442608194402970416289093767459582100 : Int) * 7) * (11065476897633372426967039003987477170085646417095893 : Int) = (1593195659150839730681223535648267905097178848088399 : Int) * 7 * 1580782413947624632423862714855353881440806631013699 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G007082P07LogY ^ 2) * q11EdgeS002G007082P07LogH4)) = N3.frac (1593195659150839730681223535648267905097178848088399) (11065476897633372426967039003987477170085646417095893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11065476897633372426967039003987477170085646417095893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11065476897633372426967039003987477170085646417095893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1593195659150839730681223535648267905097178848088399 : Int) * 11065476897633372426967039003987477170085646417095893 = (1593195659150839730681223535648267905097178848088399 : Int) * 11065476897633372426967039003987477170085646417095893 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G007082P07LogY ^ 2) * q11EdgeS002G007082P07LogH4)) = q11EdgeS002G007082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082P07LogY ^ 2) 3 2 q11EdgeS002G007082P07LogH4 q11EdgeS002G007082P07LogH3 q11EdgeS002G007082P07LogH4_exact hBridge32
theorem q11EdgeS002G007082P07LogH2_exact : hsum (q11EdgeS002G007082P07LogY ^ 2) 2 4 = q11EdgeS002G007082P07LogH2 := by
  have hBridge1 : q11EdgeS002G007082P07LogY = N3.frac (-200039682295) (1998983573257) := rfl
  have hInt2 : (1998983573257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1998983573257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3995935326151323885588049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-200039682295 : Int) * (-200039682295 : Int) * (3995935326151323885588049 : Int) = (40015874492684536467025 : Int) * 1998983573257 * 1998983573257 := rfl
  have hBridge6 : (q11EdgeS002G007082P07LogY * q11EdgeS002G007082P07LogY) = N3.frac (40015874492684536467025) (3995935326151323885588049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P07LogY ^ 2) = (q11EdgeS002G007082P07LogY * q11EdgeS002G007082P07LogY) := pow_two q11EdgeS002G007082P07LogY
  have hBridge8 : (q11EdgeS002G007082P07LogY ^ 2) = N3.frac (40015874492684536467025) (3995935326151323885588049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P07LogH2 = N3.frac (44535695623658898709902326062151853534914987921116799075695009735362870497632) (221084650179822748187333090195651765084496004098004034645895466181155638913785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082P07LogH3 = N3.frac (1593195659150839730681223535648267905097178848088399) (11065476897633372426967039003987477170085646417095893) := rfl
  have hInt19 : (3995935326151323885588049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11065476897633372426967039003987477170085646417095893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44216930035964549637466618039130353016899200819600806929179093236231127782757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40015874492684536467025 : Int) * (1593195659150839730681223535648267905097178848088399 : Int) * (44216930035964549637466618039130353016899200819600806929179093236231127782757 : Int) = (63753117538869814487141604604300103603157420303198429303183299826348542975 : Int) * 3995935326151323885588049 * 11065476897633372426967039003987477170085646417095893 := rfl
  have hBridge23 : ((q11EdgeS002G007082P07LogY ^ 2) * q11EdgeS002G007082P07LogH3) = N3.frac (63753117538869814487141604604300103603157420303198429303183299826348542975) (44216930035964549637466618039130353016899200819600806929179093236231127782757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44216930035964549637466618039130353016899200819600806929179093236231127782757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (221084650179822748187333090195651765084496004098004034645895466181155638913785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44216930035964549637466618039130353016899200819600806929179093236231127782757 + (63753117538869814487141604604300103603157420303198429303183299826348542975 : Int) * 5) * (221084650179822748187333090195651765084496004098004034645895466181155638913785 : Int) = (44535695623658898709902326062151853534914987921116799075695009735362870497632 : Int) * 5 * 44216930035964549637466618039130353016899200819600806929179093236231127782757 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G007082P07LogY ^ 2) * q11EdgeS002G007082P07LogH3)) = N3.frac (44535695623658898709902326062151853534914987921116799075695009735362870497632) (221084650179822748187333090195651765084496004098004034645895466181155638913785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (221084650179822748187333090195651765084496004098004034645895466181155638913785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (221084650179822748187333090195651765084496004098004034645895466181155638913785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44535695623658898709902326062151853534914987921116799075695009735362870497632 : Int) * 221084650179822748187333090195651765084496004098004034645895466181155638913785 = (44535695623658898709902326062151853534914987921116799075695009735362870497632 : Int) * 221084650179822748187333090195651765084496004098004034645895466181155638913785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G007082P07LogY ^ 2) * q11EdgeS002G007082P07LogH3)) = q11EdgeS002G007082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082P07LogY ^ 2) 2 3 q11EdgeS002G007082P07LogH3 q11EdgeS002G007082P07LogH2 q11EdgeS002G007082P07LogH3_exact hBridge32
theorem q11EdgeS002G007082P07LogH1_exact : hsum (q11EdgeS002G007082P07LogY ^ 2) 1 5 = q11EdgeS002G007082P07LogH1 := by
  have hBridge1 : q11EdgeS002G007082P07LogY = N3.frac (-200039682295) (1998983573257) := rfl
  have hInt2 : (1998983573257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1998983573257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3995935326151323885588049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-200039682295 : Int) * (-200039682295 : Int) * (3995935326151323885588049 : Int) = (40015874492684536467025 : Int) * 1998983573257 * 1998983573257 := rfl
  have hBridge6 : (q11EdgeS002G007082P07LogY * q11EdgeS002G007082P07LogY) = N3.frac (40015874492684536467025) (3995935326151323885588049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P07LogY ^ 2) = (q11EdgeS002G007082P07LogY * q11EdgeS002G007082P07LogY) := pow_two q11EdgeS002G007082P07LogY
  have hBridge8 : (q11EdgeS002G007082P07LogY ^ 2) = N3.frac (40015874492684536467025) (3995935326151323885588049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P07LogH1 = N3.frac (59252424542861570906816762160243546802343776557199870461341558738630317618523919857046852360070873991) (176687992744672272041850419032445535588333085847442240309064055239727361771119303586272703712467471093) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082P07LogH2 = N3.frac (44535695623658898709902326062151853534914987921116799075695009735362870497632) (221084650179822748187333090195651765084496004098004034645895466181155638913785) := rfl
  have hInt19 : (3995935326151323885588049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (221084650179822748187333090195651765084496004098004034645895466181155638913785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (176687992744672272041850419032445535588333085847442240309064055239727361771119303586272703712467471093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40015874492684536467025 : Int) * (44535695623658898709902326062151853534914987921116799075695009735362870497632 : Int) * (176687992744672272041850419032445535588333085847442240309064055239727361771119303586272703712467471093 : Int) = (356426961304146892866622482761701606232747941385790358320206992054530361484151994955951122581716960 : Int) * 3995935326151323885588049 * 221084650179822748187333090195651765084496004098004034645895466181155638913785 := rfl
  have hBridge23 : ((q11EdgeS002G007082P07LogY ^ 2) * q11EdgeS002G007082P07LogH2) = N3.frac (356426961304146892866622482761701606232747941385790358320206992054530361484151994955951122581716960) (176687992744672272041850419032445535588333085847442240309064055239727361771119303586272703712467471093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (176687992744672272041850419032445535588333085847442240309064055239727361771119303586272703712467471093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (176687992744672272041850419032445535588333085847442240309064055239727361771119303586272703712467471093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 176687992744672272041850419032445535588333085847442240309064055239727361771119303586272703712467471093 + (356426961304146892866622482761701606232747941385790358320206992054530361484151994955951122581716960 : Int) * 3) * (176687992744672272041850419032445535588333085847442240309064055239727361771119303586272703712467471093 : Int) = (59252424542861570906816762160243546802343776557199870461341558738630317618523919857046852360070873991 : Int) * 3 * 176687992744672272041850419032445535588333085847442240309064055239727361771119303586272703712467471093 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G007082P07LogY ^ 2) * q11EdgeS002G007082P07LogH2)) = N3.frac (59252424542861570906816762160243546802343776557199870461341558738630317618523919857046852360070873991) (176687992744672272041850419032445535588333085847442240309064055239727361771119303586272703712467471093) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (176687992744672272041850419032445535588333085847442240309064055239727361771119303586272703712467471093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (176687992744672272041850419032445535588333085847442240309064055239727361771119303586272703712467471093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (59252424542861570906816762160243546802343776557199870461341558738630317618523919857046852360070873991 : Int) * 176687992744672272041850419032445535588333085847442240309064055239727361771119303586272703712467471093 = (59252424542861570906816762160243546802343776557199870461341558738630317618523919857046852360070873991 : Int) * 176687992744672272041850419032445535588333085847442240309064055239727361771119303586272703712467471093 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G007082P07LogY ^ 2) * q11EdgeS002G007082P07LogH2)) = q11EdgeS002G007082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082P07LogY ^ 2) 1 4 q11EdgeS002G007082P07LogH2 q11EdgeS002G007082P07LogH1 q11EdgeS002G007082P07LogH2_exact hBridge32
theorem q11EdgeS002G007082P07LogH0_exact : hsum (q11EdgeS002G007082P07LogY ^ 2) 0 6 = q11EdgeS002G007082P07LogH0 := by
  have hBridge1 : q11EdgeS002G007082P07LogY = N3.frac (-200039682295) (1998983573257) := rfl
  have hInt2 : (1998983573257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1998983573257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3995935326151323885588049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-200039682295 : Int) * (-200039682295 : Int) * (3995935326151323885588049 : Int) = (40015874492684536467025 : Int) * 1998983573257 * 1998983573257 := rfl
  have hBridge6 : (q11EdgeS002G007082P07LogY * q11EdgeS002G007082P07LogY) = N3.frac (40015874492684536467025) (3995935326151323885588049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P07LogY ^ 2) = (q11EdgeS002G007082P07LogY * q11EdgeS002G007082P07LogY) := pow_two q11EdgeS002G007082P07LogY
  have hBridge8 : (q11EdgeS002G007082P07LogY ^ 2) = N3.frac (40015874492684536467025) (3995935326151323885588049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082P07LogH0 = N3.frac (708404829499099153284885432564591643160069807068719816297361039814996770063502209128887866015092915097444171962163143315414332) (706033791915204743743589058522313328727216067750127982777227376245415699034232511104578274613494267916231109125330740213767557) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082P07LogH1 = N3.frac (59252424542861570906816762160243546802343776557199870461341558738630317618523919857046852360070873991) (176687992744672272041850419032445535588333085847442240309064055239727361771119303586272703712467471093) := rfl
  have hInt19 : (3995935326151323885588049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (176687992744672272041850419032445535588333085847442240309064055239727361771119303586272703712467471093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (706033791915204743743589058522313328727216067750127982777227376245415699034232511104578274613494267916231109125330740213767557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40015874492684536467025 : Int) * (59252424542861570906816762160243546802343776557199870461341558738630317618523919857046852360070873991 : Int) * (706033791915204743743589058522313328727216067750127982777227376245415699034232511104578274613494267916231109125330740213767557 : Int) = (2371037583894409541296374042278314432853739318591833520133663569581071029269698024309591401598647181213062836832403101646775 : Int) * 3995935326151323885588049 * 176687992744672272041850419032445535588333085847442240309064055239727361771119303586272703712467471093 := rfl
  have hBridge23 : ((q11EdgeS002G007082P07LogY ^ 2) * q11EdgeS002G007082P07LogH1) = N3.frac (2371037583894409541296374042278314432853739318591833520133663569581071029269698024309591401598647181213062836832403101646775) (706033791915204743743589058522313328727216067750127982777227376245415699034232511104578274613494267916231109125330740213767557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (706033791915204743743589058522313328727216067750127982777227376245415699034232511104578274613494267916231109125330740213767557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (706033791915204743743589058522313328727216067750127982777227376245415699034232511104578274613494267916231109125330740213767557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 706033791915204743743589058522313328727216067750127982777227376245415699034232511104578274613494267916231109125330740213767557 + (2371037583894409541296374042278314432853739318591833520133663569581071029269698024309591401598647181213062836832403101646775 : Int) * 1) * (706033791915204743743589058522313328727216067750127982777227376245415699034232511104578274613494267916231109125330740213767557 : Int) = (708404829499099153284885432564591643160069807068719816297361039814996770063502209128887866015092915097444171962163143315414332 : Int) * 1 * 706033791915204743743589058522313328727216067750127982777227376245415699034232511104578274613494267916231109125330740213767557 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G007082P07LogY ^ 2) * q11EdgeS002G007082P07LogH1)) = N3.frac (708404829499099153284885432564591643160069807068719816297361039814996770063502209128887866015092915097444171962163143315414332) (706033791915204743743589058522313328727216067750127982777227376245415699034232511104578274613494267916231109125330740213767557) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (706033791915204743743589058522313328727216067750127982777227376245415699034232511104578274613494267916231109125330740213767557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (706033791915204743743589058522313328727216067750127982777227376245415699034232511104578274613494267916231109125330740213767557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (708404829499099153284885432564591643160069807068719816297361039814996770063502209128887866015092915097444171962163143315414332 : Int) * 706033791915204743743589058522313328727216067750127982777227376245415699034232511104578274613494267916231109125330740213767557 = (708404829499099153284885432564591643160069807068719816297361039814996770063502209128887866015092915097444171962163143315414332 : Int) * 706033791915204743743589058522313328727216067750127982777227376245415699034232511104578274613494267916231109125330740213767557 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G007082P07LogY ^ 2) * q11EdgeS002G007082P07LogH1)) = q11EdgeS002G007082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082P07LogY ^ 2) 0 5 q11EdgeS002G007082P07LogH1 q11EdgeS002G007082P07LogH0 q11EdgeS002G007082P07LogH1_exact hBridge32
theorem q11EdgeS002G007082P07LogP0_exact : (q11EdgeS002G007082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G007082P07LogP0 := by
  have hBridge1 : q11EdgeS002G007082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G007082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G007082P07LogP1_exact : (q11EdgeS002G007082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G007082P07LogP1 := by
  have hBridge1 : q11EdgeS002G007082P07LogP1 = N3.frac (40015874492684536467025) (3995935326151323885588049) := rfl
  have hBridge2 : q11EdgeS002G007082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G007082P07LogY = N3.frac (-200039682295) (1998983573257) := rfl
  have hInt4 : (1998983573257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1998983573257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3995935326151323885588049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-200039682295 : Int) * (-200039682295 : Int) * (3995935326151323885588049 : Int) = (40015874492684536467025 : Int) * 1998983573257 * 1998983573257 := rfl
  have hBridge8 : (q11EdgeS002G007082P07LogY * q11EdgeS002G007082P07LogY) = N3.frac (40015874492684536467025) (3995935326151323885588049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P07LogY ^ 2) = (q11EdgeS002G007082P07LogY * q11EdgeS002G007082P07LogY) := pow_two q11EdgeS002G007082P07LogY
  have hBridge10 : (q11EdgeS002G007082P07LogY ^ 2) = N3.frac (40015874492684536467025) (3995935326151323885588049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3995935326151323885588049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3995935326151323885588049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (40015874492684536467025 : Int) * (3995935326151323885588049 : Int) = (40015874492684536467025 : Int) * 1 * 3995935326151323885588049 := rfl
  have hBridge15 : (q11EdgeS002G007082P07LogP0 * (q11EdgeS002G007082P07LogY ^ 2)) = N3.frac (40015874492684536467025) (3995935326151323885588049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3995935326151323885588049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3995935326151323885588049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40015874492684536467025 : Int) * 3995935326151323885588049 = (40015874492684536467025 : Int) * 3995935326151323885588049 := rfl
  have hBridge19 : (q11EdgeS002G007082P07LogP0 * (q11EdgeS002G007082P07LogY ^ 2)) = q11EdgeS002G007082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P07LogY ^ 2) 0 q11EdgeS002G007082P07LogP0 q11EdgeS002G007082P07LogP1 q11EdgeS002G007082P07LogP0_exact hBridge19
theorem q11EdgeS002G007082P07LogP2_exact : (q11EdgeS002G007082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G007082P07LogP2 := by
  have hBridge1 : q11EdgeS002G007082P07LogP2 = N3.frac (1601270211414280908763807583427287068912350625) (15967499130784087196200633483387412943846531626401) := rfl
  have hBridge2 : q11EdgeS002G007082P07LogP1 = N3.frac (40015874492684536467025) (3995935326151323885588049) := rfl
  have hBridge3 : q11EdgeS002G007082P07LogY = N3.frac (-200039682295) (1998983573257) := rfl
  have hInt4 : (1998983573257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1998983573257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3995935326151323885588049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-200039682295 : Int) * (-200039682295 : Int) * (3995935326151323885588049 : Int) = (40015874492684536467025 : Int) * 1998983573257 * 1998983573257 := rfl
  have hBridge8 : (q11EdgeS002G007082P07LogY * q11EdgeS002G007082P07LogY) = N3.frac (40015874492684536467025) (3995935326151323885588049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P07LogY ^ 2) = (q11EdgeS002G007082P07LogY * q11EdgeS002G007082P07LogY) := pow_two q11EdgeS002G007082P07LogY
  have hBridge10 : (q11EdgeS002G007082P07LogY ^ 2) = N3.frac (40015874492684536467025) (3995935326151323885588049) := hBridge9.trans hBridge8
  have hInt11 : (3995935326151323885588049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3995935326151323885588049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15967499130784087196200633483387412943846531626401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40015874492684536467025 : Int) * (40015874492684536467025 : Int) * (15967499130784087196200633483387412943846531626401 : Int) = (1601270211414280908763807583427287068912350625 : Int) * 3995935326151323885588049 * 3995935326151323885588049 := rfl
  have hBridge15 : (q11EdgeS002G007082P07LogP1 * (q11EdgeS002G007082P07LogY ^ 2)) = N3.frac (1601270211414280908763807583427287068912350625) (15967499130784087196200633483387412943846531626401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15967499130784087196200633483387412943846531626401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15967499130784087196200633483387412943846531626401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1601270211414280908763807583427287068912350625 : Int) * 15967499130784087196200633483387412943846531626401 = (1601270211414280908763807583427287068912350625 : Int) * 15967499130784087196200633483387412943846531626401 := rfl
  have hBridge19 : (q11EdgeS002G007082P07LogP1 * (q11EdgeS002G007082P07LogY ^ 2)) = q11EdgeS002G007082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P07LogY ^ 2) 1 q11EdgeS002G007082P07LogP1 q11EdgeS002G007082P07LogP2 q11EdgeS002G007082P07LogP1_exact hBridge19
theorem q11EdgeS002G007082P07LogP3_exact : (q11EdgeS002G007082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G007082P07LogP3 := by
  have hBridge1 : q11EdgeS002G007082P07LogP3 = N3.frac (64076227808828298514798133812380221760997395589831485706225550640625) (63805093846990692117556447386912486315871862654546618945424376964258481649) := rfl
  have hBridge2 : q11EdgeS002G007082P07LogP2 = N3.frac (1601270211414280908763807583427287068912350625) (15967499130784087196200633483387412943846531626401) := rfl
  have hBridge3 : q11EdgeS002G007082P07LogY = N3.frac (-200039682295) (1998983573257) := rfl
  have hInt4 : (1998983573257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1998983573257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3995935326151323885588049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-200039682295 : Int) * (-200039682295 : Int) * (3995935326151323885588049 : Int) = (40015874492684536467025 : Int) * 1998983573257 * 1998983573257 := rfl
  have hBridge8 : (q11EdgeS002G007082P07LogY * q11EdgeS002G007082P07LogY) = N3.frac (40015874492684536467025) (3995935326151323885588049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P07LogY ^ 2) = (q11EdgeS002G007082P07LogY * q11EdgeS002G007082P07LogY) := pow_two q11EdgeS002G007082P07LogY
  have hBridge10 : (q11EdgeS002G007082P07LogY ^ 2) = N3.frac (40015874492684536467025) (3995935326151323885588049) := hBridge9.trans hBridge8
  have hInt11 : (15967499130784087196200633483387412943846531626401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3995935326151323885588049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (63805093846990692117556447386912486315871862654546618945424376964258481649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1601270211414280908763807583427287068912350625 : Int) * (40015874492684536467025 : Int) * (63805093846990692117556447386912486315871862654546618945424376964258481649 : Int) = (64076227808828298514798133812380221760997395589831485706225550640625 : Int) * 15967499130784087196200633483387412943846531626401 * 3995935326151323885588049 := rfl
  have hBridge15 : (q11EdgeS002G007082P07LogP2 * (q11EdgeS002G007082P07LogY ^ 2)) = N3.frac (64076227808828298514798133812380221760997395589831485706225550640625) (63805093846990692117556447386912486315871862654546618945424376964258481649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (63805093846990692117556447386912486315871862654546618945424376964258481649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (63805093846990692117556447386912486315871862654546618945424376964258481649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (64076227808828298514798133812380221760997395589831485706225550640625 : Int) * 63805093846990692117556447386912486315871862654546618945424376964258481649 = (64076227808828298514798133812380221760997395589831485706225550640625 : Int) * 63805093846990692117556447386912486315871862654546618945424376964258481649 := rfl
  have hBridge19 : (q11EdgeS002G007082P07LogP2 * (q11EdgeS002G007082P07LogY ^ 2)) = q11EdgeS002G007082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P07LogY ^ 2) 2 q11EdgeS002G007082P07LogP2 q11EdgeS002G007082P07LogP3 q11EdgeS002G007082P07LogP2_exact hBridge19
theorem q11EdgeS002G007082P07LogP4_exact : (q11EdgeS002G007082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G007082P07LogP4 := by
  have hBridge1 : q11EdgeS002G007082P07LogP4 = N3.frac (2564066289962735877550616507922190398972188953871830224567503178719286621920818662937890625) (254961028491590580146970301634120541974506617384476537242516674227600810636535791610783122240212801) := rfl
  have hBridge2 : q11EdgeS002G007082P07LogP3 = N3.frac (64076227808828298514798133812380221760997395589831485706225550640625) (63805093846990692117556447386912486315871862654546618945424376964258481649) := rfl
  have hBridge3 : q11EdgeS002G007082P07LogY = N3.frac (-200039682295) (1998983573257) := rfl
  have hInt4 : (1998983573257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1998983573257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3995935326151323885588049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-200039682295 : Int) * (-200039682295 : Int) * (3995935326151323885588049 : Int) = (40015874492684536467025 : Int) * 1998983573257 * 1998983573257 := rfl
  have hBridge8 : (q11EdgeS002G007082P07LogY * q11EdgeS002G007082P07LogY) = N3.frac (40015874492684536467025) (3995935326151323885588049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P07LogY ^ 2) = (q11EdgeS002G007082P07LogY * q11EdgeS002G007082P07LogY) := pow_two q11EdgeS002G007082P07LogY
  have hBridge10 : (q11EdgeS002G007082P07LogY ^ 2) = N3.frac (40015874492684536467025) (3995935326151323885588049) := hBridge9.trans hBridge8
  have hInt11 : (63805093846990692117556447386912486315871862654546618945424376964258481649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3995935326151323885588049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (254961028491590580146970301634120541974506617384476537242516674227600810636535791610783122240212801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (64076227808828298514798133812380221760997395589831485706225550640625 : Int) * (40015874492684536467025 : Int) * (254961028491590580146970301634120541974506617384476537242516674227600810636535791610783122240212801 : Int) = (2564066289962735877550616507922190398972188953871830224567503178719286621920818662937890625 : Int) * 63805093846990692117556447386912486315871862654546618945424376964258481649 * 3995935326151323885588049 := rfl
  have hBridge15 : (q11EdgeS002G007082P07LogP3 * (q11EdgeS002G007082P07LogY ^ 2)) = N3.frac (2564066289962735877550616507922190398972188953871830224567503178719286621920818662937890625) (254961028491590580146970301634120541974506617384476537242516674227600810636535791610783122240212801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (254961028491590580146970301634120541974506617384476537242516674227600810636535791610783122240212801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (254961028491590580146970301634120541974506617384476537242516674227600810636535791610783122240212801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2564066289962735877550616507922190398972188953871830224567503178719286621920818662937890625 : Int) * 254961028491590580146970301634120541974506617384476537242516674227600810636535791610783122240212801 = (2564066289962735877550616507922190398972188953871830224567503178719286621920818662937890625 : Int) * 254961028491590580146970301634120541974506617384476537242516674227600810636535791610783122240212801 := rfl
  have hBridge19 : (q11EdgeS002G007082P07LogP3 * (q11EdgeS002G007082P07LogY ^ 2)) = q11EdgeS002G007082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P07LogY ^ 2) 3 q11EdgeS002G007082P07LogP3 q11EdgeS002G007082P07LogP4 q11EdgeS002G007082P07LogP3_exact hBridge19
theorem q11EdgeS002G007082P07LogP5_exact : (q11EdgeS002G007082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G007082P07LogP5 := by
  have hBridge1 : q11EdgeS002G007082P07LogP5 = N3.frac (102603354850072115112359940994759406741942218115955733138339535538038069747144093206411907368046625455443369140625) (1018807780541420986642985654433352566705939491702926382073921177843312697019094532618439068706340934944056434524286782415249) := rfl
  have hBridge2 : q11EdgeS002G007082P07LogP4 = N3.frac (2564066289962735877550616507922190398972188953871830224567503178719286621920818662937890625) (254961028491590580146970301634120541974506617384476537242516674227600810636535791610783122240212801) := rfl
  have hBridge3 : q11EdgeS002G007082P07LogY = N3.frac (-200039682295) (1998983573257) := rfl
  have hInt4 : (1998983573257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1998983573257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3995935326151323885588049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-200039682295 : Int) * (-200039682295 : Int) * (3995935326151323885588049 : Int) = (40015874492684536467025 : Int) * 1998983573257 * 1998983573257 := rfl
  have hBridge8 : (q11EdgeS002G007082P07LogY * q11EdgeS002G007082P07LogY) = N3.frac (40015874492684536467025) (3995935326151323885588049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P07LogY ^ 2) = (q11EdgeS002G007082P07LogY * q11EdgeS002G007082P07LogY) := pow_two q11EdgeS002G007082P07LogY
  have hBridge10 : (q11EdgeS002G007082P07LogY ^ 2) = N3.frac (40015874492684536467025) (3995935326151323885588049) := hBridge9.trans hBridge8
  have hInt11 : (254961028491590580146970301634120541974506617384476537242516674227600810636535791610783122240212801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3995935326151323885588049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1018807780541420986642985654433352566705939491702926382073921177843312697019094532618439068706340934944056434524286782415249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2564066289962735877550616507922190398972188953871830224567503178719286621920818662937890625 : Int) * (40015874492684536467025 : Int) * (1018807780541420986642985654433352566705939491702926382073921177843312697019094532618439068706340934944056434524286782415249 : Int) = (102603354850072115112359940994759406741942218115955733138339535538038069747144093206411907368046625455443369140625 : Int) * 254961028491590580146970301634120541974506617384476537242516674227600810636535791610783122240212801 * 3995935326151323885588049 := rfl
  have hBridge15 : (q11EdgeS002G007082P07LogP4 * (q11EdgeS002G007082P07LogY ^ 2)) = N3.frac (102603354850072115112359940994759406741942218115955733138339535538038069747144093206411907368046625455443369140625) (1018807780541420986642985654433352566705939491702926382073921177843312697019094532618439068706340934944056434524286782415249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1018807780541420986642985654433352566705939491702926382073921177843312697019094532618439068706340934944056434524286782415249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1018807780541420986642985654433352566705939491702926382073921177843312697019094532618439068706340934944056434524286782415249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (102603354850072115112359940994759406741942218115955733138339535538038069747144093206411907368046625455443369140625 : Int) * 1018807780541420986642985654433352566705939491702926382073921177843312697019094532618439068706340934944056434524286782415249 = (102603354850072115112359940994759406741942218115955733138339535538038069747144093206411907368046625455443369140625 : Int) * 1018807780541420986642985654433352566705939491702926382073921177843312697019094532618439068706340934944056434524286782415249 := rfl
  have hBridge19 : (q11EdgeS002G007082P07LogP4 * (q11EdgeS002G007082P07LogY ^ 2)) = q11EdgeS002G007082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P07LogY ^ 2) 4 q11EdgeS002G007082P07LogP4 q11EdgeS002G007082P07LogP5 q11EdgeS002G007082P07LogP4_exact hBridge19
theorem q11EdgeS002G007082P07LogP6_exact : (q11EdgeS002G007082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G007082P07LogP6 := by
  have hBridge1 : q11EdgeS002G007082P07LogP6 = N3.frac (4105762970208860973519152641020302034840628500775187411767428416715517752151748221951589287541198326575768401109618533903986347900390625) (4071090000823289478783344650320413800915578523986750387664827876044455964750148012715819445649671805466988850777165516592349725220971480034869759201) := rfl
  have hBridge2 : q11EdgeS002G007082P07LogP5 = N3.frac (102603354850072115112359940994759406741942218115955733138339535538038069747144093206411907368046625455443369140625) (1018807780541420986642985654433352566705939491702926382073921177843312697019094532618439068706340934944056434524286782415249) := rfl
  have hBridge3 : q11EdgeS002G007082P07LogY = N3.frac (-200039682295) (1998983573257) := rfl
  have hInt4 : (1998983573257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1998983573257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3995935326151323885588049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-200039682295 : Int) * (-200039682295 : Int) * (3995935326151323885588049 : Int) = (40015874492684536467025 : Int) * 1998983573257 * 1998983573257 := rfl
  have hBridge8 : (q11EdgeS002G007082P07LogY * q11EdgeS002G007082P07LogY) = N3.frac (40015874492684536467025) (3995935326151323885588049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P07LogY ^ 2) = (q11EdgeS002G007082P07LogY * q11EdgeS002G007082P07LogY) := pow_two q11EdgeS002G007082P07LogY
  have hBridge10 : (q11EdgeS002G007082P07LogY ^ 2) = N3.frac (40015874492684536467025) (3995935326151323885588049) := hBridge9.trans hBridge8
  have hInt11 : (1018807780541420986642985654433352566705939491702926382073921177843312697019094532618439068706340934944056434524286782415249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3995935326151323885588049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4071090000823289478783344650320413800915578523986750387664827876044455964750148012715819445649671805466988850777165516592349725220971480034869759201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (102603354850072115112359940994759406741942218115955733138339535538038069747144093206411907368046625455443369140625 : Int) * (40015874492684536467025 : Int) * (4071090000823289478783344650320413800915578523986750387664827876044455964750148012715819445649671805466988850777165516592349725220971480034869759201 : Int) = (4105762970208860973519152641020302034840628500775187411767428416715517752151748221951589287541198326575768401109618533903986347900390625 : Int) * 1018807780541420986642985654433352566705939491702926382073921177843312697019094532618439068706340934944056434524286782415249 * 3995935326151323885588049 := rfl
  have hBridge15 : (q11EdgeS002G007082P07LogP5 * (q11EdgeS002G007082P07LogY ^ 2)) = N3.frac (4105762970208860973519152641020302034840628500775187411767428416715517752151748221951589287541198326575768401109618533903986347900390625) (4071090000823289478783344650320413800915578523986750387664827876044455964750148012715819445649671805466988850777165516592349725220971480034869759201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4071090000823289478783344650320413800915578523986750387664827876044455964750148012715819445649671805466988850777165516592349725220971480034869759201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4071090000823289478783344650320413800915578523986750387664827876044455964750148012715819445649671805466988850777165516592349725220971480034869759201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4105762970208860973519152641020302034840628500775187411767428416715517752151748221951589287541198326575768401109618533903986347900390625 : Int) * 4071090000823289478783344650320413800915578523986750387664827876044455964750148012715819445649671805466988850777165516592349725220971480034869759201 = (4105762970208860973519152641020302034840628500775187411767428416715517752151748221951589287541198326575768401109618533903986347900390625 : Int) * 4071090000823289478783344650320413800915578523986750387664827876044455964750148012715819445649671805466988850777165516592349725220971480034869759201 := rfl
  have hBridge19 : (q11EdgeS002G007082P07LogP5 * (q11EdgeS002G007082P07LogY ^ 2)) = q11EdgeS002G007082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P07LogY ^ 2) 5 q11EdgeS002G007082P07LogP5 q11EdgeS002G007082P07LogP6 q11EdgeS002G007082P07LogP5_exact hBridge19
def q11EdgeS002G007082P07LogPositive : QI := ⟨((541326582813 : Rat) / 1099511627776), ((541326582815 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G007082P07LogPositive_exact : logPos q11EdgeS002G007082P07LogArgument q11EdgeS002G007082P07LogK = q11EdgeS002G007082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G007082P07LogArgument q11EdgeS002G007082P07LogK q11EdgeS002G007082P07LogDown q11EdgeS002G007082P07LogUp q11EdgeS002G007082P07LogY q11EdgeS002G007082P07LogH0 q11EdgeS002G007082P07LogP6 q11EdgeS002G007082P07LogPositive
    q11EdgeS002G007082P07LogDown_exact q11EdgeS002G007082P07LogUp_exact q11EdgeS002G007082P07LogY_exact q11EdgeS002G007082P07LogH0_exact q11EdgeS002G007082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P07LogDown = N3.frac (899471945481) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G007082P07LogUp = N3.frac (449735972741) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G007082P07LogY = N3.frac (-200039682295) (1998983573257) := rfl
  have hBridge7 : q11EdgeS002G007082P07LogH0 = N3.frac (708404829499099153284885432564591643160069807068719816297361039814996770063502209128887866015092915097444171962163143315414332) (706033791915204743743589058522313328727216067750127982777227376245415699034232511104578274613494267916231109125330740213767557) := rfl
  have hBridge8 : q11EdgeS002G007082P07LogP6 = N3.frac (4105762970208860973519152641020302034840628500775187411767428416715517752151748221951589287541198326575768401109618533903986347900390625) (4071090000823289478783344650320413800915578523986750387664827876044455964750148012715819445649671805466988850777165516592349725220971480034869759201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (899471945481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 899471945480 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G007082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1998983573257 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1998983573256 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-200039682295 : Int) * 1 < (0 : Int) * 1998983573257 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200039682294 rfl
  have hBridge16 : q11EdgeS002G007082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G007082P07LogY) = N3.frac (200039682295) (1998983573257) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-200039682295) (1998983573257))
  have hInt18 : (1998983573257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (706033791915204743743589058522313328727216067750127982777227376245415699034232511104578274613494267916231109125330740213767557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1411349952202845176197316671190742386124888442937055435631087335174223834620814589012389811398934582269874954067577942924461855118279423149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-200039682295 : Int) * (708404829499099153284885432564591643160069807068719816297361039814996770063502209128887866015092915097444171962163143315414332 : Int) * (1411349952202845176197316671190742386124888442937055435631087335174223834620814589012389811398934582269874954067577942924461855118279423149 : Int) = (-141709077029243438611811987555694559364152374036048657284494865651502799459954148889173377424339714410998141125810461949774035949569651940 : Int) * 1998983573257 * 706033791915204743743589058522313328727216067750127982777227376245415699034232511104578274613494267916231109125330740213767557 := rfl
  have hBridge22 : (q11EdgeS002G007082P07LogY * q11EdgeS002G007082P07LogH0) = N3.frac (-141709077029243438611811987555694559364152374036048657284494865651502799459954148889173377424339714410998141125810461949774035949569651940) (1411349952202845176197316671190742386124888442937055435631087335174223834620814589012389811398934582269874954067577942924461855118279423149) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1411349952202845176197316671190742386124888442937055435631087335174223834620814589012389811398934582269874954067577942924461855118279423149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1411349952202845176197316671190742386124888442937055435631087335174223834620814589012389811398934582269874954067577942924461855118279423149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-141709077029243438611811987555694559364152374036048657284494865651502799459954148889173377424339714410998141125810461949774035949569651940 : Int) * (1411349952202845176197316671190742386124888442937055435631087335174223834620814589012389811398934582269874954067577942924461855118279423149 : Int) = (-283418154058486877223623975111389118728304748072097314568989731303005598919908297778346754848679428821996282251620923899548071899139303880 : Int) * 1 * 1411349952202845176197316671190742386124888442937055435631087335174223834620814589012389811398934582269874954067577942924461855118279423149 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G007082P07LogY * q11EdgeS002G007082P07LogH0)) = N3.frac (-283418154058486877223623975111389118728304748072097314568989731303005598919908297778346754848679428821996282251620923899548071899139303880) (1411349952202845176197316671190742386124888442937055435631087335174223834620814589012389811398934582269874954067577942924461855118279423149) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1998983573257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4071090000823289478783344650320413800915578523986750387664827876044455964750148012715819445649671805466988850777165516592349725220971480034869759201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8138042036896582274123223378035255949725080176076404175257967603715208455400838109678306228355625849501727960482718285819897575952019663072991786206226133287657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (200039682295 : Int) * (4105762970208860973519152641020302034840628500775187411767428416715517752151748221951589287541198326575768401109618533903986347900390625 : Int) * (8138042036896582274123223378035255949725080176076404175257967603715208455400838109678306228355625849501727960482718285819897575952019663072991786206226133287657 : Int) = (821315520139156098936595702407311403694461346253190651069039724908927038536868266948027065950066714971802366203468216990797115068011480931396484375 : Int) * 1998983573257 * 4071090000823289478783344650320413800915578523986750387664827876044455964750148012715819445649671805466988850777165516592349725220971480034869759201 := rfl
  have hBridge32 : ((-q11EdgeS002G007082P07LogY) * q11EdgeS002G007082P07LogP6) = N3.frac (821315520139156098936595702407311403694461346253190651069039724908927038536868266948027065950066714971802366203468216990797115068011480931396484375) (8138042036896582274123223378035255949725080176076404175257967603715208455400838109678306228355625849501727960482718285819897575952019663072991786206226133287657) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1998983573257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1998983573257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3995935326151323885588049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-200039682295 : Int) * (-200039682295 : Int) * (3995935326151323885588049 : Int) = (40015874492684536467025 : Int) * 1998983573257 * 1998983573257 := rfl
  have hBridge37 : (q11EdgeS002G007082P07LogY * q11EdgeS002G007082P07LogY) = N3.frac (40015874492684536467025) (3995935326151323885588049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G007082P07LogY ^ 2) = (q11EdgeS002G007082P07LogY * q11EdgeS002G007082P07LogY) := pow_two q11EdgeS002G007082P07LogY
  have hBridge39 : (q11EdgeS002G007082P07LogY ^ 2) = N3.frac (40015874492684536467025) (3995935326151323885588049) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3995935326151323885588049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3995935326151323885588049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3995935326151323885588049 - (40015874492684536467025 : Int) * 1) * (3995935326151323885588049 : Int) = (3955919451658639349121024 : Int) * 1 * 3995935326151323885588049 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G007082P07LogY ^ 2)) = N3.frac (3955919451658639349121024) (3995935326151323885588049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8138042036896582274123223378035255949725080176076404175257967603715208455400838109678306228355625849501727960482718285819897575952019663072991786206226133287657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3995935326151323885588049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8056546506517642343378582269817918064741154948712832221890853085879442286937085055996747450252870530754142249968578923256205283038306985689920230903012321656832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3955919451658639349121024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (821315520139156098936595702407311403694461346253190651069039724908927038536868266948027065950066714971802366203468216990797115068011480931396484375 : Int) * 3995935326151323885588049 * (8056546506517642343378582269817918064741154948712832221890853085879442286937085055996747450252870530754142249968578923256205283038306985689920230903012321656832 : Int) = (821315520139156098936595702407311403694461346253190651069039724908927038536868266948027065950066714971802366203468216990797115068011480931396484375 : Int) * 8138042036896582274123223378035255949725080176076404175257967603715208455400838109678306228355625849501727960482718285819897575952019663072991786206226133287657 * (3955919451658639349121024 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G007082P07LogY) * q11EdgeS002G007082P07LogP6) / ((1 : Rat) - (q11EdgeS002G007082P07LogY ^ 2))) = N3.frac (821315520139156098936595702407311403694461346253190651069039724908927038536868266948027065950066714971802366203468216990797115068011480931396484375) (8056546506517642343378582269817918064741154948712832221890853085879442286937085055996747450252870530754142249968578923256205283038306985689920230903012321656832) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8056546506517642343378582269817918064741154948712832221890853085879442286937085055996747450252870530754142249968578923256205283038306985689920230903012321656832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4028273253258821171689291134908959032370577474356416110945426542939721143468542527998373725126435265377071124984289461628102641519153492844960115451506160828416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (821315520139156098936595702407311403694461346253190651069039724908927038536868266948027065950066714971802366203468216990797115068011480931396484375 : Int) * (4028273253258821171689291134908959032370577474356416110945426542939721143468542527998373725126435265377071124984289461628102641519153492844960115451506160828416 : Int) = (821315520139156098936595702407311403694461346253190651069039724908927038536868266948027065950066714971802366203468216990797115068011480931396484375 : Int) * 1 * 8056546506517642343378582269817918064741154948712832221890853085879442286937085055996747450252870530754142249968578923256205283038306985689920230903012321656832 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G007082P07LogY) * q11EdgeS002G007082P07LogP6) / ((1 : Rat) - (q11EdgeS002G007082P07LogY ^ 2)))) = N3.frac (821315520139156098936595702407311403694461346253190651069039724908927038536868266948027065950066714971802366203468216990797115068011480931396484375) (4028273253258821171689291134908959032370577474356416110945426542939721143468542527998373725126435265377071124984289461628102641519153492844960115451506160828416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G007082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G007082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G007082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G007082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((449735972741 : Int) * 1099511627776 - (899471945481 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G007082P07LogUp - q11EdgeS002G007082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (899471945481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (899471945481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (899471945481 : Int) = (1 : Int) * 1099511627776 * (899471945481 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G007082P07LogUp - q11EdgeS002G007082P07LogDown) / q11EdgeS002G007082P07LogDown) = N3.frac (1) (899471945481) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1411349952202845176197316671190742386124888442937055435631087335174223834620814589012389811398934582269874954067577942924461855118279423149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4028273253258821171689291134908959032370577474356416110945426542939721143468542527998373725126435265377071124984289461628102641519153492844960115451506160828416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (930531121502787690660226252163969536477603396576332121628393531419075584141233323967624330504206546302103429871370865636091710190924456847185786669297923151364096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-283418154058486877223623975111389118728304748072097314568989731303005598919908297778346754848679428821996282251620923899548071899139303880 : Int) * 4028273253258821171689291134908959032370577474356416110945426542939721143468542527998373725126435265377071124984289461628102641519153492844960115451506160828416 - (821315520139156098936595702407311403694461346253190651069039724908927038536868266948027065950066714971802366203468216990797115068011480931396484375 : Int) * 1411349952202845176197316671190742386124888442937055435631087335174223834620814589012389811398934582269874954067577942924461855118279423149) * (930531121502787690660226252163969536477603396576332121628393531419075584141233323967624330504206546302103429871370865636091710190924456847185786669297923151364096 : Int) = (-186863231432381920177709955603765861044642511728060024057171435981041705033231256975042094589786819065672558707273709104792022043216330223808207402321454126686145 : Int) * 1411349952202845176197316671190742386124888442937055435631087335174223834620814589012389811398934582269874954067577942924461855118279423149 * 4028273253258821171689291134908959032370577474356416110945426542939721143468542527998373725126435265377071124984289461628102641519153492844960115451506160828416 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G007082P07LogY * q11EdgeS002G007082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G007082P07LogY) * q11EdgeS002G007082P07LogP6) / ((1 : Rat) - (q11EdgeS002G007082P07LogY ^ 2))))) = N3.frac (-186863231432381920177709955603765861044642511728060024057171435981041705033231256975042094589786819065672558707273709104792022043216330223808207402321454126686145) (930531121502787690660226252163969536477603396576332121628393531419075584141233323967624330504206546302103429871370865636091710190924456847185786669297923151364096) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G007082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (930531121502787690660226252163969536477603396576332121628393531419075584141233323967624330504206546302103429871370865636091710190924456847185786669297923151364096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (443711815596956105547059179384217041243364046371618328870960965833223144598595296844303288700202248717357363639531548326536040397131184028237241110466920448000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-186863231432381920177709955603765861044642511728060024057171435981041705033231256975042094589786819065672558707273709104792022043216330223808207402321454126686145 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 930531121502787690660226252163969536477603396576332121628393531419075584141233323967624330504206546302103429871370865636091710190924456847185786669297923151364096) * (443711815596956105547059179384217041243364046371618328870960965833223144598595296844303288700202248717357363639531548326536040397131184028237241110466920448000000000000000000000 : Int) = (218454261713294633147318212852696318890521814198093387117152689245461858827692476421936050994698874700434335692216401740210329516201364430568789815022517913705430378339451055691 : Int) * 930531121502787690660226252163969536477603396576332121628393531419075584141233323967624330504206546302103429871370865636091710190924456847185786669297923151364096 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G007082P07LogY * q11EdgeS002G007082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G007082P07LogY) * q11EdgeS002G007082P07LogP6) / ((1 : Rat) - (q11EdgeS002G007082P07LogY ^ 2))))) + ((q11EdgeS002G007082P07LogK : Rat) * L2.lo)) = N3.frac (218454261713294633147318212852696318890521814198093387117152689245461858827692476421936050994698874700434335692216401740210329516201364430568789815022517913705430378339451055691) (443711815596956105547059179384217041243364046371618328870960965833223144598595296844303288700202248717357363639531548326536040397131184028237241110466920448000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1411349952202845176197316671190742386124888442937055435631087335174223834620814589012389811398934582269874954067577942924461855118279423149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4028273253258821171689291134908959032370577474356416110945426542939721143468542527998373725126435265377071124984289461628102641519153492844960115451506160828416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (930531121502787690660226252163969536477603396576332121628393531419075584141233323967624330504206546302103429871370865636091710190924456847185786669297923151364096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-283418154058486877223623975111389118728304748072097314568989731303005598919908297778346754848679428821996282251620923899548071899139303880 : Int) * 4028273253258821171689291134908959032370577474356416110945426542939721143468542527998373725126435265377071124984289461628102641519153492844960115451506160828416 + (821315520139156098936595702407311403694461346253190651069039724908927038536868266948027065950066714971802366203468216990797115068011480931396484375 : Int) * 1411349952202845176197316671190742386124888442937055435631087335174223834620814589012389811398934582269874954067577942924461855118279423149) * (930531121502787690660226252163969536477603396576332121628393531419075584141233323967624330504206546302103429871370865636091710190924456847185786669297923151364096 : Int) = (-186863231432002472407405665486057153830130333859553182915202461900247808680323332683238061450456830561203627884956736411606019726966581956646786098131148950904895 : Int) * 1411349952202845176197316671190742386124888442937055435631087335174223834620814589012389811398934582269874954067577942924461855118279423149 * 4028273253258821171689291134908959032370577474356416110945426542939721143468542527998373725126435265377071124984289461628102641519153492844960115451506160828416 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G007082P07LogY * q11EdgeS002G007082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G007082P07LogY) * q11EdgeS002G007082P07LogP6) / ((1 : Rat) - (q11EdgeS002G007082P07LogY ^ 2))))) = N3.frac (-186863231432002472407405665486057153830130333859553182915202461900247808680323332683238061450456830561203627884956736411606019726966581956646786098131148950904895) (930531121502787690660226252163969536477603396576332121628393531419075584141233323967624330504206546302103429871370865636091710190924456847185786669297923151364096) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (930531121502787690660226252163969536477603396576332121628393531419075584141233323967624330504206546302103429871370865636091710190924456847185786669297923151364096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (899471945481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (930531121502787690660226252163969536477603396576332121628393531419075584141233323967624330504206546302103429871370865636091710190924456847185786669297923151364096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-186863231432002472407405665486057153830130333859553182915202461900247808680323332683238061450456830561203627884956736411606019726966581956646786098131148950904895 : Int) * 899471945481 + (1 : Int) * 930531121502787690660226252163969536477603396576332121628393531419075584141233323967624330504206546302103429871370865636091710190924456847185786669297923151364096) * (930531121502787690660226252163969536477603396576332121628393531419075584141233323967624330504206546302103429871370865636091710190924456847185786669297923151364096 : Int) = (-186863231430967941951866912088311006374860817242786479976055707292021751596505846717263855802126096450694907750114277211822809156079496172560172707758506760380479 : Int) * 930531121502787690660226252163969536477603396576332121628393531419075584141233323967624330504206546302103429871370865636091710190924456847185786669297923151364096 * 899471945481 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G007082P07LogY * q11EdgeS002G007082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G007082P07LogY) * q11EdgeS002G007082P07LogP6) / ((1 : Rat) - (q11EdgeS002G007082P07LogY ^ 2))))) + ((q11EdgeS002G007082P07LogUp - q11EdgeS002G007082P07LogDown) / q11EdgeS002G007082P07LogDown)) = N3.frac (-186863231430967941951866912088311006374860817242786479976055707292021751596505846717263855802126096450694907750114277211822809156079496172560172707758506760380479) (930531121502787690660226252163969536477603396576332121628393531419075584141233323967624330504206546302103429871370865636091710190924456847185786669297923151364096) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G007082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (930531121502787690660226252163969536477603396576332121628393531419075584141233323967624330504206546302103429871370865636091710190924456847185786669297923151364096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (443711815596956105547059179384217041243364046371618328870960965833223144598595296844303288700202248717357363639531548326536040397131184028237241110466920448000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-186863231430967941951866912088311006374860817242786479976055707292021751596505846717263855802126096450694907750114277211822809156079496172560172707758506760380479 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 930531121502787690660226252163969536477603396576332121628393531419075584141233323967624330504206546302103429871370865636091710190924456847185786669297923151364096) * (443711815596956105547059179384217041243364046371618328870960965833223144598595296844303288700202248717357363639531548326536040397131184028237241110466920448000000000000000000000 : Int) = (218454261713968870506734018019397465188187372411059120462944187470481449948581092883307145875662179190974494578011822596338696137699570052709734488920200019319545037967984382389 : Int) * 930531121502787690660226252163969536477603396576332121628393531419075584141233323967624330504206546302103429871370865636091710190924456847185786669297923151364096 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G007082P07LogY * q11EdgeS002G007082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G007082P07LogY) * q11EdgeS002G007082P07LogP6) / ((1 : Rat) - (q11EdgeS002G007082P07LogY ^ 2))))) + ((q11EdgeS002G007082P07LogUp - q11EdgeS002G007082P07LogDown) / q11EdgeS002G007082P07LogDown)) + ((q11EdgeS002G007082P07LogK : Rat) * L2.hi)) = N3.frac (218454261713968870506734018019397465188187372411059120462944187470481449948581092883307145875662179190974494578011822596338696137699570052709734488920200019319545037967984382389) (443711815596956105547059179384217041243364046371618328870960965833223144598595296844303288700202248717357363639531548326536040397131184028237241110466920448000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (443711815596956105547059179384217041243364046371618328870960965833223144598595296844303288700202248717357363639531548326536040397131184028237241110466920448000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (541326582813 : Int) * 443711815596956105547059179384217041243364046371618328870960965833223144598595296844303288700202248717357363639531548326536040397131184028237241110466920448000000000000000000000 ≤ (218454261713294633147318212852696318890521814198093387117152689245461858827692476421936050994698874700434335692216401740210329516201364430568789815022517913705430378339451055691 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 136652411546514685177185572129074332089666708446941300604925489299099255971345844700423948684646872419841834913495041501153470760567592661999116401022194834649362121093038473216 rfl
  have hInt115 : (218454261713294633147318212852696318890521814198093387117152689245461858827692476421936050994698874700434335692216401740210329516201364430568789815022517913705430378339451055691 : Int) * 1099511627776 < ((541326582813 : Int)+1) * 443711815596956105547059179384217041243364046371618328870960965833223144598595296844303288700202248717357363639531548326536040397131184028237241110466920448000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 307059404050441420369873607255142709153697337924677028266035476534123888627249452143879340015555376297515528726036506825382569636563591366238124709444725613350637878906961526783 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G007082P07LogY * q11EdgeS002G007082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G007082P07LogY) * q11EdgeS002G007082P07LogP6) / ((1 : Rat) - (q11EdgeS002G007082P07LogY ^ 2))))) + ((q11EdgeS002G007082P07LogK : Rat) * L2.lo))) = N3.frac (541326582813) 1099511627776 := root129_rdn_cert (541326582813 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (443711815596956105547059179384217041243364046371618328870960965833223144598595296844303288700202248717357363639531548326536040397131184028237241110466920448000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((541326582815 : Int)-1) * 443711815596956105547059179384217041243364046371618328870960965833223144598595296844303288700202248717357363639531548326536040397131184028237241110466920448000000000000000000000 < (218454261713968870506734018019397465188187372411059120462944187470481449948581092883307145875662179190974494578011822596338696137699570052709734488920200019319545037967984382389 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434272412508222478891374790616231030435941801616095864227069886284075192403432105219424535302185113721078141322643382386215169826781273129359825707717631915922231654275417636863 rfl
  have hInt119 : (218454261713968870506734018019397465188187372411059120462944187470481449948581092883307145875662179190974494578011822596338696137699570052709734488920200019319545037967984382389 : Int) * 1099511627776 ≤ (541326582815 : Int) * 443711815596956105547059179384217041243364046371618328870960965833223144598595296844303288700202248717357363639531548326536040397131184028237241110466920448000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9439403088733626655684388767986010807422244755522464643891079549147952195163191624878753398017134996279222316888165940320870570349910898877415402749288532077768345724582363136 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G007082P07LogY * q11EdgeS002G007082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G007082P07LogY) * q11EdgeS002G007082P07LogP6) / ((1 : Rat) - (q11EdgeS002G007082P07LogY ^ 2))))) + ((q11EdgeS002G007082P07LogUp - q11EdgeS002G007082P07LogDown) / q11EdgeS002G007082P07LogDown)) + ((q11EdgeS002G007082P07LogK : Rat) * L2.hi))) = N3.frac (541326582815) 1099511627776 := root129_rup_cert (541326582815 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G007082P07LogPositive.lo = N3.frac (541326582813) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G007082P07LogPositive.hi = N3.frac (541326582815) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (541326582813 : Int) * 1099511627776 = (541326582813 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G007082P07LogY * q11EdgeS002G007082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G007082P07LogY) * q11EdgeS002G007082P07LogP6) / ((1 : Rat) - (q11EdgeS002G007082P07LogY ^ 2))))) + ((q11EdgeS002G007082P07LogK : Rat) * L2.lo))) = q11EdgeS002G007082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (541326582815 : Int) * 1099511627776 = (541326582815 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G007082P07LogY * q11EdgeS002G007082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G007082P07LogY) * q11EdgeS002G007082P07LogP6) / ((1 : Rat) - (q11EdgeS002G007082P07LogY ^ 2))))) + ((q11EdgeS002G007082P07LogUp - q11EdgeS002G007082P07LogDown) / q11EdgeS002G007082P07LogDown)) + ((q11EdgeS002G007082P07LogK : Rat) * L2.hi))) = q11EdgeS002G007082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G007082P07LogValue : QI := ⟨((541326582813 : Rat) / 1099511627776), ((541326582815 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G007082P07LogValue_exact : logI q11EdgeS002G007082P07LogArgument = q11EdgeS002G007082P07LogValue := by
  refine q11LogI082_exact q11EdgeS002G007082P07LogArgument q11EdgeS002G007082P07LogK q11EdgeS002G007082P07LogPositive q11EdgeS002G007082P07LogValue q11EdgeS002G007082P07LogK_exact q11EdgeS002G007082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P07LogArgument = N3.frac (40306295678325304717846229489707623028409) (24635143426933741507690776631138594140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24635143426933741507690776631138594140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24635143426933741507690776631138594140624 rfl
  have hInt7 : (0 : Int) * 24635143426933741507690776631138594140625 < (40306295678325304717846229489707623028409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40306295678325304717846229489707623028408 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G007082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G007082P07LogPositive.lo = N3.frac (541326582813) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G007082P07LogPositive.hi = N3.frac (541326582815) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G007082P07LogValue.lo = N3.frac (541326582813) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G007082P07LogValue.hi = N3.frac (541326582815) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (541326582813 : Int) * 1099511627776 = (541326582813 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G007082P07LogPositive.lo = q11EdgeS002G007082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (541326582815 : Int) * 1099511627776 = (541326582815 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G007082P07LogPositive.hi = q11EdgeS002G007082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G007082P07AtanMagnitude : Rat := ((199318631484015511403 : Rat) / 24049507721875000000)
def q11EdgeS002G007082P07AtanReduced : Rat := ((24049507721875000000 : Rat) / 199318631484015511403)
def q11EdgeS002G007082P07AtanRatio : Rat := ((24049507721875000000 : Rat) / 199318631484015511403)
def q11EdgeS002G007082P07AtanDown : Rat := ((66332768757 : Rat) / 549755813888)
def q11EdgeS002G007082P07AtanUp : Rat := ((132665537515 : Rat) / 1099511627776)
def q11EdgeS002G007082P07AtanIndex : Nat := 0
theorem q11EdgeS002G007082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G007082P07AtanArgument = q11EdgeS002G007082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS002G007082P07AtanArgument = N3.frac (199318631484015511403) (24049507721875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (24049507721875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24049507721874999999 rfl
  have hInt5 : (0 : Int) * 24049507721875000000 ≤ (199318631484015511403 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199318631484015511403 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G007082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G007082P07AtanMagnitude = N3.frac (199318631484015511403) (24049507721875000000) := rfl
  have hInt8 : (24049507721875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24049507721875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (199318631484015511403 : Int) * 24049507721875000000 = (199318631484015511403 : Int) * 24049507721875000000 := rfl
  have hBridge11 : q11EdgeS002G007082P07AtanArgument = q11EdgeS002G007082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G007082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS002G007082P07AtanMagnitude = q11EdgeS002G007082P07AtanReduced := by
  have hBridge1 : q11EdgeS002G007082P07AtanMagnitude = N3.frac (199318631484015511403) (24049507721875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (24049507721875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24049507721874999999 rfl
  have hInt5 : (1 : Int) * 24049507721875000000 < (199318631484015511403 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175269123762140511402 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G007082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (24049507721875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (199318631484015511403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (199318631484015511403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 24049507721875000000 * (199318631484015511403 : Int) = (24049507721875000000 : Int) * 1 * (199318631484015511403 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G007082P07AtanMagnitude) = N3.frac (24049507721875000000) (199318631484015511403) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G007082P07AtanReduced = N3.frac (24049507721875000000) (199318631484015511403) := rfl
  have hInt14 : (199318631484015511403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (199318631484015511403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (24049507721875000000 : Int) * 199318631484015511403 = (24049507721875000000 : Int) * 199318631484015511403 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G007082P07AtanMagnitude) = q11EdgeS002G007082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G007082P07AtanIndex_exact : atIdx q11EdgeS002G007082P07AtanReduced = q11EdgeS002G007082P07AtanIndex := by
  have hBridge1 : q11EdgeS002G007082P07AtanReduced = N3.frac (24049507721875000000) (199318631484015511403) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (199318631484015511403 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199318631484015511402 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (24049507721875000000 : Int) * 8 < (1 : Int) * 199318631484015511403 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6922569709015511402 rfl
  have hBridge13 : q11EdgeS002G007082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G007082P07AtanIndex]
theorem q11EdgeS002G007082P07AtanRatio_exact : (q11EdgeS002G007082P07AtanReduced - (q11EdgeS002G007082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS002G007082P07AtanReduced * ((q11EdgeS002G007082P07AtanIndex : Rat) / 4)) = q11EdgeS002G007082P07AtanRatio := by
  have hBridge1 : q11EdgeS002G007082P07AtanReduced = N3.frac (24049507721875000000) (199318631484015511403) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G007082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G007082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G007082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G007082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (199318631484015511403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (199318631484015511403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((24049507721875000000 : Int) * 1 - (0 : Int) * 199318631484015511403) * (199318631484015511403 : Int) = (24049507721875000000 : Int) * 199318631484015511403 * 1 := rfl
  have hBridge16 : (q11EdgeS002G007082P07AtanReduced - ((q11EdgeS002G007082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (24049507721875000000) (199318631484015511403) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (199318631484015511403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24049507721875000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 199318631484015511403 * 1 := rfl
  have hBridge22 : (q11EdgeS002G007082P07AtanReduced * ((q11EdgeS002G007082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G007082P07AtanReduced * ((q11EdgeS002G007082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (199318631484015511403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (199318631484015511403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (24049507721875000000 : Int) * 1 * (199318631484015511403 : Int) = (24049507721875000000 : Int) * 199318631484015511403 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G007082P07AtanReduced - ((q11EdgeS002G007082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G007082P07AtanReduced * ((q11EdgeS002G007082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (24049507721875000000) (199318631484015511403) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G007082P07AtanRatio = N3.frac (24049507721875000000) (199318631484015511403) := rfl
  have hInt35 : (199318631484015511403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (199318631484015511403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (24049507721875000000 : Int) * 199318631484015511403 = (24049507721875000000 : Int) * 199318631484015511403 := rfl
  have hBridge38 : ((q11EdgeS002G007082P07AtanReduced - ((q11EdgeS002G007082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G007082P07AtanReduced * ((q11EdgeS002G007082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G007082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G007082P07AtanDown_exact : rdn q11EdgeS002G007082P07AtanRatio = q11EdgeS002G007082P07AtanDown := by
  have hBridge1 : q11EdgeS002G007082P07AtanRatio = N3.frac (24049507721875000000) (199318631484015511403) := rfl
  have hInt2 : 0 < (199318631484015511403 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (132665537514 : Int) * 199318631484015511403 ≤ (24049507721875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 108461413407408727858 rfl
  have hInt4 : (24049507721875000000 : Int) * 1099511627776 < ((132665537514 : Int)+1) * 199318631484015511403 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90857218076606783544 rfl
  have hBridge5 : (rdn q11EdgeS002G007082P07AtanRatio) = N3.frac (132665537514) 1099511627776 := root129_rdn_cert (132665537514 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G007082P07AtanDown = N3.frac (66332768757) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (132665537514 : Int) * 549755813888 = (66332768757 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G007082P07AtanRatio) = q11EdgeS002G007082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G007082P07AtanUp_exact : rup q11EdgeS002G007082P07AtanRatio = q11EdgeS002G007082P07AtanUp := by
  have hBridge1 : q11EdgeS002G007082P07AtanRatio = N3.frac (24049507721875000000) (199318631484015511403) := rfl
  have hInt2 : 0 < (199318631484015511403 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((132665537515 : Int)-1) * 199318631484015511403 < (24049507721875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108461413407408727857 rfl
  have hInt4 : (24049507721875000000 : Int) * 1099511627776 ≤ (132665537515 : Int) * 199318631484015511403 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90857218076606783545 rfl
  have hBridge5 : (rup q11EdgeS002G007082P07AtanRatio) = N3.frac (132665537515) 1099511627776 := root129_rup_cert (132665537515 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G007082P07AtanUp = N3.frac (132665537515) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (132665537515 : Int) * 1099511627776 = (132665537515 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G007082P07AtanRatio) = q11EdgeS002G007082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G007082P07AtanH0 : Rat := ((966194716784050333646186774526634252628545398690337989853454420213403424940066303214444612692501832690210506074221024853 : Rat) / (385 * 2 ^ 390))
def q11EdgeS002G007082P07AtanH1 : Rat := ((3184552811269034427517987102064871309741623642294110696369408849137843580442068404905208838425289 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS002G007082P07AtanH2 : Rat := ((2103879804607090006144013358143805344669535158312621312541775434904469093 : Rat) / (385 * 2 ^ 234))
def q11EdgeS002G007082P07AtanH3 : Rat := ((993540469049311787714202499304816155582057678935 : Rat) / (77 * 2 ^ 156))
def q11EdgeS002G007082P07AtanH4 : Rat := ((3284945678041503512516543 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G007082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G007082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G007082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G007082P07AtanP1 : Rat := ((4400036210969635325049 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G007082P07AtanP2 : Rat := ((19360318657844025182361632712162879886852401 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G007082P07AtanP3 : Rat := ((85186103150424760209393848019478942156355672820360282185121092649 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G007082P07AtanP4 : Rat := ((374821938533263476619819868744997615948088811009886668656775867692224074952139159464801 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G007082P07AtanP5 : Rat := ((1649230102212194178802893055606455616761648527771903170659977269615619693909255027010049413449743962509100249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G007082P07AtanP6 : Rat := ((7256672169954807256523060293960997057183686885271037414500911218697900214468531486160011836692460987868817829633352979559641837201 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G007082P07AtanH6_exact : hsum (-q11EdgeS002G007082P07AtanDown ^ 2) 6 0 = q11EdgeS002G007082P07AtanH6 := by
  have hBridge1 : q11EdgeS002G007082P07AtanDown = N3.frac (66332768757) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66332768757 : Int) * (66332768757 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4400036210969635325049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G007082P07AtanDown * q11EdgeS002G007082P07AtanDown) = N3.frac (4400036210969635325049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P07AtanDown ^ 2) = (q11EdgeS002G007082P07AtanDown * q11EdgeS002G007082P07AtanDown) := pow_two q11EdgeS002G007082P07AtanDown
  have hBridge8 : (q11EdgeS002G007082P07AtanDown ^ 2) = N3.frac (4400036210969635325049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P07AtanDown ^ 2)) = N3.frac (-4400036210969635325049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4400036210969635325049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G007082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G007082P07AtanH5_exact : hsum (-q11EdgeS002G007082P07AtanDown ^ 2) 5 1 = q11EdgeS002G007082P07AtanH5 := by
  have hBridge1 : q11EdgeS002G007082P07AtanDown = N3.frac (66332768757) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66332768757 : Int) * (66332768757 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4400036210969635325049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G007082P07AtanDown * q11EdgeS002G007082P07AtanDown) = N3.frac (4400036210969635325049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P07AtanDown ^ 2) = (q11EdgeS002G007082P07AtanDown * q11EdgeS002G007082P07AtanDown) := pow_two q11EdgeS002G007082P07AtanDown
  have hBridge8 : (q11EdgeS002G007082P07AtanDown ^ 2) = N3.frac (4400036210969635325049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P07AtanDown ^ 2)) = N3.frac (-4400036210969635325049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4400036210969635325049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4400036210969635325049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G007082P07AtanDown ^ 2)) * q11EdgeS002G007082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G007082P07AtanDown ^ 2)) * q11EdgeS002G007082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G007082P07AtanDown ^ 2)) * q11EdgeS002G007082P07AtanH6)) = q11EdgeS002G007082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082P07AtanDown ^ 2) 5 0 q11EdgeS002G007082P07AtanH6 q11EdgeS002G007082P07AtanH5 q11EdgeS002G007082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6a20d82c91d7a386 : q11EdgeS002G007082P07AtanH4 = N3.frac (3284945678041503512516543) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G007082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P07AtanH4_exact : hsum (-q11EdgeS002G007082P07AtanDown ^ 2) 4 2 = q11EdgeS002G007082P07AtanH4 := by
  have hBridge1 : q11EdgeS002G007082P07AtanDown = N3.frac (66332768757) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66332768757 : Int) * (66332768757 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4400036210969635325049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G007082P07AtanDown * q11EdgeS002G007082P07AtanDown) = N3.frac (4400036210969635325049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P07AtanDown ^ 2) = (q11EdgeS002G007082P07AtanDown * q11EdgeS002G007082P07AtanDown) := pow_two q11EdgeS002G007082P07AtanDown
  have hBridge8 : (q11EdgeS002G007082P07AtanDown ^ 2) = N3.frac (4400036210969635325049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P07AtanDown ^ 2)) = N3.frac (-4400036210969635325049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4400036210969635325049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P07AtanH4 = N3.frac (3284945678041503512516543) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6a20d82c91d7a386
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4400036210969635325049 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-4400036210969635325049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G007082P07AtanDown ^ 2)) * q11EdgeS002G007082P07AtanH5) = N3.frac (-4400036210969635325049) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-4400036210969635325049 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3284945678041503512516543 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G007082P07AtanDown ^ 2)) * q11EdgeS002G007082P07AtanH5)) = N3.frac (3284945678041503512516543) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3284945678041503512516543 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3284945678041503512516543 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G007082P07AtanDown ^ 2)) * q11EdgeS002G007082P07AtanH5)) = q11EdgeS002G007082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082P07AtanDown ^ 2) 4 1 q11EdgeS002G007082P07AtanH5 q11EdgeS002G007082P07AtanH4 q11EdgeS002G007082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8e66353716d45abd : q11EdgeS002G007082P07AtanH3 = N3.frac (993540469049311787714202499304816155582057678935) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G007082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P07AtanH3_exact : hsum (-q11EdgeS002G007082P07AtanDown ^ 2) 3 3 = q11EdgeS002G007082P07AtanH3 := by
  have hBridge1 : q11EdgeS002G007082P07AtanDown = N3.frac (66332768757) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66332768757 : Int) * (66332768757 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4400036210969635325049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G007082P07AtanDown * q11EdgeS002G007082P07AtanDown) = N3.frac (4400036210969635325049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P07AtanDown ^ 2) = (q11EdgeS002G007082P07AtanDown * q11EdgeS002G007082P07AtanDown) := pow_two q11EdgeS002G007082P07AtanDown
  have hBridge8 : (q11EdgeS002G007082P07AtanDown ^ 2) = N3.frac (4400036210969635325049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P07AtanDown ^ 2)) = N3.frac (-4400036210969635325049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4400036210969635325049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P07AtanH3 = N3.frac (993540469049311787714202499304816155582057678935) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8e66353716d45abd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082P07AtanH4 = N3.frac (3284945678041503512516543) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6a20d82c91d7a386
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4400036210969635325049 : Int) * (3284945678041503512516543 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-1605986659383424078690117598232631490199420623 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082P07AtanDown ^ 2)) * q11EdgeS002G007082P07AtanH4) = N3.frac (-1605986659383424078690117598232631490199420623) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-1605986659383424078690117598232631490199420623 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (993540469049311787714202499304816155582057678935 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G007082P07AtanDown ^ 2)) * q11EdgeS002G007082P07AtanH4)) = N3.frac (993540469049311787714202499304816155582057678935) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (993540469049311787714202499304816155582057678935 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (993540469049311787714202499304816155582057678935 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G007082P07AtanDown ^ 2)) * q11EdgeS002G007082P07AtanH4)) = q11EdgeS002G007082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082P07AtanDown ^ 2) 3 2 q11EdgeS002G007082P07AtanH4 q11EdgeS002G007082P07AtanH3 q11EdgeS002G007082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ed4ac7202b0c6145 : q11EdgeS002G007082P07AtanH2 = N3.frac (2103879804607090006144013358143805344669535158312621312541775434904469093) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G007082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P07AtanH2_exact : hsum (-q11EdgeS002G007082P07AtanDown ^ 2) 2 4 = q11EdgeS002G007082P07AtanH2 := by
  have hBridge1 : q11EdgeS002G007082P07AtanDown = N3.frac (66332768757) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66332768757 : Int) * (66332768757 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4400036210969635325049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G007082P07AtanDown * q11EdgeS002G007082P07AtanDown) = N3.frac (4400036210969635325049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P07AtanDown ^ 2) = (q11EdgeS002G007082P07AtanDown * q11EdgeS002G007082P07AtanDown) := pow_two q11EdgeS002G007082P07AtanDown
  have hBridge8 : (q11EdgeS002G007082P07AtanDown ^ 2) = N3.frac (4400036210969635325049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P07AtanDown ^ 2)) = N3.frac (-4400036210969635325049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4400036210969635325049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P07AtanH2 = N3.frac (2103879804607090006144013358143805344669535158312621312541775434904469093) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ed4ac7202b0c6145
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082P07AtanH3 = N3.frac (993540469049311787714202499304816155582057678935) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8e66353716d45abd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4400036210969635325049 : Int) * (993540469049311787714202499304816155582057678935 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-4371614040880728077178289487503698937081281023171549289656405205142815 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082P07AtanDown ^ 2)) * q11EdgeS002G007082P07AtanH3) = N3.frac (-4371614040880728077178289487503698937081281023171549289656405205142815) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-4371614040880728077178289487503698937081281023171549289656405205142815 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2103879804607090006144013358143805344669535158312621312541775434904469093 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G007082P07AtanDown ^ 2)) * q11EdgeS002G007082P07AtanH3)) = N3.frac (2103879804607090006144013358143805344669535158312621312541775434904469093) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2103879804607090006144013358143805344669535158312621312541775434904469093 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2103879804607090006144013358143805344669535158312621312541775434904469093 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G007082P07AtanDown ^ 2)) * q11EdgeS002G007082P07AtanH3)) = q11EdgeS002G007082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082P07AtanDown ^ 2) 2 3 q11EdgeS002G007082P07AtanH3 q11EdgeS002G007082P07AtanH2 q11EdgeS002G007082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5066504c9959c454 : q11EdgeS002G007082P07AtanH1 = N3.frac (3184552811269034427517987102064871309741623642294110696369408849137843580442068404905208838425289) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G007082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P07AtanH1_exact : hsum (-q11EdgeS002G007082P07AtanDown ^ 2) 1 5 = q11EdgeS002G007082P07AtanH1 := by
  have hBridge1 : q11EdgeS002G007082P07AtanDown = N3.frac (66332768757) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66332768757 : Int) * (66332768757 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4400036210969635325049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G007082P07AtanDown * q11EdgeS002G007082P07AtanDown) = N3.frac (4400036210969635325049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P07AtanDown ^ 2) = (q11EdgeS002G007082P07AtanDown * q11EdgeS002G007082P07AtanDown) := pow_two q11EdgeS002G007082P07AtanDown
  have hBridge8 : (q11EdgeS002G007082P07AtanDown ^ 2) = N3.frac (4400036210969635325049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P07AtanDown ^ 2)) = N3.frac (-4400036210969635325049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4400036210969635325049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P07AtanH1 = N3.frac (3184552811269034427517987102064871309741623642294110696369408849137843580442068404905208838425289) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5066504c9959c454
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082P07AtanH2 = N3.frac (2103879804607090006144013358143805344669535158312621312541775434904469093) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ed4ac7202b0c6145
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4400036210969635325049 : Int) * (2103879804607090006144013358143805344669535158312621312541775434904469093 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-9257147323798917027967003576393891703366651927108044477919731292013851344241015759253829210557 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082P07AtanDown ^ 2)) * q11EdgeS002G007082P07AtanH2) = N3.frac (-9257147323798917027967003576393891703366651927108044477919731292013851344241015759253829210557) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-9257147323798917027967003576393891703366651927108044477919731292013851344241015759253829210557 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3184552811269034427517987102064871309741623642294110696369408849137843580442068404905208838425289 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G007082P07AtanDown ^ 2)) * q11EdgeS002G007082P07AtanH2)) = N3.frac (3184552811269034427517987102064871309741623642294110696369408849137843580442068404905208838425289) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3184552811269034427517987102064871309741623642294110696369408849137843580442068404905208838425289 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3184552811269034427517987102064871309741623642294110696369408849137843580442068404905208838425289 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G007082P07AtanDown ^ 2)) * q11EdgeS002G007082P07AtanH2)) = q11EdgeS002G007082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082P07AtanDown ^ 2) 1 4 q11EdgeS002G007082P07AtanH2 q11EdgeS002G007082P07AtanH1 q11EdgeS002G007082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e50c728a8c367279 : q11EdgeS002G007082P07AtanH0 = N3.frac (966194716784050333646186774526634252628545398690337989853454420213403424940066303214444612692501832690210506074221024853) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G007082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P07AtanH0_exact : hsum (-q11EdgeS002G007082P07AtanDown ^ 2) 0 6 = q11EdgeS002G007082P07AtanH0 := by
  have hBridge1 : q11EdgeS002G007082P07AtanDown = N3.frac (66332768757) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66332768757 : Int) * (66332768757 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4400036210969635325049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G007082P07AtanDown * q11EdgeS002G007082P07AtanDown) = N3.frac (4400036210969635325049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082P07AtanDown ^ 2) = (q11EdgeS002G007082P07AtanDown * q11EdgeS002G007082P07AtanDown) := pow_two q11EdgeS002G007082P07AtanDown
  have hBridge8 : (q11EdgeS002G007082P07AtanDown ^ 2) = N3.frac (4400036210969635325049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082P07AtanDown ^ 2)) = N3.frac (-4400036210969635325049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4400036210969635325049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082P07AtanH0 = N3.frac (966194716784050333646186774526634252628545398690337989853454420213403424940066303214444612692501832690210506074221024853) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e50c728a8c367279
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082P07AtanH1 = N3.frac (3184552811269034427517987102064871309741623642294110696369408849137843580442068404905208838425289) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5066504c9959c454
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4400036210969635325049 : Int) * (3184552811269034427517987102064871309741623642294110696369408849137843580442068404905208838425289 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-4670715895109634144368773540904391528619376933930616044791529267211159509624966250802907827862488699264807606938921387 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082P07AtanDown ^ 2)) * q11EdgeS002G007082P07AtanH1) = N3.frac (-4670715895109634144368773540904391528619376933930616044791529267211159509624966250802907827862488699264807606938921387) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-4670715895109634144368773540904391528619376933930616044791529267211159509624966250802907827862488699264807606938921387 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (966194716784050333646186774526634252628545398690337989853454420213403424940066303214444612692501832690210506074221024853 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G007082P07AtanDown ^ 2)) * q11EdgeS002G007082P07AtanH1)) = N3.frac (966194716784050333646186774526634252628545398690337989853454420213403424940066303214444612692501832690210506074221024853) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (966194716784050333646186774526634252628545398690337989853454420213403424940066303214444612692501832690210506074221024853 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (966194716784050333646186774526634252628545398690337989853454420213403424940066303214444612692501832690210506074221024853 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G007082P07AtanDown ^ 2)) * q11EdgeS002G007082P07AtanH1)) = q11EdgeS002G007082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082P07AtanDown ^ 2) 0 5 q11EdgeS002G007082P07AtanH1 q11EdgeS002G007082P07AtanH0 q11EdgeS002G007082P07AtanH1_exact hBridge33
theorem q11EdgeS002G007082P07AtanP0_exact : (q11EdgeS002G007082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G007082P07AtanP0 := by
  have hBridge1 : q11EdgeS002G007082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G007082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9dafd82025428733 : q11EdgeS002G007082P07AtanP1 = N3.frac (4400036210969635325049) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G007082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P07AtanP1_exact : (q11EdgeS002G007082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G007082P07AtanP1 := by
  have hBridge1 : q11EdgeS002G007082P07AtanP1 = N3.frac (4400036210969635325049) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9dafd82025428733
  have hBridge2 : q11EdgeS002G007082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G007082P07AtanDown = N3.frac (66332768757) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66332768757 : Int) * (66332768757 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4400036210969635325049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G007082P07AtanDown * q11EdgeS002G007082P07AtanDown) = N3.frac (4400036210969635325049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P07AtanDown ^ 2) = (q11EdgeS002G007082P07AtanDown * q11EdgeS002G007082P07AtanDown) := pow_two q11EdgeS002G007082P07AtanDown
  have hBridge10 : (q11EdgeS002G007082P07AtanDown ^ 2) = N3.frac (4400036210969635325049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4400036210969635325049 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4400036210969635325049 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P07AtanP0 * (q11EdgeS002G007082P07AtanDown ^ 2)) = N3.frac (4400036210969635325049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4400036210969635325049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (4400036210969635325049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082P07AtanP0 * (q11EdgeS002G007082P07AtanDown ^ 2)) = q11EdgeS002G007082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P07AtanDown ^ 2) 0 q11EdgeS002G007082P07AtanP0 q11EdgeS002G007082P07AtanP1 q11EdgeS002G007082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9dbc0d2ba5febcf1 : q11EdgeS002G007082P07AtanP2 = N3.frac (19360318657844025182361632712162879886852401) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G007082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P07AtanP2_exact : (q11EdgeS002G007082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G007082P07AtanP2 := by
  have hBridge1 : q11EdgeS002G007082P07AtanP2 = N3.frac (19360318657844025182361632712162879886852401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9dbc0d2ba5febcf1
  have hBridge2 : q11EdgeS002G007082P07AtanP1 = N3.frac (4400036210969635325049) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9dafd82025428733
  have hBridge3 : q11EdgeS002G007082P07AtanDown = N3.frac (66332768757) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66332768757 : Int) * (66332768757 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4400036210969635325049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G007082P07AtanDown * q11EdgeS002G007082P07AtanDown) = N3.frac (4400036210969635325049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P07AtanDown ^ 2) = (q11EdgeS002G007082P07AtanDown * q11EdgeS002G007082P07AtanDown) := pow_two q11EdgeS002G007082P07AtanDown
  have hBridge10 : (q11EdgeS002G007082P07AtanDown ^ 2) = N3.frac (4400036210969635325049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4400036210969635325049 : Int) * (4400036210969635325049 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (19360318657844025182361632712162879886852401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P07AtanP1 * (q11EdgeS002G007082P07AtanDown ^ 2)) = N3.frac (19360318657844025182361632712162879886852401) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19360318657844025182361632712162879886852401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (19360318657844025182361632712162879886852401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082P07AtanP1 * (q11EdgeS002G007082P07AtanDown ^ 2)) = q11EdgeS002G007082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P07AtanDown ^ 2) 1 q11EdgeS002G007082P07AtanP1 q11EdgeS002G007082P07AtanP2 q11EdgeS002G007082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2d36708d16a72b73 : q11EdgeS002G007082P07AtanP3 = N3.frac (85186103150424760209393848019478942156355672820360282185121092649) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G007082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P07AtanP3_exact : (q11EdgeS002G007082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G007082P07AtanP3 := by
  have hBridge1 : q11EdgeS002G007082P07AtanP3 = N3.frac (85186103150424760209393848019478942156355672820360282185121092649) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2d36708d16a72b73
  have hBridge2 : q11EdgeS002G007082P07AtanP2 = N3.frac (19360318657844025182361632712162879886852401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9dbc0d2ba5febcf1
  have hBridge3 : q11EdgeS002G007082P07AtanDown = N3.frac (66332768757) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66332768757 : Int) * (66332768757 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4400036210969635325049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G007082P07AtanDown * q11EdgeS002G007082P07AtanDown) = N3.frac (4400036210969635325049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P07AtanDown ^ 2) = (q11EdgeS002G007082P07AtanDown * q11EdgeS002G007082P07AtanDown) := pow_two q11EdgeS002G007082P07AtanDown
  have hBridge10 : (q11EdgeS002G007082P07AtanDown ^ 2) = N3.frac (4400036210969635325049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19360318657844025182361632712162879886852401 : Int) * (4400036210969635325049 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (85186103150424760209393848019478942156355672820360282185121092649 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P07AtanP2 * (q11EdgeS002G007082P07AtanDown ^ 2)) = N3.frac (85186103150424760209393848019478942156355672820360282185121092649) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (85186103150424760209393848019478942156355672820360282185121092649 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (85186103150424760209393848019478942156355672820360282185121092649 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082P07AtanP2 * (q11EdgeS002G007082P07AtanDown ^ 2)) = q11EdgeS002G007082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P07AtanDown ^ 2) 2 q11EdgeS002G007082P07AtanP2 q11EdgeS002G007082P07AtanP3 q11EdgeS002G007082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9048ce942bb05fb6 : q11EdgeS002G007082P07AtanP4 = N3.frac (374821938533263476619819868744997615948088811009886668656775867692224074952139159464801) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G007082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P07AtanP4_exact : (q11EdgeS002G007082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G007082P07AtanP4 := by
  have hBridge1 : q11EdgeS002G007082P07AtanP4 = N3.frac (374821938533263476619819868744997615948088811009886668656775867692224074952139159464801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9048ce942bb05fb6
  have hBridge2 : q11EdgeS002G007082P07AtanP3 = N3.frac (85186103150424760209393848019478942156355672820360282185121092649) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2d36708d16a72b73
  have hBridge3 : q11EdgeS002G007082P07AtanDown = N3.frac (66332768757) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66332768757 : Int) * (66332768757 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4400036210969635325049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G007082P07AtanDown * q11EdgeS002G007082P07AtanDown) = N3.frac (4400036210969635325049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P07AtanDown ^ 2) = (q11EdgeS002G007082P07AtanDown * q11EdgeS002G007082P07AtanDown) := pow_two q11EdgeS002G007082P07AtanDown
  have hBridge10 : (q11EdgeS002G007082P07AtanDown ^ 2) = N3.frac (4400036210969635325049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (85186103150424760209393848019478942156355672820360282185121092649 : Int) * (4400036210969635325049 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (374821938533263476619819868744997615948088811009886668656775867692224074952139159464801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P07AtanP3 * (q11EdgeS002G007082P07AtanDown ^ 2)) = N3.frac (374821938533263476619819868744997615948088811009886668656775867692224074952139159464801) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (374821938533263476619819868744997615948088811009886668656775867692224074952139159464801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (374821938533263476619819868744997615948088811009886668656775867692224074952139159464801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082P07AtanP3 * (q11EdgeS002G007082P07AtanDown ^ 2)) = q11EdgeS002G007082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P07AtanDown ^ 2) 3 q11EdgeS002G007082P07AtanP3 q11EdgeS002G007082P07AtanP4 q11EdgeS002G007082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9534b3c4705c39f6 : q11EdgeS002G007082P07AtanP5 = N3.frac (1649230102212194178802893055606455616761648527771903170659977269615619693909255027010049413449743962509100249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G007082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P07AtanP5_exact : (q11EdgeS002G007082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G007082P07AtanP5 := by
  have hBridge1 : q11EdgeS002G007082P07AtanP5 = N3.frac (1649230102212194178802893055606455616761648527771903170659977269615619693909255027010049413449743962509100249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9534b3c4705c39f6
  have hBridge2 : q11EdgeS002G007082P07AtanP4 = N3.frac (374821938533263476619819868744997615948088811009886668656775867692224074952139159464801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9048ce942bb05fb6
  have hBridge3 : q11EdgeS002G007082P07AtanDown = N3.frac (66332768757) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66332768757 : Int) * (66332768757 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4400036210969635325049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G007082P07AtanDown * q11EdgeS002G007082P07AtanDown) = N3.frac (4400036210969635325049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P07AtanDown ^ 2) = (q11EdgeS002G007082P07AtanDown * q11EdgeS002G007082P07AtanDown) := pow_two q11EdgeS002G007082P07AtanDown
  have hBridge10 : (q11EdgeS002G007082P07AtanDown ^ 2) = N3.frac (4400036210969635325049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (374821938533263476619819868744997615948088811009886668656775867692224074952139159464801 : Int) * (4400036210969635325049 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1649230102212194178802893055606455616761648527771903170659977269615619693909255027010049413449743962509100249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P07AtanP4 * (q11EdgeS002G007082P07AtanDown ^ 2)) = N3.frac (1649230102212194178802893055606455616761648527771903170659977269615619693909255027010049413449743962509100249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1649230102212194178802893055606455616761648527771903170659977269615619693909255027010049413449743962509100249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1649230102212194178802893055606455616761648527771903170659977269615619693909255027010049413449743962509100249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082P07AtanP4 * (q11EdgeS002G007082P07AtanDown ^ 2)) = q11EdgeS002G007082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P07AtanDown ^ 2) 4 q11EdgeS002G007082P07AtanP4 q11EdgeS002G007082P07AtanP5 q11EdgeS002G007082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e9e79e45c2570bc8 : q11EdgeS002G007082P07AtanP6 = N3.frac (7256672169954807256523060293960997057183686885271037414500911218697900214468531486160011836692460987868817829633352979559641837201) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G007082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P07AtanP6_exact : (q11EdgeS002G007082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G007082P07AtanP6 := by
  have hBridge1 : q11EdgeS002G007082P07AtanP6 = N3.frac (7256672169954807256523060293960997057183686885271037414500911218697900214468531486160011836692460987868817829633352979559641837201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e9e79e45c2570bc8
  have hBridge2 : q11EdgeS002G007082P07AtanP5 = N3.frac (1649230102212194178802893055606455616761648527771903170659977269615619693909255027010049413449743962509100249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9534b3c4705c39f6
  have hBridge3 : q11EdgeS002G007082P07AtanDown = N3.frac (66332768757) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66332768757 : Int) * (66332768757 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4400036210969635325049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G007082P07AtanDown * q11EdgeS002G007082P07AtanDown) = N3.frac (4400036210969635325049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082P07AtanDown ^ 2) = (q11EdgeS002G007082P07AtanDown * q11EdgeS002G007082P07AtanDown) := pow_two q11EdgeS002G007082P07AtanDown
  have hBridge10 : (q11EdgeS002G007082P07AtanDown ^ 2) = N3.frac (4400036210969635325049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1649230102212194178802893055606455616761648527771903170659977269615619693909255027010049413449743962509100249 : Int) * (4400036210969635325049 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (7256672169954807256523060293960997057183686885271037414500911218697900214468531486160011836692460987868817829633352979559641837201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082P07AtanP5 * (q11EdgeS002G007082P07AtanDown ^ 2)) = N3.frac (7256672169954807256523060293960997057183686885271037414500911218697900214468531486160011836692460987868817829633352979559641837201) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7256672169954807256523060293960997057183686885271037414500911218697900214468531486160011836692460987868817829633352979559641837201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (7256672169954807256523060293960997057183686885271037414500911218697900214468531486160011836692460987868817829633352979559641837201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082P07AtanP5 * (q11EdgeS002G007082P07AtanDown ^ 2)) = q11EdgeS002G007082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082P07AtanDown ^ 2) 5 q11EdgeS002G007082P07AtanP5 q11EdgeS002G007082P07AtanP6 q11EdgeS002G007082P07AtanP5_exact hBridge19
def q11EdgeS002G007082P07AtanSeries : QI := ⟨((251811637854575746148875530599659062787547480183801740777012421680490205552742163623185563287574232546993614602142300864367020739274257828838122136112545467 : Rat) / (5005 * 2 ^ 507)), ((251811637856853659089284550419871180108404668832200205111212845431336359289025468423240188515188682745763738025881040252326092104637343595528664416850460997 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS002G007082P07AtanShifted : QI := ⟨((251811637854575746148875530599659062787547480183801740777012421680490205552742163623185563287574232546993614602142300864367020739274257828838122136112545467 : Rat) / (5005 * 2 ^ 507)), ((251811637856853659089284550419871180108404668832200205111212845431336359289025468423240188515188682745763738025881040252326092104637343595528664416850460997 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS002G007082P07AtanPositive : QI := ⟨((58026319443846285371911449199017141986198493072389102825790926126393048442745609070523270323899921131538969029414542724978465115964086298966587593038289768495900254264719 : Rat) / (95462799072265625 * 2 ^ 507)), ((58026319443889733113436991355530833677766551808909424289158021531070082799243491602840244220007745528301286957413601936407008046413772085903295413871604580603528541381233 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS002G007082P07AtanValue : QI := ⟨((1595081526481 : Rat) / 1099511627776), ((1595081526483 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d7b5d8ed3cf1a162 : q11EdgeS002G007082P07AtanSeries.lo = N3.frac (251811637854575746148875530599659062787547480183801740777012421680490205552742163623185563287574232546993614602142300864367020739274257828838122136112545467) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G007082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_37d54d8a17e031a0 : q11EdgeS002G007082P07AtanSeries.hi = N3.frac (251811637856853659089284550419871180108404668832200205111212845431336359289025468423240188515188682745763738025881040252326092104637343595528664416850460997) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G007082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P07AtanSeries_exact : atser q11EdgeS002G007082P07AtanRatio = q11EdgeS002G007082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G007082P07AtanRatio q11EdgeS002G007082P07AtanDown q11EdgeS002G007082P07AtanUp q11EdgeS002G007082P07AtanH0 q11EdgeS002G007082P07AtanP6 q11EdgeS002G007082P07AtanSeries
    q11EdgeS002G007082P07AtanDown_exact q11EdgeS002G007082P07AtanUp_exact q11EdgeS002G007082P07AtanH0_exact q11EdgeS002G007082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P07AtanDown = N3.frac (66332768757) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G007082P07AtanUp = N3.frac (132665537515) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G007082P07AtanH0 = N3.frac (966194716784050333646186774526634252628545398690337989853454420213403424940066303214444612692501832690210506074221024853) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e50c728a8c367279
  have hBridge7 : q11EdgeS002G007082P07AtanP6 = N3.frac (7256672169954807256523060293960997057183686885271037414500911218697900214468531486160011836692460987868817829633352979559641837201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e9e79e45c2570bc8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (66332768757 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66332768757 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G007082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (66332768757 : Int) * (966194716784050333646186774526634252628545398690337989853454420213403424940066303214444612692501832690210506074221024853 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (64090370722671517487601203969506928017124821348602560531121404373655195978501224675371600275916151215638436717073247120481598917721 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G007082P07AtanDown * q11EdgeS002G007082P07AtanH0) = N3.frac (64090370722671517487601203969506928017124821348602560531121404373655195978501224675371600275916151215638436717073247120481598917721) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (66332768757 : Int) * (7256672169954807256523060293960997057183686885271037414500911218697900214468531486160011836692460987868817829633352979559641837201 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (481355156994969632887449738317283261371323007833377314085584102435674869567801804724825611063703862433546075344027825287686669676796573129157 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G007082P07AtanDown * q11EdgeS002G007082P07AtanP6) = N3.frac (481355156994969632887449738317283261371323007833377314085584102435674869567801804724825611063703862433546075344027825287686669676796573129157) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (481355156994969632887449738317283261371323007833377314085584102435674869567801804724825611063703862433546075344027825287686669676796573129157 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (481355156994969632887449738317283261371323007833377314085584102435674869567801804724825611063703862433546075344027825287686669676796573129157 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G007082P07AtanDown * q11EdgeS002G007082P07AtanP6) / (13 : Rat)) = N3.frac (481355156994969632887449738317283261371323007833377314085584102435674869567801804724825611063703862433546075344027825287686669676796573129157) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((64090370722671517487601203969506928017124821348602560531121404373655195978501224675371600275916151215638436717073247120481598917721 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (481355156994969632887449738317283261371323007833377314085584102435674869567801804724825611063703862433546075344027825287686669676796573129157 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (251811637854575746148875530599659062787547480183801740777012421680490205552742163623185563287574232546993614602142300864367020739274257828838122136112545467 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G007082P07AtanDown * q11EdgeS002G007082P07AtanH0) - ((q11EdgeS002G007082P07AtanDown * q11EdgeS002G007082P07AtanP6) / (13 : Rat))) = N3.frac (251811637854575746148875530599659062787547480183801740777012421680490205552742163623185563287574232546993614602142300864367020739274257828838122136112545467) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((64090370722671517487601203969506928017124821348602560531121404373655195978501224675371600275916151215638436717073247120481598917721 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (481355156994969632887449738317283261371323007833377314085584102435674869567801804724825611063703862433546075344027825287686669676796573129157 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (251811637854946389619761657216982399086051788295057659493044122212336105311617633272752770677212348267512666576216131342381922164745776564489255497421996357 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G007082P07AtanDown * q11EdgeS002G007082P07AtanH0) + ((q11EdgeS002G007082P07AtanDown * q11EdgeS002G007082P07AtanP6) / (13 : Rat))) = N3.frac (251811637854946389619761657216982399086051788295057659493044122212336105311617633272752770677212348267512666576216131342381922164745776564489255497421996357) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((132665537515 : Int) * 549755813888 - (66332768757 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G007082P07AtanUp - q11EdgeS002G007082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((251811637854946389619761657216982399086051788295057659493044122212336105311617633272752770677212348267512666576216131342381922164745776564489255497421996357 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (251811637856853659089284550419871180108404668832200205111212845431336359289025468423240188515188682745763738025881040252326092104637343595528664416850460997 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G007082P07AtanDown * q11EdgeS002G007082P07AtanH0) + ((q11EdgeS002G007082P07AtanDown * q11EdgeS002G007082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G007082P07AtanUp - q11EdgeS002G007082P07AtanDown)) = N3.frac (251811637856853659089284550419871180108404668832200205111212845431336359289025468423240188515188682745763738025881040252326092104637343595528664416850460997) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G007082P07AtanSeries.lo = N3.frac (251811637854575746148875530599659062787547480183801740777012421680490205552742163623185563287574232546993614602142300864367020739274257828838122136112545467) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d7b5d8ed3cf1a162
  have hBridge52 : q11EdgeS002G007082P07AtanSeries.hi = N3.frac (251811637856853659089284550419871180108404668832200205111212845431336359289025468423240188515188682745763738025881040252326092104637343595528664416850460997) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_37d54d8a17e031a0
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (251811637854575746148875530599659062787547480183801740777012421680490205552742163623185563287574232546993614602142300864367020739274257828838122136112545467 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (251811637854575746148875530599659062787547480183801740777012421680490205552742163623185563287574232546993614602142300864367020739274257828838122136112545467 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G007082P07AtanDown * q11EdgeS002G007082P07AtanH0) - ((q11EdgeS002G007082P07AtanDown * q11EdgeS002G007082P07AtanP6) / (13 : Rat))) = q11EdgeS002G007082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (251811637856853659089284550419871180108404668832200205111212845431336359289025468423240188515188682745763738025881040252326092104637343595528664416850460997 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (251811637856853659089284550419871180108404668832200205111212845431336359289025468423240188515188682745763738025881040252326092104637343595528664416850460997 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G007082P07AtanDown * q11EdgeS002G007082P07AtanH0) + ((q11EdgeS002G007082P07AtanDown * q11EdgeS002G007082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G007082P07AtanUp - q11EdgeS002G007082P07AtanDown)) = q11EdgeS002G007082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8f90e7043bc67a89 : q11EdgeS002G007082P07AtanShifted.lo = N3.frac (251811637854575746148875530599659062787547480183801740777012421680490205552742163623185563287574232546993614602142300864367020739274257828838122136112545467) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G007082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1a41ca8ab6681d28 : q11EdgeS002G007082P07AtanShifted.hi = N3.frac (251811637856853659089284550419871180108404668832200205111212845431336359289025468423240188515188682745763738025881040252326092104637343595528664416850460997) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G007082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P07AtanShifted_exact : atanS q11EdgeS002G007082P07AtanReduced = q11EdgeS002G007082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G007082P07AtanReduced q11EdgeS002G007082P07AtanRatio q11EdgeS002G007082P07AtanIndex q11EdgeS002G007082P07AtanSeries q11EdgeS002G007082P07AtanShifted
    q11EdgeS002G007082P07AtanIndex_exact q11EdgeS002G007082P07AtanRatio_exact q11EdgeS002G007082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P07AtanSeries.lo = N3.frac (251811637854575746148875530599659062787547480183801740777012421680490205552742163623185563287574232546993614602142300864367020739274257828838122136112545467) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d7b5d8ed3cf1a162
  have hBridge5 : q11EdgeS002G007082P07AtanSeries.hi = N3.frac (251811637856853659089284550419871180108404668832200205111212845431336359289025468423240188515188682745763738025881040252326092104637343595528664416850460997) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_37d54d8a17e031a0
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (251811637854575746148875530599659062787547480183801740777012421680490205552742163623185563287574232546993614602142300864367020739274257828838122136112545467 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (251811637854575746148875530599659062787547480183801740777012421680490205552742163623185563287574232546993614602142300864367020739274257828838122136112545467 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G007082P07AtanSeries.lo) = N3.frac (251811637854575746148875530599659062787547480183801740777012421680490205552742163623185563287574232546993614602142300864367020739274257828838122136112545467) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (251811637856853659089284550419871180108404668832200205111212845431336359289025468423240188515188682745763738025881040252326092104637343595528664416850460997 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (251811637856853659089284550419871180108404668832200205111212845431336359289025468423240188515188682745763738025881040252326092104637343595528664416850460997 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G007082P07AtanSeries.hi) = N3.frac (251811637856853659089284550419871180108404668832200205111212845431336359289025468423240188515188682745763738025881040252326092104637343595528664416850460997) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G007082P07AtanShifted.lo = N3.frac (251811637854575746148875530599659062787547480183801740777012421680490205552742163623185563287574232546993614602142300864367020739274257828838122136112545467) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8f90e7043bc67a89
  have hBridge17 : q11EdgeS002G007082P07AtanShifted.hi = N3.frac (251811637856853659089284550419871180108404668832200205111212845431336359289025468423240188515188682745763738025881040252326092104637343595528664416850460997) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1a41ca8ab6681d28
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (251811637854575746148875530599659062787547480183801740777012421680490205552742163623185563287574232546993614602142300864367020739274257828838122136112545467 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (251811637854575746148875530599659062787547480183801740777012421680490205552742163623185563287574232546993614602142300864367020739274257828838122136112545467 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G007082P07AtanSeries.lo) = q11EdgeS002G007082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (251811637856853659089284550419871180108404668832200205111212845431336359289025468423240188515188682745763738025881040252326092104637343595528664416850460997 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (251811637856853659089284550419871180108404668832200205111212845431336359289025468423240188515188682745763738025881040252326092104637343595528664416850460997 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G007082P07AtanSeries.hi) = q11EdgeS002G007082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G007082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b51098b6474db9dc : q11EdgeS002G007082P07AtanPositive.lo = N3.frac (58026319443846285371911449199017141986198493072389102825790926126393048442745609070523270323899921131538969029414542724978465115964086298966587593038289768495900254264719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G007082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b93c4dab26331528 : q11EdgeS002G007082P07AtanPositive.hi = N3.frac (58026319443889733113436991355530833677766551808909424289158021531070082799243491602840244220007745528301286957413601936407008046413772085903295413871604580603528541381233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G007082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082P07AtanPositive_exact : atanP q11EdgeS002G007082P07AtanMagnitude = q11EdgeS002G007082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G007082P07AtanMagnitude q11EdgeS002G007082P07AtanReduced q11EdgeS002G007082P07AtanShifted q11EdgeS002G007082P07AtanPositive
    q11EdgeS002G007082P07AtanReduced_exact q11EdgeS002G007082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P07AtanMagnitude = N3.frac (199318631484015511403) (24049507721875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24049507721875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24049507721874999999 rfl
  have hInt7 : (1 : Int) * 24049507721875000000 < (199318631484015511403 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175269123762140511402 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G007082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G007082P07AtanShifted.lo = N3.frac (251811637854575746148875530599659062787547480183801740777012421680490205552742163623185563287574232546993614602142300864367020739274257828838122136112545467) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8f90e7043bc67a89
  have hBridge24 : q11EdgeS002G007082P07AtanShifted.hi = N3.frac (251811637856853659089284550419871180108404668832200205111212845431336359289025468423240188515188682745763738025881040252326092104637343595528664416850460997) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1a41ca8ab6681d28
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (251811637856853659089284550419871180108404668832200205111212845431336359289025468423240188515188682745763738025881040252326092104637343595528664416850460997 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (58026319443846285371911449199017141986198493072389102825790926126393048442745609070523270323899921131538969029414542724978465115964086298966587593038289768495900254264719 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G007082P07AtanShifted.hi) = N3.frac (58026319443846285371911449199017141986198493072389102825790926126393048442745609070523270323899921131538969029414542724978465115964086298966587593038289768495900254264719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (251811637854575746148875530599659062787547480183801740777012421680490205552742163623185563287574232546993614602142300864367020739274257828838122136112545467 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (58026319443889733113436991355530833677766551808909424289158021531070082799243491602840244220007745528301286957413601936407008046413772085903295413871604580603528541381233 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G007082P07AtanShifted.lo) = N3.frac (58026319443889733113436991355530833677766551808909424289158021531070082799243491602840244220007745528301286957413601936407008046413772085903295413871604580603528541381233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G007082P07AtanPositive.lo = N3.frac (58026319443846285371911449199017141986198493072389102825790926126393048442745609070523270323899921131538969029414542724978465115964086298966587593038289768495900254264719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b51098b6474db9dc
  have hBridge46 : q11EdgeS002G007082P07AtanPositive.hi = N3.frac (58026319443889733113436991355530833677766551808909424289158021531070082799243491602840244220007745528301286957413601936407008046413772085903295413871604580603528541381233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b93c4dab26331528
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (58026319443846285371911449199017141986198493072389102825790926126393048442745609070523270323899921131538969029414542724978465115964086298966587593038289768495900254264719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (58026319443846285371911449199017141986198493072389102825790926126393048442745609070523270323899921131538969029414542724978465115964086298966587593038289768495900254264719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G007082P07AtanShifted.hi) = q11EdgeS002G007082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (58026319443889733113436991355530833677766551808909424289158021531070082799243491602840244220007745528301286957413601936407008046413772085903295413871604580603528541381233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (58026319443889733113436991355530833677766551808909424289158021531070082799243491602840244220007745528301286957413601936407008046413772085903295413871604580603528541381233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G007082P07AtanShifted.lo) = q11EdgeS002G007082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G007082P07AtanValue_exact : atanI q11EdgeS002G007082P07AtanArgument = q11EdgeS002G007082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G007082P07AtanArgument q11EdgeS002G007082P07AtanMagnitude q11EdgeS002G007082P07AtanPositive q11EdgeS002G007082P07AtanValue
    q11EdgeS002G007082P07AtanMagnitude_exact q11EdgeS002G007082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P07AtanArgument = N3.frac (199318631484015511403) (24049507721875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24049507721875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24049507721874999999 rfl
  have hInt7 : (0 : Int) * 24049507721875000000 ≤ (199318631484015511403 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199318631484015511403 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G007082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G007082P07AtanPositive.lo = N3.frac (58026319443846285371911449199017141986198493072389102825790926126393048442745609070523270323899921131538969029414542724978465115964086298966587593038289768495900254264719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b51098b6474db9dc
  have hBridge10 : q11EdgeS002G007082P07AtanPositive.hi = N3.frac (58026319443889733113436991355530833677766551808909424289158021531070082799243491602840244220007745528301286957413601936407008046413772085903295413871604580603528541381233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b93c4dab26331528
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1595081526481 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (58026319443846285371911449199017141986198493072389102825790926126393048442745609070523270323899921131538969029414542724978465115964086298966587593038289768495900254264719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7225310812462975789636556333759512181294901684897173944233704626684012072326474203071867328760946324769696081745205157102102382375055802839959328896691749133473697234944 rfl
  have hInt13 : (58026319443846285371911449199017141986198493072389102825790926126393048442745609070523270323899921131538969029414542724978465115964086298966587593038289768495900254264719 : Int) * 1099511627776 < ((1595081526481 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 32773029013025769472609572652134369061000736597440568417494501665603950942823418734405590708570963603306934421327153620732693440408529139132475438156108250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS002G007082P07AtanPositive.lo) = N3.frac (1595081526481) 1099511627776 := root129_rdn_cert (1595081526481 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1595081526483 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (58026319443889733113436991355530833677766551808909424289158021531070082799243491602840244220007745528301286957413601936407008046413772085903295413871604580603528541381233 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14998267994913996516668940374868826218835813692104853816040987211659554862249474569609122585530485589766225733077026145898481822102603631815258392153863023354471207927807 rfl
  have hInt17 : (58026319443889733113436991355530833677766551808909424289158021531070082799243491602840244220007745528301286957413601936407008046413772085903295413871604580603528541381233 : Int) * 1099511627776 ≤ (1595081526483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 25000071830574748745577188611025055023459824590232888545687219080628408152900418367868335451801424338310404769995332631936314000680981310157176374898936976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS002G007082P07AtanPositive.hi) = N3.frac (1595081526483) 1099511627776 := root129_rup_cert (1595081526483 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G007082P07AtanValue.lo = N3.frac (1595081526481) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G007082P07AtanValue.hi = N3.frac (1595081526483) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1595081526481 : Int) * 1099511627776 = (1595081526481 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G007082P07AtanPositive.lo) = q11EdgeS002G007082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1595081526483 : Int) * 1099511627776 = (1595081526483 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G007082P07AtanPositive.hi) = q11EdgeS002G007082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G007082P07 : EV := ⟨⟨((-808150692311 : Rat) / 1099511627776), ((-808150692309 : Rat) / 1099511627776)⟩, ⟨((541326582813 : Rat) / 2199023255552), ((541326582815 : Rat) / 2199023255552)⟩, ⟨((1595081526481 : Rat) / 1099511627776), ((1595081526483 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G007082P07AtU_exact : edge q11EdgeS002G007082P07U q11EdgeS002G007082Y = q11EdgeS002G007082P07 := by
  refine q11Edge082_exact q11EdgeS002G007082P07U q11EdgeS002G007082Y q11EdgeS002G007082P07LogArgument q11EdgeS002G007082P07AtanArgument q11EdgeS002G007082P07LogValue q11EdgeS002G007082P07AtanValue q11EdgeS002G007082P07
    q11EdgeS002G007082P07LogArgument_exact q11EdgeS002G007082P07AtanArgument_exact q11EdgeS002G007082P07LogValue_exact q11EdgeS002G007082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082P07U = N3.frac (199318631484015511403) (156955864582798375625) := rfl
  have hBridge5 : q11EdgeS002G007082Y = N3.frac (38479212355000000) (251129383332477401) := rfl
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
  have hInt17 : 0 < (156955864582798375625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156955864582798375624 rfl
  have hInt18 : (0 : Int) * 156955864582798375625 ≤ (199318631484015511403 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199318631484015511403 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G007082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251129383332477401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251129383332477400 rfl
  have hInt22 : (0 : Int) * 251129383332477401 ≤ (38479212355000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38479212355000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G007082P07LogValue.lo = N3.frac (541326582813) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G007082P07LogValue.hi = N3.frac (541326582815) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (541326582813 : Int) * (2199023255552 : Int) = (541326582813 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P07LogValue.lo) = N3.frac (541326582813) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (541326582815 : Int) * (2199023255552 : Int) = (541326582815 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P07LogValue.hi) = N3.frac (541326582815) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G007082P07AtanValue.lo = N3.frac (1595081526481) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G007082P07AtanValue.hi = N3.frac (1595081526483) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((541326582813 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1657696672739 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1657696672739) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (156955864582798375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (345149596312844138225304862720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (199318631484015511403 : Int) * (-1657696672739 : Int) * (345149596312844138225304862720000 : Int) = (-330409832225943403115818613742817 : Int) * 156955864582798375625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G007082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P07LogValue.lo) - (1 : Rat))) = N3.frac (-330409832225943403115818613742817) (345149596312844138225304862720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4314369953910551727816310784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (38479212355000000 : Int) * (1595081526481 : Int) * (4314369953910551727816310784 : Int) = (959023137203124294886796875 : Int) * 251129383332477401 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G007082Y * q11EdgeS002G007082P07AtanValue.lo) = N3.frac (959023137203124294886796875) (4314369953910551727816310784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (345149596312844138225304862720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4314369953910551727816310784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (345149596312844138225304862720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-330409832225943403115818613742817 : Int) * 4314369953910551727816310784 + (959023137203124294886796875 : Int) * 345149596312844138225304862720000) * (345149596312844138225304862720000 : Int) = (-253687981249693459524874863742817 : Int) * 345149596312844138225304862720000 * 4314369953910551727816310784 := rfl
  have hBridge57 : ((q11EdgeS002G007082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082P07AtanValue.lo)) = N3.frac (-253687981249693459524874863742817) (345149596312844138225304862720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((541326582815 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1657696672737 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1657696672737) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (156955864582798375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (345149596312844138225304862720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (199318631484015511403 : Int) * (-1657696672737 : Int) * (345149596312844138225304862720000 : Int) = (-330409832225544765852850582720011 : Int) * 156955864582798375625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G007082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P07LogValue.hi) - (1 : Rat))) = N3.frac (-330409832225544765852850582720011) (345149596312844138225304862720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4314369953910551727816310784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (38479212355000000 : Int) * (1595081526483 : Int) * (4314369953910551727816310784 : Int) = (959023137204326770272890625 : Int) * 251129383332477401 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G007082Y * q11EdgeS002G007082P07AtanValue.hi) = N3.frac (959023137204326770272890625) (4314369953910551727816310784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (345149596312844138225304862720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4314369953910551727816310784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (345149596312844138225304862720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-330409832225544765852850582720011 : Int) * 4314369953910551727816310784 + (959023137204326770272890625 : Int) * 345149596312844138225304862720000) * (345149596312844138225304862720000 : Int) = (-253687981249198624231019332720011 : Int) * 345149596312844138225304862720000 * 4314369953910551727816310784 := rfl
  have hBridge77 : ((q11EdgeS002G007082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082P07AtanValue.hi)) = N3.frac (-253687981249198624231019332720011) (345149596312844138225304862720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (345149596312844138225304862720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-808150692311 : Int) * 345149596312844138225304862720000 ≤ (-253687981249693459524874863742817 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29340865002370709631891048235008 rfl
  have hInt80 : (-253687981249693459524874863742817 : Int) * 1099511627776 < ((-808150692311 : Int)+1) * 345149596312844138225304862720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315808731310473428593413814484991 rfl
  have hBridge81 : (rdn ((q11EdgeS002G007082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082P07AtanValue.lo))) = N3.frac (-808150692311) 1099511627776 := root129_rdn_cert (-808150692311 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (345149596312844138225304862720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-808150692309 : Int)-1) * 345149596312844138225304862720000 < (-253687981249198624231019332720011 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 228268428117636777272877424574463 rfl
  have hInt84 : (-253687981249198624231019332720011 : Int) * 1099511627776 ≤ (-808150692309 : Int) * 345149596312844138225304862720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116881168195207360952427438145536 rfl
  have hBridge85 : (rup ((q11EdgeS002G007082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082P07AtanValue.hi))) = N3.frac (-808150692309) 1099511627776 := root129_rup_cert (-808150692309 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G007082P07.g.lo = N3.frac (-808150692311) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-808150692311 : Int) * 1099511627776 = (-808150692311 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G007082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082P07AtanValue.lo))) = q11EdgeS002G007082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G007082P07.g.hi = N3.frac (-808150692309) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-808150692309 : Int) * 1099511627776 = (-808150692309 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G007082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082P07AtanValue.hi))) = q11EdgeS002G007082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G007082P07.l.lo = N3.frac (541326582813) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (541326582813 : Int) * 2199023255552 = (541326582813 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P07LogValue.lo) = q11EdgeS002G007082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G007082P07.l.hi = N3.frac (541326582815) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (541326582815 : Int) * 2199023255552 = (541326582815 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082P07LogValue.hi) = q11EdgeS002G007082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G007082P07.a.lo = N3.frac (1595081526481) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1595081526481 : Int) * 1099511627776 = (1595081526481 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G007082P07AtanValue.lo = q11EdgeS002G007082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G007082P07.a.hi = N3.frac (1595081526483) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1595081526483 : Int) * 1099511627776 = (1595081526483 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G007082P07AtanValue.hi = q11EdgeS002G007082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G007082P07_exact : edge (q11EdgeS002G007082X - pinnedEdge 7) q11EdgeS002G007082Y = q11EdgeS002G007082P07 := by
  rw [q11EdgeS002G007082P07U_exact]
  exact q11EdgeS002G007082P07AtU_exact

end Li2Lean.P0.Q11Data
end
