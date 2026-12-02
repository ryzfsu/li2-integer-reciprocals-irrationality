/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G023.Coordinates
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
def q11EdgeS002G023082P07U : Rat := ((795831336508099250323 : Rat) / 628955194080850650625)
def q11EdgeS002G023082P07LogArgument : Rat := ((646310911967885567257569453734794615604329 : Rat) / 395584636161280509304283020206485812890625)
def q11EdgeS002G023082P07AtanArgument : Rat := ((795831336508099250323 : Rat) / 113856909318750000000)
theorem q11EdgeS002G023082P07U_exact : q11EdgeS002G023082X - pinnedEdge 7 = q11EdgeS002G023082P07U := by
  have hBridge1 : q11EdgeS002G023082X = N3.frac (12027247438792449858209) (5031641552646805205000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (628955194080850650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027247438792449858209 : Int) * 32 - (36 : Int) * 5031641552646805205000) * (628955194080850650625 : Int) = (795831336508099250323 : Int) * 5031641552646805205000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G023082X - pinnedEdge 7) = N3.frac (795831336508099250323) (628955194080850650625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G023082P07U = N3.frac (795831336508099250323) (628955194080850650625) := rfl
  have hInt9 : (628955194080850650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (628955194080850650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (795831336508099250323 : Int) * 628955194080850650625 = (795831336508099250323 : Int) * 628955194080850650625 := rfl
  have hBridge12 : (q11EdgeS002G023082X - pinnedEdge 7) = q11EdgeS002G023082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G023082P07LogArgument_exact : q11EdgeS002G023082P07U ^ 2 + q11EdgeS002G023082Y ^ 2 = q11EdgeS002G023082P07LogArgument := by
  have hBridge1 : q11EdgeS002G023082P07U = N3.frac (795831336508099250323) (628955194080850650625) := rfl
  have hInt2 : (628955194080850650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (628955194080850650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (395584636161280509304283020206485812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (795831336508099250323 : Int) * (795831336508099250323 : Int) * (395584636161280509304283020206485812890625 : Int) = (633347516168267506668467891234794615604329 : Int) * 628955194080850650625 * 628955194080850650625 := rfl
  have hBridge6 : (q11EdgeS002G023082P07U * q11EdgeS002G023082P07U) = N3.frac (633347516168267506668467891234794615604329) (395584636161280509304283020206485812890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P07U ^ 2) = (q11EdgeS002G023082P07U * q11EdgeS002G023082P07U) := pow_two q11EdgeS002G023082P07U
  have hBridge8 : (q11EdgeS002G023082P07U ^ 2) = N3.frac (633347516168267506668467891234794615604329) (395584636161280509304283020206485812890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082Y = N3.frac (182171054910000000) (1006328310529361041) := rfl
  have hInt10 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1012696668572878103818964531728603681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (182171054910000000 : Int) * (182171054910000000 : Int) * (1012696668572878103818964531728603681 : Int) = (33186293247022235108100000000000000 : Int) * 1006328310529361041 * 1006328310529361041 := rfl
  have hBridge14 : (q11EdgeS002G023082Y * q11EdgeS002G023082Y) = N3.frac (33186293247022235108100000000000000) (1012696668572878103818964531728603681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G023082Y ^ 2) = (q11EdgeS002G023082Y * q11EdgeS002G023082Y) := pow_two q11EdgeS002G023082Y
  have hBridge16 : (q11EdgeS002G023082Y ^ 2) = N3.frac (33186293247022235108100000000000000) (1012696668572878103818964531728603681) := hBridge15.trans hBridge14
  have hInt17 : (395584636161280509304283020206485812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1012696668572878103818964531728603681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (395584636161280509304283020206485812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((633347516168267506668467891234794615604329 : Int) * 1012696668572878103818964531728603681 + (33186293247022235108100000000000000 : Int) * 395584636161280509304283020206485812890625) * (395584636161280509304283020206485812890625 : Int) = (646310911967885567257569453734794615604329 : Int) * 395584636161280509304283020206485812890625 * 1012696668572878103818964531728603681 := rfl
  have hBridge21 : ((q11EdgeS002G023082P07U ^ 2) + (q11EdgeS002G023082Y ^ 2)) = N3.frac (646310911967885567257569453734794615604329) (395584636161280509304283020206485812890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G023082P07LogArgument = N3.frac (646310911967885567257569453734794615604329) (395584636161280509304283020206485812890625) := rfl
  have hInt23 : (395584636161280509304283020206485812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (395584636161280509304283020206485812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (646310911967885567257569453734794615604329 : Int) * 395584636161280509304283020206485812890625 = (646310911967885567257569453734794615604329 : Int) * 395584636161280509304283020206485812890625 := rfl
  have hBridge26 : ((q11EdgeS002G023082P07U ^ 2) + (q11EdgeS002G023082Y ^ 2)) = q11EdgeS002G023082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G023082P07AtanArgument_exact : q11EdgeS002G023082P07U / q11EdgeS002G023082Y = q11EdgeS002G023082P07AtanArgument := by
  have hBridge1 : q11EdgeS002G023082P07U = N3.frac (795831336508099250323) (628955194080850650625) := rfl
  have hBridge2 : q11EdgeS002G023082Y = N3.frac (182171054910000000) (1006328310529361041) := rfl
  have hInt3 : (628955194080850650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (113856909318750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (182171054910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (795831336508099250323 : Int) * 1006328310529361041 * (113856909318750000000 : Int) = (795831336508099250323 : Int) * 628955194080850650625 * (182171054910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G023082P07U / q11EdgeS002G023082Y) = N3.frac (795831336508099250323) (113856909318750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G023082P07AtanArgument = N3.frac (795831336508099250323) (113856909318750000000) := rfl
  have hInt10 : (113856909318750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (113856909318750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (795831336508099250323 : Int) * 113856909318750000000 = (795831336508099250323 : Int) * 113856909318750000000 := rfl
  have hBridge13 : (q11EdgeS002G023082P07U / q11EdgeS002G023082Y) = q11EdgeS002G023082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G023082P07LogK : Int := 1
def q11EdgeS002G023082P07LogDown : Rat := ((112274703361 : Rat) / 137438953472)
def q11EdgeS002G023082P07LogUp : Rat := ((898197626889 : Rat) / 1099511627776)
def q11EdgeS002G023082P07LogY : Rat := ((-25164250111 : Rat) / 249713656833)
theorem q11EdgeS002G023082P07LogK_exact : logRed q11EdgeS002G023082P07LogArgument = q11EdgeS002G023082P07LogK := by
  have hBridge1 : q11EdgeS002G023082P07LogArgument = N3.frac (646310911967885567257569453734794615604329) (395584636161280509304283020206485812890625) := rfl
  have hInt2 : (395584636161280509304283020206485812890625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (90613834276249969812310732838778270212269 : Int) * 646310911967885567257569453734794615604329 + (-148045966689447052071177258402765305948916 : Int) * 395584636161280509304283020206485812890625 = 1 := rfl
  have hBridge4 : q11EdgeS002G023082P07LogArgument.num = (646310911967885567257569453734794615604329 : Int) ∧ q11EdgeS002G023082P07LogArgument.den = (395584636161280509304283020206485812890625 : Nat) := N3.canonical hInt2 (90613834276249969812310732838778270212269) (-148045966689447052071177258402765305948916) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 646310911967885567257569453734794615604329 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (646310911967885567257569453734794615604329 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 646310911967885567257569453734794615604329 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 395584636161280509304283020206485812890625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (395584636161280509304283020206485812890625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 395584636161280509304283020206485812890625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (395584636161280509304283020206485812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (395584636161280509304283020206485812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (646310911967885567257569453734794615604329 : Int) * 1 * (395584636161280509304283020206485812890625 : Int) = (646310911967885567257569453734794615604329 : Int) * 395584636161280509304283020206485812890625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G023082P07LogArgument / pow2z (0 : Int)) = N3.frac (646310911967885567257569453734794615604329) (395584636161280509304283020206485812890625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (395584636161280509304283020206485812890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395584636161280509304283020206485812890624 rfl
  have hInt41 : (4 : Int) * 395584636161280509304283020206485812890625 < (646310911967885567257569453734794615604329 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 356594191258534664555576280378440595250486 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G023082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G023082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G023082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 646310911967885567257569453734794615604329 : Int) - (Nat.log2 395584636161280509304283020206485812890625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G023082P07LogArgument (0) he hBridge42
theorem q11EdgeS002G023082P07LogDown_exact : rdn (q11EdgeS002G023082P07LogArgument / pow2z q11EdgeS002G023082P07LogK) = q11EdgeS002G023082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G023082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G023082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G023082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P07LogArgument = N3.frac (646310911967885567257569453734794615604329) (395584636161280509304283020206485812890625) := rfl
  have hInt10 : (395584636161280509304283020206485812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (791169272322561018608566040412971625781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (646310911967885567257569453734794615604329 : Int) * 1 * (791169272322561018608566040412971625781250 : Int) = (646310911967885567257569453734794615604329 : Int) * 395584636161280509304283020206485812890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P07LogArgument / pow2z q11EdgeS002G023082P07LogK) = N3.frac (646310911967885567257569453734794615604329) (791169272322561018608566040412971625781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (791169272322561018608566040412971625781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (898197626888 : Int) * 791169272322561018608566040412971625781250 ≤ (646310911967885567257569453734794615604329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 370772515477293045761332643358039735992304 rfl
  have hInt18 : (646310911967885567257569453734794615604329 : Int) * 1099511627776 < ((898197626888 : Int)+1) * 791169272322561018608566040412971625781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 420396756845267972847233397054931889788945 rfl
  have hBridge19 : (rdn (q11EdgeS002G023082P07LogArgument / pow2z q11EdgeS002G023082P07LogK)) = N3.frac (898197626888) 1099511627776 := root129_rdn_cert (898197626888 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G023082P07LogDown = N3.frac (112274703361) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (898197626888 : Int) * 137438953472 = (112274703361 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G023082P07LogArgument / pow2z q11EdgeS002G023082P07LogK)) = q11EdgeS002G023082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G023082P07LogUp_exact : rup (q11EdgeS002G023082P07LogArgument / pow2z q11EdgeS002G023082P07LogK) = q11EdgeS002G023082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G023082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G023082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G023082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P07LogArgument = N3.frac (646310911967885567257569453734794615604329) (395584636161280509304283020206485812890625) := rfl
  have hInt10 : (395584636161280509304283020206485812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (791169272322561018608566040412971625781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (646310911967885567257569453734794615604329 : Int) * 1 * (791169272322561018608566040412971625781250 : Int) = (646310911967885567257569453734794615604329 : Int) * 395584636161280509304283020206485812890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P07LogArgument / pow2z q11EdgeS002G023082P07LogK) = N3.frac (646310911967885567257569453734794615604329) (791169272322561018608566040412971625781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (791169272322561018608566040412971625781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((898197626889 : Int)-1) * 791169272322561018608566040412971625781250 < (646310911967885567257569453734794615604329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 370772515477293045761332643358039735992303 rfl
  have hInt18 : (646310911967885567257569453734794615604329 : Int) * 1099511627776 ≤ (898197626889 : Int) * 791169272322561018608566040412971625781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 420396756845267972847233397054931889788946 rfl
  have hBridge19 : (rup (q11EdgeS002G023082P07LogArgument / pow2z q11EdgeS002G023082P07LogK)) = N3.frac (898197626889) 1099511627776 := root129_rup_cert (898197626889 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G023082P07LogUp = N3.frac (898197626889) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (898197626889 : Int) * 1099511627776 = (898197626889 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G023082P07LogArgument / pow2z q11EdgeS002G023082P07LogK)) = q11EdgeS002G023082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G023082P07LogY_exact : logCoordinate q11EdgeS002G023082P07LogDown = q11EdgeS002G023082P07LogY := by
  have hBridge1 : q11EdgeS002G023082P07LogDown = N3.frac (112274703361) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((112274703361 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-25164250111 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS002G023082P07LogDown - (1 : Rat)) = N3.frac (-25164250111) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((112274703361 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (249713656833 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS002G023082P07LogDown + (1 : Rat)) = N3.frac (249713656833) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (249713656833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (249713656833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-25164250111 : Int) * 137438953472 * (249713656833 : Int) = (-25164250111 : Int) * 137438953472 * (249713656833 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G023082P07LogDown - (1 : Rat)) / (q11EdgeS002G023082P07LogDown + (1 : Rat))) = N3.frac (-25164250111) (249713656833) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G023082P07LogDown = ((q11EdgeS002G023082P07LogDown - (1 : Rat)) / (q11EdgeS002G023082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G023082P07LogDown = N3.frac (-25164250111) (249713656833) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G023082P07LogY = N3.frac (-25164250111) (249713656833) := rfl
  have hInt23 : (249713656833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (249713656833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-25164250111 : Int) * 249713656833 = (-25164250111 : Int) * 249713656833 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G023082P07LogDown = q11EdgeS002G023082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G023082P07LogH0 : Rat := ((525565741956987066020114951265090133961388094142684900327248862231479337470372725780286748072822810432480534698076 : Rat) / 523781844194637994955400324957595854033717705888725823792537614636799704310487207046674625781866112257862086315805)
def q11EdgeS002G023082P07LogH1 : Rat := ((2817098125451026512617222668649224581575319580612482997161637712386174246647307506231365951 : Rat) / 8399740153254967780599237539534423849243949143409532969000882548909972051437544009308137245)
def q11EdgeS002G023082P07LogH2 : Rat := ((27137823013939360038722878515109965148827241962697566648494445768416 : Rat) / 134704238843347969612791362580451007751881280582001595425722159890205)
def q11EdgeS002G023082P07LogH3 : Rat := ((435483494788747505017022000606043813958378525 : Rat) / 3024298881134797354682576922528205669309469583)
def q11EdgeS002G023082P07LogH4 : Rat := ((776234758530687805948 : Rat) / 6928545600989920843321)
def q11EdgeS002G023082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G023082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G023082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G023082P07LogP1 : Rat := ((633239483648963512321 : Rat) / 62356910408909287589889)
def q11EdgeS002G023082P07LogP2 : Rat := ((400992243652005927477181980410008718807041 : Rat) / 3888384275744739456020456043250550146255032321)
def q11EdgeS002G023082P07LogP3 : Rat := ((253924121317435600282470194324453269713032893419053576425052161 : Rat) / 242467629918026345303024452644811813953386305047602871766299887802369)
def q11EdgeS002G023082P07LogP4 : Rat := ((160794779469069688041852796752963199805533101561678147347335274140151216218191175681 : Rat) / 15119532275858942005078627571161962928639108458137159344201588588037949692587579216754647041)
def q11EdgeS002G023082P07LogP5 : Rat := ((101821603124442648593722231711907059192141424082561228397919871141651494345798531770415856986390119065601 : Rat) / 942807319550348390919720584923672537260691870599706482826567706346239467758876972684014326407359002064151755368449)
def q11EdgeS002G023082P07LogP6 : Rat := ((64477459386831752652432551931764161949703846779370968960521407343816379432116767367624899280237597982090578287824811570769921 : Rat) / 58790551558064984453091621794048485867041552265508258441827335231618686236835546708148264008249261678023093313046808048721317708402012161)
theorem q11EdgeS002G023082P07LogH6_exact : hsum (q11EdgeS002G023082P07LogY ^ 2) 6 0 = q11EdgeS002G023082P07LogH6 := by
  have hBridge1 : q11EdgeS002G023082P07LogY = N3.frac (-25164250111) (249713656833) := rfl
  have hInt2 : (249713656833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (249713656833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62356910408909287589889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25164250111 : Int) * (-25164250111 : Int) * (62356910408909287589889 : Int) = (633239483648963512321 : Int) * 249713656833 * 249713656833 := rfl
  have hBridge6 : (q11EdgeS002G023082P07LogY * q11EdgeS002G023082P07LogY) = N3.frac (633239483648963512321) (62356910408909287589889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P07LogY ^ 2) = (q11EdgeS002G023082P07LogY * q11EdgeS002G023082P07LogY) := pow_two q11EdgeS002G023082P07LogY
  have hBridge8 : (q11EdgeS002G023082P07LogY ^ 2) = N3.frac (633239483648963512321) (62356910408909287589889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G023082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G023082P07LogH5_exact : hsum (q11EdgeS002G023082P07LogY ^ 2) 5 1 = q11EdgeS002G023082P07LogH5 := by
  have hBridge1 : q11EdgeS002G023082P07LogY = N3.frac (-25164250111) (249713656833) := rfl
  have hInt2 : (249713656833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (249713656833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62356910408909287589889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25164250111 : Int) * (-25164250111 : Int) * (62356910408909287589889 : Int) = (633239483648963512321 : Int) * 249713656833 * 249713656833 := rfl
  have hBridge6 : (q11EdgeS002G023082P07LogY * q11EdgeS002G023082P07LogY) = N3.frac (633239483648963512321) (62356910408909287589889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P07LogY ^ 2) = (q11EdgeS002G023082P07LogY * q11EdgeS002G023082P07LogY) := pow_two q11EdgeS002G023082P07LogY
  have hBridge8 : (q11EdgeS002G023082P07LogY ^ 2) = N3.frac (633239483648963512321) (62356910408909287589889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (62356910408909287589889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (633239483648963512321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 62356910408909287589889 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G023082P07LogY ^ 2) * q11EdgeS002G023082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G023082P07LogY ^ 2) * q11EdgeS002G023082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G023082P07LogY ^ 2) * q11EdgeS002G023082P07LogH6)) = q11EdgeS002G023082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082P07LogY ^ 2) 5 0 q11EdgeS002G023082P07LogH6 q11EdgeS002G023082P07LogH5 q11EdgeS002G023082P07LogH6_exact hBridge32
theorem q11EdgeS002G023082P07LogH4_exact : hsum (q11EdgeS002G023082P07LogY ^ 2) 4 2 = q11EdgeS002G023082P07LogH4 := by
  have hBridge1 : q11EdgeS002G023082P07LogY = N3.frac (-25164250111) (249713656833) := rfl
  have hInt2 : (249713656833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (249713656833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62356910408909287589889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25164250111 : Int) * (-25164250111 : Int) * (62356910408909287589889 : Int) = (633239483648963512321 : Int) * 249713656833 * 249713656833 := rfl
  have hBridge6 : (q11EdgeS002G023082P07LogY * q11EdgeS002G023082P07LogY) = N3.frac (633239483648963512321) (62356910408909287589889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P07LogY ^ 2) = (q11EdgeS002G023082P07LogY * q11EdgeS002G023082P07LogY) := pow_two q11EdgeS002G023082P07LogY
  have hBridge8 : (q11EdgeS002G023082P07LogY ^ 2) = N3.frac (633239483648963512321) (62356910408909287589889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P07LogH4 = N3.frac (776234758530687805948) (6928545600989920843321) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (62356910408909287589889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62356910408909287589889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (633239483648963512321 : Int) * (1 : Int) * (62356910408909287589889 : Int) = (57567225786269410211 : Int) * 62356910408909287589889 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G023082P07LogY ^ 2) * q11EdgeS002G023082P07LogH5) = N3.frac (57567225786269410211) (62356910408909287589889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62356910408909287589889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6928545600989920843321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62356910408909287589889 + (57567225786269410211 : Int) * 9) * (6928545600989920843321 : Int) = (776234758530687805948 : Int) * 9 * 62356910408909287589889 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G023082P07LogY ^ 2) * q11EdgeS002G023082P07LogH5)) = N3.frac (776234758530687805948) (6928545600989920843321) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6928545600989920843321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6928545600989920843321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (776234758530687805948 : Int) * 6928545600989920843321 = (776234758530687805948 : Int) * 6928545600989920843321 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G023082P07LogY ^ 2) * q11EdgeS002G023082P07LogH5)) = q11EdgeS002G023082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082P07LogY ^ 2) 4 1 q11EdgeS002G023082P07LogH5 q11EdgeS002G023082P07LogH4 q11EdgeS002G023082P07LogH5_exact hBridge32
theorem q11EdgeS002G023082P07LogH3_exact : hsum (q11EdgeS002G023082P07LogY ^ 2) 3 3 = q11EdgeS002G023082P07LogH3 := by
  have hBridge1 : q11EdgeS002G023082P07LogY = N3.frac (-25164250111) (249713656833) := rfl
  have hInt2 : (249713656833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (249713656833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62356910408909287589889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25164250111 : Int) * (-25164250111 : Int) * (62356910408909287589889 : Int) = (633239483648963512321 : Int) * 249713656833 * 249713656833 := rfl
  have hBridge6 : (q11EdgeS002G023082P07LogY * q11EdgeS002G023082P07LogY) = N3.frac (633239483648963512321) (62356910408909287589889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P07LogY ^ 2) = (q11EdgeS002G023082P07LogY * q11EdgeS002G023082P07LogY) := pow_two q11EdgeS002G023082P07LogY
  have hBridge8 : (q11EdgeS002G023082P07LogY ^ 2) = N3.frac (633239483648963512321) (62356910408909287589889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P07LogH3 = N3.frac (435483494788747505017022000606043813958378525) (3024298881134797354682576922528205669309469583) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082P07LogH4 = N3.frac (776234758530687805948) (6928545600989920843321) := rfl
  have hInt19 : (62356910408909287589889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6928545600989920843321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (432042697304971050668939560361172238472781369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (633239483648963512321 : Int) * (776234758530687805948 : Int) * (432042697304971050668939560361172238472781369 : Int) = (491542497682350621154634320695939355085308 : Int) * 62356910408909287589889 * 6928545600989920843321 := rfl
  have hBridge23 : ((q11EdgeS002G023082P07LogY ^ 2) * q11EdgeS002G023082P07LogH4) = N3.frac (491542497682350621154634320695939355085308) (432042697304971050668939560361172238472781369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (432042697304971050668939560361172238472781369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3024298881134797354682576922528205669309469583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 432042697304971050668939560361172238472781369 + (491542497682350621154634320695939355085308 : Int) * 7) * (3024298881134797354682576922528205669309469583 : Int) = (435483494788747505017022000606043813958378525 : Int) * 7 * 432042697304971050668939560361172238472781369 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G023082P07LogY ^ 2) * q11EdgeS002G023082P07LogH4)) = N3.frac (435483494788747505017022000606043813958378525) (3024298881134797354682576922528205669309469583) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3024298881134797354682576922528205669309469583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3024298881134797354682576922528205669309469583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (435483494788747505017022000606043813958378525 : Int) * 3024298881134797354682576922528205669309469583 = (435483494788747505017022000606043813958378525 : Int) * 3024298881134797354682576922528205669309469583 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G023082P07LogY ^ 2) * q11EdgeS002G023082P07LogH4)) = q11EdgeS002G023082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082P07LogY ^ 2) 3 2 q11EdgeS002G023082P07LogH4 q11EdgeS002G023082P07LogH3 q11EdgeS002G023082P07LogH4_exact hBridge32
theorem q11EdgeS002G023082P07LogH2_exact : hsum (q11EdgeS002G023082P07LogY ^ 2) 2 4 = q11EdgeS002G023082P07LogH2 := by
  have hBridge1 : q11EdgeS002G023082P07LogY = N3.frac (-25164250111) (249713656833) := rfl
  have hInt2 : (249713656833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (249713656833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62356910408909287589889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25164250111 : Int) * (-25164250111 : Int) * (62356910408909287589889 : Int) = (633239483648963512321 : Int) * 249713656833 * 249713656833 := rfl
  have hBridge6 : (q11EdgeS002G023082P07LogY * q11EdgeS002G023082P07LogY) = N3.frac (633239483648963512321) (62356910408909287589889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P07LogY ^ 2) = (q11EdgeS002G023082P07LogY * q11EdgeS002G023082P07LogY) := pow_two q11EdgeS002G023082P07LogY
  have hBridge8 : (q11EdgeS002G023082P07LogY ^ 2) = N3.frac (633239483648963512321) (62356910408909287589889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P07LogH2 = N3.frac (27137823013939360038722878515109965148827241962697566648494445768416) (134704238843347969612791362580451007751881280582001595425722159890205) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082P07LogH3 = N3.frac (435483494788747505017022000606043813958378525) (3024298881134797354682576922528205669309469583) := rfl
  have hInt19 : (62356910408909287589889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3024298881134797354682576922528205669309469583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26940847768669593922558272516090201550376256116400319085144431978041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (633239483648963512321 : Int) * (435483494788747505017022000606043813958378525 : Int) * (26940847768669593922558272516090201550376256116400319085144431978041 : Int) = (39395049053953223232921199803952719690197169259449512670002758075 : Int) * 62356910408909287589889 * 3024298881134797354682576922528205669309469583 := rfl
  have hBridge23 : ((q11EdgeS002G023082P07LogY ^ 2) * q11EdgeS002G023082P07LogH3) = N3.frac (39395049053953223232921199803952719690197169259449512670002758075) (26940847768669593922558272516090201550376256116400319085144431978041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26940847768669593922558272516090201550376256116400319085144431978041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (134704238843347969612791362580451007751881280582001595425722159890205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26940847768669593922558272516090201550376256116400319085144431978041 + (39395049053953223232921199803952719690197169259449512670002758075 : Int) * 5) * (134704238843347969612791362580451007751881280582001595425722159890205 : Int) = (27137823013939360038722878515109965148827241962697566648494445768416 : Int) * 5 * 26940847768669593922558272516090201550376256116400319085144431978041 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G023082P07LogY ^ 2) * q11EdgeS002G023082P07LogH3)) = N3.frac (27137823013939360038722878515109965148827241962697566648494445768416) (134704238843347969612791362580451007751881280582001595425722159890205) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (134704238843347969612791362580451007751881280582001595425722159890205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (134704238843347969612791362580451007751881280582001595425722159890205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27137823013939360038722878515109965148827241962697566648494445768416 : Int) * 134704238843347969612791362580451007751881280582001595425722159890205 = (27137823013939360038722878515109965148827241962697566648494445768416 : Int) * 134704238843347969612791362580451007751881280582001595425722159890205 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G023082P07LogY ^ 2) * q11EdgeS002G023082P07LogH3)) = q11EdgeS002G023082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082P07LogY ^ 2) 2 3 q11EdgeS002G023082P07LogH3 q11EdgeS002G023082P07LogH2 q11EdgeS002G023082P07LogH3_exact hBridge32
theorem q11EdgeS002G023082P07LogH1_exact : hsum (q11EdgeS002G023082P07LogY ^ 2) 1 5 = q11EdgeS002G023082P07LogH1 := by
  have hBridge1 : q11EdgeS002G023082P07LogY = N3.frac (-25164250111) (249713656833) := rfl
  have hInt2 : (249713656833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (249713656833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62356910408909287589889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25164250111 : Int) * (-25164250111 : Int) * (62356910408909287589889 : Int) = (633239483648963512321 : Int) * 249713656833 * 249713656833 := rfl
  have hBridge6 : (q11EdgeS002G023082P07LogY * q11EdgeS002G023082P07LogY) = N3.frac (633239483648963512321) (62356910408909287589889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P07LogY ^ 2) = (q11EdgeS002G023082P07LogY * q11EdgeS002G023082P07LogY) := pow_two q11EdgeS002G023082P07LogY
  have hBridge8 : (q11EdgeS002G023082P07LogY ^ 2) = N3.frac (633239483648963512321) (62356910408909287589889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P07LogH1 = N3.frac (2817098125451026512617222668649224581575319580612482997161637712386174246647307506231365951) (8399740153254967780599237539534423849243949143409532969000882548909972051437544009308137245) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082P07LogH2 = N3.frac (27137823013939360038722878515109965148827241962697566648494445768416) (134704238843347969612791362580451007751881280582001595425722159890205) := rfl
  have hInt19 : (62356910408909287589889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (134704238843347969612791362580451007751881280582001595425722159890205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8399740153254967780599237539534423849243949143409532969000882548909972051437544009308137245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (633239483648963512321 : Int) * (27137823013939360038722878515109965148827241962697566648494445768416 : Int) * (8399740153254967780599237539534423849243949143409532969000882548909972051437544009308137245 : Int) = (17184741032703919084143488804416631827336532809305340828010196082850229501459503128653536 : Int) * 62356910408909287589889 * 134704238843347969612791362580451007751881280582001595425722159890205 := rfl
  have hBridge23 : ((q11EdgeS002G023082P07LogY ^ 2) * q11EdgeS002G023082P07LogH2) = N3.frac (17184741032703919084143488804416631827336532809305340828010196082850229501459503128653536) (8399740153254967780599237539534423849243949143409532969000882548909972051437544009308137245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8399740153254967780599237539534423849243949143409532969000882548909972051437544009308137245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8399740153254967780599237539534423849243949143409532969000882548909972051437544009308137245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8399740153254967780599237539534423849243949143409532969000882548909972051437544009308137245 + (17184741032703919084143488804416631827336532809305340828010196082850229501459503128653536 : Int) * 3) * (8399740153254967780599237539534423849243949143409532969000882548909972051437544009308137245 : Int) = (2817098125451026512617222668649224581575319580612482997161637712386174246647307506231365951 : Int) * 3 * 8399740153254967780599237539534423849243949143409532969000882548909972051437544009308137245 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G023082P07LogY ^ 2) * q11EdgeS002G023082P07LogH2)) = N3.frac (2817098125451026512617222668649224581575319580612482997161637712386174246647307506231365951) (8399740153254967780599237539534423849243949143409532969000882548909972051437544009308137245) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8399740153254967780599237539534423849243949143409532969000882548909972051437544009308137245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8399740153254967780599237539534423849243949143409532969000882548909972051437544009308137245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2817098125451026512617222668649224581575319580612482997161637712386174246647307506231365951 : Int) * 8399740153254967780599237539534423849243949143409532969000882548909972051437544009308137245 = (2817098125451026512617222668649224581575319580612482997161637712386174246647307506231365951 : Int) * 8399740153254967780599237539534423849243949143409532969000882548909972051437544009308137245 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G023082P07LogY ^ 2) * q11EdgeS002G023082P07LogH2)) = q11EdgeS002G023082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082P07LogY ^ 2) 1 4 q11EdgeS002G023082P07LogH2 q11EdgeS002G023082P07LogH1 q11EdgeS002G023082P07LogH2_exact hBridge32
theorem q11EdgeS002G023082P07LogH0_exact : hsum (q11EdgeS002G023082P07LogY ^ 2) 0 6 = q11EdgeS002G023082P07LogH0 := by
  have hBridge1 : q11EdgeS002G023082P07LogY = N3.frac (-25164250111) (249713656833) := rfl
  have hInt2 : (249713656833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (249713656833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62356910408909287589889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25164250111 : Int) * (-25164250111 : Int) * (62356910408909287589889 : Int) = (633239483648963512321 : Int) * 249713656833 * 249713656833 := rfl
  have hBridge6 : (q11EdgeS002G023082P07LogY * q11EdgeS002G023082P07LogY) = N3.frac (633239483648963512321) (62356910408909287589889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P07LogY ^ 2) = (q11EdgeS002G023082P07LogY * q11EdgeS002G023082P07LogY) := pow_two q11EdgeS002G023082P07LogY
  have hBridge8 : (q11EdgeS002G023082P07LogY ^ 2) = N3.frac (633239483648963512321) (62356910408909287589889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P07LogH0 = N3.frac (525565741956987066020114951265090133961388094142684900327248862231479337470372725780286748072822810432480534698076) (523781844194637994955400324957595854033717705888725823792537614636799704310487207046674625781866112257862086315805) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082P07LogH1 = N3.frac (2817098125451026512617222668649224581575319580612482997161637712386174246647307506231365951) (8399740153254967780599237539534423849243949143409532969000882548909972051437544009308137245) := rfl
  have hInt19 : (62356910408909287589889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8399740153254967780599237539534423849243949143409532969000882548909972051437544009308137245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (523781844194637994955400324957595854033717705888725823792537614636799704310487207046674625781866112257862086315805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (633239483648963512321 : Int) * (2817098125451026512617222668649224581575319580612482997161637712386174246647307506231365951 : Int) * (523781844194637994955400324957595854033717705888725823792537614636799704310487207046674625781866112257862086315805 : Int) = (1783897762349071064714626307494279927670388253959076534711247594679633159885518733612122290956698174618448382271 : Int) * 62356910408909287589889 * 8399740153254967780599237539534423849243949143409532969000882548909972051437544009308137245 := rfl
  have hBridge23 : ((q11EdgeS002G023082P07LogY ^ 2) * q11EdgeS002G023082P07LogH1) = N3.frac (1783897762349071064714626307494279927670388253959076534711247594679633159885518733612122290956698174618448382271) (523781844194637994955400324957595854033717705888725823792537614636799704310487207046674625781866112257862086315805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (523781844194637994955400324957595854033717705888725823792537614636799704310487207046674625781866112257862086315805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (523781844194637994955400324957595854033717705888725823792537614636799704310487207046674625781866112257862086315805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 523781844194637994955400324957595854033717705888725823792537614636799704310487207046674625781866112257862086315805 + (1783897762349071064714626307494279927670388253959076534711247594679633159885518733612122290956698174618448382271 : Int) * 1) * (523781844194637994955400324957595854033717705888725823792537614636799704310487207046674625781866112257862086315805 : Int) = (525565741956987066020114951265090133961388094142684900327248862231479337470372725780286748072822810432480534698076 : Int) * 1 * 523781844194637994955400324957595854033717705888725823792537614636799704310487207046674625781866112257862086315805 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G023082P07LogY ^ 2) * q11EdgeS002G023082P07LogH1)) = N3.frac (525565741956987066020114951265090133961388094142684900327248862231479337470372725780286748072822810432480534698076) (523781844194637994955400324957595854033717705888725823792537614636799704310487207046674625781866112257862086315805) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (523781844194637994955400324957595854033717705888725823792537614636799704310487207046674625781866112257862086315805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (523781844194637994955400324957595854033717705888725823792537614636799704310487207046674625781866112257862086315805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (525565741956987066020114951265090133961388094142684900327248862231479337470372725780286748072822810432480534698076 : Int) * 523781844194637994955400324957595854033717705888725823792537614636799704310487207046674625781866112257862086315805 = (525565741956987066020114951265090133961388094142684900327248862231479337470372725780286748072822810432480534698076 : Int) * 523781844194637994955400324957595854033717705888725823792537614636799704310487207046674625781866112257862086315805 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G023082P07LogY ^ 2) * q11EdgeS002G023082P07LogH1)) = q11EdgeS002G023082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082P07LogY ^ 2) 0 5 q11EdgeS002G023082P07LogH1 q11EdgeS002G023082P07LogH0 q11EdgeS002G023082P07LogH1_exact hBridge32
theorem q11EdgeS002G023082P07LogP0_exact : (q11EdgeS002G023082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G023082P07LogP0 := by
  have hBridge1 : q11EdgeS002G023082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G023082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G023082P07LogP1_exact : (q11EdgeS002G023082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G023082P07LogP1 := by
  have hBridge1 : q11EdgeS002G023082P07LogP1 = N3.frac (633239483648963512321) (62356910408909287589889) := rfl
  have hBridge2 : q11EdgeS002G023082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G023082P07LogY = N3.frac (-25164250111) (249713656833) := rfl
  have hInt4 : (249713656833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (249713656833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (62356910408909287589889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25164250111 : Int) * (-25164250111 : Int) * (62356910408909287589889 : Int) = (633239483648963512321 : Int) * 249713656833 * 249713656833 := rfl
  have hBridge8 : (q11EdgeS002G023082P07LogY * q11EdgeS002G023082P07LogY) = N3.frac (633239483648963512321) (62356910408909287589889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P07LogY ^ 2) = (q11EdgeS002G023082P07LogY * q11EdgeS002G023082P07LogY) := pow_two q11EdgeS002G023082P07LogY
  have hBridge10 : (q11EdgeS002G023082P07LogY ^ 2) = N3.frac (633239483648963512321) (62356910408909287589889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62356910408909287589889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (62356910408909287589889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (633239483648963512321 : Int) * (62356910408909287589889 : Int) = (633239483648963512321 : Int) * 1 * 62356910408909287589889 := rfl
  have hBridge15 : (q11EdgeS002G023082P07LogP0 * (q11EdgeS002G023082P07LogY ^ 2)) = N3.frac (633239483648963512321) (62356910408909287589889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (62356910408909287589889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (62356910408909287589889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (633239483648963512321 : Int) * 62356910408909287589889 = (633239483648963512321 : Int) * 62356910408909287589889 := rfl
  have hBridge19 : (q11EdgeS002G023082P07LogP0 * (q11EdgeS002G023082P07LogY ^ 2)) = q11EdgeS002G023082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P07LogY ^ 2) 0 q11EdgeS002G023082P07LogP0 q11EdgeS002G023082P07LogP1 q11EdgeS002G023082P07LogP0_exact hBridge19
theorem q11EdgeS002G023082P07LogP2_exact : (q11EdgeS002G023082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G023082P07LogP2 := by
  have hBridge1 : q11EdgeS002G023082P07LogP2 = N3.frac (400992243652005927477181980410008718807041) (3888384275744739456020456043250550146255032321) := rfl
  have hBridge2 : q11EdgeS002G023082P07LogP1 = N3.frac (633239483648963512321) (62356910408909287589889) := rfl
  have hBridge3 : q11EdgeS002G023082P07LogY = N3.frac (-25164250111) (249713656833) := rfl
  have hInt4 : (249713656833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (249713656833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (62356910408909287589889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25164250111 : Int) * (-25164250111 : Int) * (62356910408909287589889 : Int) = (633239483648963512321 : Int) * 249713656833 * 249713656833 := rfl
  have hBridge8 : (q11EdgeS002G023082P07LogY * q11EdgeS002G023082P07LogY) = N3.frac (633239483648963512321) (62356910408909287589889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P07LogY ^ 2) = (q11EdgeS002G023082P07LogY * q11EdgeS002G023082P07LogY) := pow_two q11EdgeS002G023082P07LogY
  have hBridge10 : (q11EdgeS002G023082P07LogY ^ 2) = N3.frac (633239483648963512321) (62356910408909287589889) := hBridge9.trans hBridge8
  have hInt11 : (62356910408909287589889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62356910408909287589889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3888384275744739456020456043250550146255032321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (633239483648963512321 : Int) * (633239483648963512321 : Int) * (3888384275744739456020456043250550146255032321 : Int) = (400992243652005927477181980410008718807041 : Int) * 62356910408909287589889 * 62356910408909287589889 := rfl
  have hBridge15 : (q11EdgeS002G023082P07LogP1 * (q11EdgeS002G023082P07LogY ^ 2)) = N3.frac (400992243652005927477181980410008718807041) (3888384275744739456020456043250550146255032321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3888384275744739456020456043250550146255032321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3888384275744739456020456043250550146255032321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (400992243652005927477181980410008718807041 : Int) * 3888384275744739456020456043250550146255032321 = (400992243652005927477181980410008718807041 : Int) * 3888384275744739456020456043250550146255032321 := rfl
  have hBridge19 : (q11EdgeS002G023082P07LogP1 * (q11EdgeS002G023082P07LogY ^ 2)) = q11EdgeS002G023082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P07LogY ^ 2) 1 q11EdgeS002G023082P07LogP1 q11EdgeS002G023082P07LogP2 q11EdgeS002G023082P07LogP1_exact hBridge19
theorem q11EdgeS002G023082P07LogP3_exact : (q11EdgeS002G023082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G023082P07LogP3 := by
  have hBridge1 : q11EdgeS002G023082P07LogP3 = N3.frac (253924121317435600282470194324453269713032893419053576425052161) (242467629918026345303024452644811813953386305047602871766299887802369) := rfl
  have hBridge2 : q11EdgeS002G023082P07LogP2 = N3.frac (400992243652005927477181980410008718807041) (3888384275744739456020456043250550146255032321) := rfl
  have hBridge3 : q11EdgeS002G023082P07LogY = N3.frac (-25164250111) (249713656833) := rfl
  have hInt4 : (249713656833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (249713656833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (62356910408909287589889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25164250111 : Int) * (-25164250111 : Int) * (62356910408909287589889 : Int) = (633239483648963512321 : Int) * 249713656833 * 249713656833 := rfl
  have hBridge8 : (q11EdgeS002G023082P07LogY * q11EdgeS002G023082P07LogY) = N3.frac (633239483648963512321) (62356910408909287589889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P07LogY ^ 2) = (q11EdgeS002G023082P07LogY * q11EdgeS002G023082P07LogY) := pow_two q11EdgeS002G023082P07LogY
  have hBridge10 : (q11EdgeS002G023082P07LogY ^ 2) = N3.frac (633239483648963512321) (62356910408909287589889) := hBridge9.trans hBridge8
  have hInt11 : (3888384275744739456020456043250550146255032321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62356910408909287589889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (242467629918026345303024452644811813953386305047602871766299887802369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (400992243652005927477181980410008718807041 : Int) * (633239483648963512321 : Int) * (242467629918026345303024452644811813953386305047602871766299887802369 : Int) = (253924121317435600282470194324453269713032893419053576425052161 : Int) * 3888384275744739456020456043250550146255032321 * 62356910408909287589889 := rfl
  have hBridge15 : (q11EdgeS002G023082P07LogP2 * (q11EdgeS002G023082P07LogY ^ 2)) = N3.frac (253924121317435600282470194324453269713032893419053576425052161) (242467629918026345303024452644811813953386305047602871766299887802369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (242467629918026345303024452644811813953386305047602871766299887802369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (242467629918026345303024452644811813953386305047602871766299887802369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (253924121317435600282470194324453269713032893419053576425052161 : Int) * 242467629918026345303024452644811813953386305047602871766299887802369 = (253924121317435600282470194324453269713032893419053576425052161 : Int) * 242467629918026345303024452644811813953386305047602871766299887802369 := rfl
  have hBridge19 : (q11EdgeS002G023082P07LogP2 * (q11EdgeS002G023082P07LogY ^ 2)) = q11EdgeS002G023082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P07LogY ^ 2) 2 q11EdgeS002G023082P07LogP2 q11EdgeS002G023082P07LogP3 q11EdgeS002G023082P07LogP2_exact hBridge19
theorem q11EdgeS002G023082P07LogP4_exact : (q11EdgeS002G023082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G023082P07LogP4 := by
  have hBridge1 : q11EdgeS002G023082P07LogP4 = N3.frac (160794779469069688041852796752963199805533101561678147347335274140151216218191175681) (15119532275858942005078627571161962928639108458137159344201588588037949692587579216754647041) := rfl
  have hBridge2 : q11EdgeS002G023082P07LogP3 = N3.frac (253924121317435600282470194324453269713032893419053576425052161) (242467629918026345303024452644811813953386305047602871766299887802369) := rfl
  have hBridge3 : q11EdgeS002G023082P07LogY = N3.frac (-25164250111) (249713656833) := rfl
  have hInt4 : (249713656833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (249713656833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (62356910408909287589889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25164250111 : Int) * (-25164250111 : Int) * (62356910408909287589889 : Int) = (633239483648963512321 : Int) * 249713656833 * 249713656833 := rfl
  have hBridge8 : (q11EdgeS002G023082P07LogY * q11EdgeS002G023082P07LogY) = N3.frac (633239483648963512321) (62356910408909287589889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P07LogY ^ 2) = (q11EdgeS002G023082P07LogY * q11EdgeS002G023082P07LogY) := pow_two q11EdgeS002G023082P07LogY
  have hBridge10 : (q11EdgeS002G023082P07LogY ^ 2) = N3.frac (633239483648963512321) (62356910408909287589889) := hBridge9.trans hBridge8
  have hInt11 : (242467629918026345303024452644811813953386305047602871766299887802369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62356910408909287589889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15119532275858942005078627571161962928639108458137159344201588588037949692587579216754647041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (253924121317435600282470194324453269713032893419053576425052161 : Int) * (633239483648963512321 : Int) * (15119532275858942005078627571161962928639108458137159344201588588037949692587579216754647041 : Int) = (160794779469069688041852796752963199805533101561678147347335274140151216218191175681 : Int) * 242467629918026345303024452644811813953386305047602871766299887802369 * 62356910408909287589889 := rfl
  have hBridge15 : (q11EdgeS002G023082P07LogP3 * (q11EdgeS002G023082P07LogY ^ 2)) = N3.frac (160794779469069688041852796752963199805533101561678147347335274140151216218191175681) (15119532275858942005078627571161962928639108458137159344201588588037949692587579216754647041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15119532275858942005078627571161962928639108458137159344201588588037949692587579216754647041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15119532275858942005078627571161962928639108458137159344201588588037949692587579216754647041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (160794779469069688041852796752963199805533101561678147347335274140151216218191175681 : Int) * 15119532275858942005078627571161962928639108458137159344201588588037949692587579216754647041 = (160794779469069688041852796752963199805533101561678147347335274140151216218191175681 : Int) * 15119532275858942005078627571161962928639108458137159344201588588037949692587579216754647041 := rfl
  have hBridge19 : (q11EdgeS002G023082P07LogP3 * (q11EdgeS002G023082P07LogY ^ 2)) = q11EdgeS002G023082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P07LogY ^ 2) 3 q11EdgeS002G023082P07LogP3 q11EdgeS002G023082P07LogP4 q11EdgeS002G023082P07LogP3_exact hBridge19
theorem q11EdgeS002G023082P07LogP5_exact : (q11EdgeS002G023082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G023082P07LogP5 := by
  have hBridge1 : q11EdgeS002G023082P07LogP5 = N3.frac (101821603124442648593722231711907059192141424082561228397919871141651494345798531770415856986390119065601) (942807319550348390919720584923672537260691870599706482826567706346239467758876972684014326407359002064151755368449) := rfl
  have hBridge2 : q11EdgeS002G023082P07LogP4 = N3.frac (160794779469069688041852796752963199805533101561678147347335274140151216218191175681) (15119532275858942005078627571161962928639108458137159344201588588037949692587579216754647041) := rfl
  have hBridge3 : q11EdgeS002G023082P07LogY = N3.frac (-25164250111) (249713656833) := rfl
  have hInt4 : (249713656833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (249713656833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (62356910408909287589889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25164250111 : Int) * (-25164250111 : Int) * (62356910408909287589889 : Int) = (633239483648963512321 : Int) * 249713656833 * 249713656833 := rfl
  have hBridge8 : (q11EdgeS002G023082P07LogY * q11EdgeS002G023082P07LogY) = N3.frac (633239483648963512321) (62356910408909287589889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P07LogY ^ 2) = (q11EdgeS002G023082P07LogY * q11EdgeS002G023082P07LogY) := pow_two q11EdgeS002G023082P07LogY
  have hBridge10 : (q11EdgeS002G023082P07LogY ^ 2) = N3.frac (633239483648963512321) (62356910408909287589889) := hBridge9.trans hBridge8
  have hInt11 : (15119532275858942005078627571161962928639108458137159344201588588037949692587579216754647041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62356910408909287589889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (942807319550348390919720584923672537260691870599706482826567706346239467758876972684014326407359002064151755368449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (160794779469069688041852796752963199805533101561678147347335274140151216218191175681 : Int) * (633239483648963512321 : Int) * (942807319550348390919720584923672537260691870599706482826567706346239467758876972684014326407359002064151755368449 : Int) = (101821603124442648593722231711907059192141424082561228397919871141651494345798531770415856986390119065601 : Int) * 15119532275858942005078627571161962928639108458137159344201588588037949692587579216754647041 * 62356910408909287589889 := rfl
  have hBridge15 : (q11EdgeS002G023082P07LogP4 * (q11EdgeS002G023082P07LogY ^ 2)) = N3.frac (101821603124442648593722231711907059192141424082561228397919871141651494345798531770415856986390119065601) (942807319550348390919720584923672537260691870599706482826567706346239467758876972684014326407359002064151755368449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (942807319550348390919720584923672537260691870599706482826567706346239467758876972684014326407359002064151755368449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (942807319550348390919720584923672537260691870599706482826567706346239467758876972684014326407359002064151755368449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (101821603124442648593722231711907059192141424082561228397919871141651494345798531770415856986390119065601 : Int) * 942807319550348390919720584923672537260691870599706482826567706346239467758876972684014326407359002064151755368449 = (101821603124442648593722231711907059192141424082561228397919871141651494345798531770415856986390119065601 : Int) * 942807319550348390919720584923672537260691870599706482826567706346239467758876972684014326407359002064151755368449 := rfl
  have hBridge19 : (q11EdgeS002G023082P07LogP4 * (q11EdgeS002G023082P07LogY ^ 2)) = q11EdgeS002G023082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P07LogY ^ 2) 4 q11EdgeS002G023082P07LogP4 q11EdgeS002G023082P07LogP5 q11EdgeS002G023082P07LogP4_exact hBridge19
theorem q11EdgeS002G023082P07LogP6_exact : (q11EdgeS002G023082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G023082P07LogP6 := by
  have hBridge1 : q11EdgeS002G023082P07LogP6 = N3.frac (64477459386831752652432551931764161949703846779370968960521407343816379432116767367624899280237597982090578287824811570769921) (58790551558064984453091621794048485867041552265508258441827335231618686236835546708148264008249261678023093313046808048721317708402012161) := rfl
  have hBridge2 : q11EdgeS002G023082P07LogP5 = N3.frac (101821603124442648593722231711907059192141424082561228397919871141651494345798531770415856986390119065601) (942807319550348390919720584923672537260691870599706482826567706346239467758876972684014326407359002064151755368449) := rfl
  have hBridge3 : q11EdgeS002G023082P07LogY = N3.frac (-25164250111) (249713656833) := rfl
  have hInt4 : (249713656833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (249713656833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (62356910408909287589889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25164250111 : Int) * (-25164250111 : Int) * (62356910408909287589889 : Int) = (633239483648963512321 : Int) * 249713656833 * 249713656833 := rfl
  have hBridge8 : (q11EdgeS002G023082P07LogY * q11EdgeS002G023082P07LogY) = N3.frac (633239483648963512321) (62356910408909287589889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P07LogY ^ 2) = (q11EdgeS002G023082P07LogY * q11EdgeS002G023082P07LogY) := pow_two q11EdgeS002G023082P07LogY
  have hBridge10 : (q11EdgeS002G023082P07LogY ^ 2) = N3.frac (633239483648963512321) (62356910408909287589889) := hBridge9.trans hBridge8
  have hInt11 : (942807319550348390919720584923672537260691870599706482826567706346239467758876972684014326407359002064151755368449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62356910408909287589889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58790551558064984453091621794048485867041552265508258441827335231618686236835546708148264008249261678023093313046808048721317708402012161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (101821603124442648593722231711907059192141424082561228397919871141651494345798531770415856986390119065601 : Int) * (633239483648963512321 : Int) * (58790551558064984453091621794048485867041552265508258441827335231618686236835546708148264008249261678023093313046808048721317708402012161 : Int) = (64477459386831752652432551931764161949703846779370968960521407343816379432116767367624899280237597982090578287824811570769921 : Int) * 942807319550348390919720584923672537260691870599706482826567706346239467758876972684014326407359002064151755368449 * 62356910408909287589889 := rfl
  have hBridge15 : (q11EdgeS002G023082P07LogP5 * (q11EdgeS002G023082P07LogY ^ 2)) = N3.frac (64477459386831752652432551931764161949703846779370968960521407343816379432116767367624899280237597982090578287824811570769921) (58790551558064984453091621794048485867041552265508258441827335231618686236835546708148264008249261678023093313046808048721317708402012161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58790551558064984453091621794048485867041552265508258441827335231618686236835546708148264008249261678023093313046808048721317708402012161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58790551558064984453091621794048485867041552265508258441827335231618686236835546708148264008249261678023093313046808048721317708402012161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (64477459386831752652432551931764161949703846779370968960521407343816379432116767367624899280237597982090578287824811570769921 : Int) * 58790551558064984453091621794048485867041552265508258441827335231618686236835546708148264008249261678023093313046808048721317708402012161 = (64477459386831752652432551931764161949703846779370968960521407343816379432116767367624899280237597982090578287824811570769921 : Int) * 58790551558064984453091621794048485867041552265508258441827335231618686236835546708148264008249261678023093313046808048721317708402012161 := rfl
  have hBridge19 : (q11EdgeS002G023082P07LogP5 * (q11EdgeS002G023082P07LogY ^ 2)) = q11EdgeS002G023082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P07LogY ^ 2) 5 q11EdgeS002G023082P07LogP5 q11EdgeS002G023082P07LogP6 q11EdgeS002G023082P07LogP5_exact hBridge19
def q11EdgeS002G023082P07LogPositive : QI := ⟨((269883877677 : Rat) / 549755813888), ((539767755357 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G023082P07LogPositive_exact : logPos q11EdgeS002G023082P07LogArgument q11EdgeS002G023082P07LogK = q11EdgeS002G023082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G023082P07LogArgument q11EdgeS002G023082P07LogK q11EdgeS002G023082P07LogDown q11EdgeS002G023082P07LogUp q11EdgeS002G023082P07LogY q11EdgeS002G023082P07LogH0 q11EdgeS002G023082P07LogP6 q11EdgeS002G023082P07LogPositive
    q11EdgeS002G023082P07LogDown_exact q11EdgeS002G023082P07LogUp_exact q11EdgeS002G023082P07LogY_exact q11EdgeS002G023082P07LogH0_exact q11EdgeS002G023082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P07LogDown = N3.frac (112274703361) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G023082P07LogUp = N3.frac (898197626889) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G023082P07LogY = N3.frac (-25164250111) (249713656833) := rfl
  have hBridge7 : q11EdgeS002G023082P07LogH0 = N3.frac (525565741956987066020114951265090133961388094142684900327248862231479337470372725780286748072822810432480534698076) (523781844194637994955400324957595854033717705888725823792537614636799704310487207046674625781866112257862086315805) := rfl
  have hBridge8 : q11EdgeS002G023082P07LogP6 = N3.frac (64477459386831752652432551931764161949703846779370968960521407343816379432116767367624899280237597982090578287824811570769921) (58790551558064984453091621794048485867041552265508258441827335231618686236835546708148264008249261678023093313046808048721317708402012161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (112274703361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112274703360 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G023082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (249713656833 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 249713656832 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-25164250111 : Int) * 1 < (0 : Int) * 249713656833 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25164250110 rfl
  have hBridge16 : q11EdgeS002G023082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G023082P07LogY) = N3.frac (25164250111) (249713656833) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-25164250111) (249713656833))
  have hInt18 : (249713656833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (523781844194637994955400324957595854033717705888725823792537614636799704310487207046674625781866112257862086315805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (130795479696575705530956021886597776370879342019493303646154964487658199295544873303489926916301608670711627828506355034145565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-25164250111 : Int) * (525565741956987066020114951265090133961388094142684900327248862231479337470372725780286748072822810432480534698076 : Int) * (130795479696575705530956021886597776370879342019493303646154964487658199295544873303489926916301608670711627828506355034145565 : Int) = (-13225467780378909133322241990605303993962865217744136952897996117733127625633033323927953361803360443508880253281398334486436 : Int) * 249713656833 * 523781844194637994955400324957595854033717705888725823792537614636799704310487207046674625781866112257862086315805 := rfl
  have hBridge22 : (q11EdgeS002G023082P07LogY * q11EdgeS002G023082P07LogH0) = N3.frac (-13225467780378909133322241990605303993962865217744136952897996117733127625633033323927953361803360443508880253281398334486436) (130795479696575705530956021886597776370879342019493303646154964487658199295544873303489926916301608670711627828506355034145565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (130795479696575705530956021886597776370879342019493303646154964487658199295544873303489926916301608670711627828506355034145565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (130795479696575705530956021886597776370879342019493303646154964487658199295544873303489926916301608670711627828506355034145565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-13225467780378909133322241990605303993962865217744136952897996117733127625633033323927953361803360443508880253281398334486436 : Int) * (130795479696575705530956021886597776370879342019493303646154964487658199295544873303489926916301608670711627828506355034145565 : Int) = (-26450935560757818266644483981210607987925730435488273905795992235466255251266066647855906723606720887017760506562796668972872 : Int) * 1 * 130795479696575705530956021886597776370879342019493303646154964487658199295544873303489926916301608670711627828506355034145565 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G023082P07LogY * q11EdgeS002G023082P07LogH0)) = N3.frac (-26450935560757818266644483981210607987925730435488273905795992235466255251266066647855906723606720887017760506562796668972872) (130795479696575705530956021886597776370879342019493303646154964487658199295544873303489926916301608670711627828506355034145565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (249713656833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (58790551558064984453091621794048485867041552265508258441827335231618686236835546708148264008249261678023093313046808048721317708402012161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14680803616793433001232801430586447401565664647380762950869946483467279186055451874534478403440641211791476461423307666744417474687466025578646746113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25164250111 : Int) * (64477459386831752652432551931764161949703846779370968960521407343816379432116767367624899280237597982090578287824811570769921 : Int) * (14680803616793433001232801430586447401565664647380762950869946483467279186055451874534478403440641211791476461423307666744417474687466025578646746113 : Int) = (1622526914532078923622300389368909576768657002734912898174978379369507541288262480195716049519082795127196210691449704518301068879711231 : Int) * 249713656833 * 58790551558064984453091621794048485867041552265508258441827335231618686236835546708148264008249261678023093313046808048721317708402012161 := rfl
  have hBridge32 : ((-q11EdgeS002G023082P07LogY) * q11EdgeS002G023082P07LogP6) = N3.frac (1622526914532078923622300389368909576768657002734912898174978379369507541288262480195716049519082795127196210691449704518301068879711231) (14680803616793433001232801430586447401565664647380762950869946483467279186055451874534478403440641211791476461423307666744417474687466025578646746113) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (249713656833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (249713656833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (62356910408909287589889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-25164250111 : Int) * (-25164250111 : Int) * (62356910408909287589889 : Int) = (633239483648963512321 : Int) * 249713656833 * 249713656833 := rfl
  have hBridge37 : (q11EdgeS002G023082P07LogY * q11EdgeS002G023082P07LogY) = N3.frac (633239483648963512321) (62356910408909287589889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G023082P07LogY ^ 2) = (q11EdgeS002G023082P07LogY * q11EdgeS002G023082P07LogY) := pow_two q11EdgeS002G023082P07LogY
  have hBridge39 : (q11EdgeS002G023082P07LogY ^ 2) = N3.frac (633239483648963512321) (62356910408909287589889) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (62356910408909287589889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (62356910408909287589889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 62356910408909287589889 - (633239483648963512321 : Int) * 1) * (62356910408909287589889 : Int) = (61723670925260324077568 : Int) * 1 * 62356910408909287589889 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G023082P07LogY ^ 2)) = N3.frac (61723670925260324077568) (62356910408909287589889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (14680803616793433001232801430586447401565664647380762950869946483467279186055451874534478403440641211791476461423307666744417474687466025578646746113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (62356910408909287589889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (14531718865145412438260112669562950729515461160869173697556321483047885450913721594253526153259809320401834874818736993628530131079837468232993734656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (61723670925260324077568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1622526914532078923622300389368909576768657002734912898174978379369507541288262480195716049519082795127196210691449704518301068879711231 : Int) * 62356910408909287589889 * (14531718865145412438260112669562950729515461160869173697556321483047885450913721594253526153259809320401834874818736993628530131079837468232993734656 : Int) = (1622526914532078923622300389368909576768657002734912898174978379369507541288262480195716049519082795127196210691449704518301068879711231 : Int) * 14680803616793433001232801430586447401565664647380762950869946483467279186055451874534478403440641211791476461423307666744417474687466025578646746113 * (61723670925260324077568 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G023082P07LogY) * q11EdgeS002G023082P07LogP6) / ((1 : Rat) - (q11EdgeS002G023082P07LogY ^ 2))) = N3.frac (1622526914532078923622300389368909576768657002734912898174978379369507541288262480195716049519082795127196210691449704518301068879711231) (14531718865145412438260112669562950729515461160869173697556321483047885450913721594253526153259809320401834874818736993628530131079837468232993734656) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (14531718865145412438260112669562950729515461160869173697556321483047885450913721594253526153259809320401834874818736993628530131079837468232993734656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7265859432572706219130056334781475364757730580434586848778160741523942725456860797126763076629904660200917437409368496814265065539918734116496867328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1622526914532078923622300389368909576768657002734912898174978379369507541288262480195716049519082795127196210691449704518301068879711231 : Int) * (7265859432572706219130056334781475364757730580434586848778160741523942725456860797126763076629904660200917437409368496814265065539918734116496867328 : Int) = (1622526914532078923622300389368909576768657002734912898174978379369507541288262480195716049519082795127196210691449704518301068879711231 : Int) * 1 * 14531718865145412438260112669562950729515461160869173697556321483047885450913721594253526153259809320401834874818736993628530131079837468232993734656 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G023082P07LogY) * q11EdgeS002G023082P07LogP6) / ((1 : Rat) - (q11EdgeS002G023082P07LogY ^ 2)))) = N3.frac (1622526914532078923622300389368909576768657002734912898174978379369507541288262480195716049519082795127196210691449704518301068879711231) (7265859432572706219130056334781475364757730580434586848778160741523942725456860797126763076629904660200917437409368496814265065539918734116496867328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G023082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G023082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G023082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G023082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((898197626889 : Int) * 137438953472 - (112274703361 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS002G023082P07LogUp - q11EdgeS002G023082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (898197626888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (112274703361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (898197626888 : Int) = (1 : Int) * 1099511627776 * (112274703361 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G023082P07LogUp - q11EdgeS002G023082P07LogDown) / q11EdgeS002G023082P07LogDown) = N3.frac (1) (898197626888) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (130795479696575705530956021886597776370879342019493303646154964487658199295544873303489926916301608670711627828506355034145565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7265859432572706219130056334781475364757730580434586848778160741523942725456860797126763076629904660200917437409368496814265065539918734116496867328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (36329297162863531095650281673907376823788652902172934243890803707619713627284303985633815383149523301004587187046842484071325327699593670582484336640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-26450935560757818266644483981210607987925730435488273905795992235466255251266066647855906723606720887017760506562796668972872 : Int) * 7265859432572706219130056334781475364757730580434586848778160741523942725456860797126763076629904660200917437409368496814265065539918734116496867328 - (1622526914532078923622300389368909576768657002734912898174978379369507541288262480195716049519082795127196210691449704518301068879711231 : Int) * 130795479696575705530956021886597776370879342019493303646154964487658199295544873303489926916301608670711627828506355034145565) * (36329297162863531095650281673907376823788652902172934243890803707619713627284303985633815383149523301004587187046842484071325327699593670582484336640 : Int) = (-7346919789986780436276583539487047856290931279173120988330847786919789928650947725154679444704353486028947266946712738674980391422276382116769364987 : Int) * 130795479696575705530956021886597776370879342019493303646154964487658199295544873303489926916301608670711627828506355034145565 * 7265859432572706219130056334781475364757730580434586848778160741523942725456860797126763076629904660200917437409368496814265065539918734116496867328 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G023082P07LogY * q11EdgeS002G023082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G023082P07LogY) * q11EdgeS002G023082P07LogP6) / ((1 : Rat) - (q11EdgeS002G023082P07LogY ^ 2))))) = N3.frac (-7346919789986780436276583539487047856290931279173120988330847786919789928650947725154679444704353486028947266946712738674980391422276382116769364987) (36329297162863531095650281673907376823788652902172934243890803707619713627284303985633815383149523301004587187046842484071325327699593670582484336640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G023082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (36329297162863531095650281673907376823788652902172934243890803707619713627284303985633815383149523301004587187046842484071325327699593670582484336640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (3464631763731339559140232245817887956980576791970532822026329394113513338783674620211965120615913705921610563950237511069424183626136176164864000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7346919789986780436276583539487047856290931279173120988330847786919789928650947725154679444704353486028947266946712738674980391422276382116769364987 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 36329297162863531095650281673907376823788652902172934243890803707619713627284303985633815383149523301004587187046842484071325327699593670582484336640) * (3464631763731339559140232245817887956980576791970532822026329394113513338783674620211965120615913705921610563950237511069424183626136176164864000000000000000000000 : Int) = (1700842867868089333369968379028952404502372856804086321894486782816752444127337454638366814558941954229601644666290612835936693911690903883871699242465080041927413 : Int) * 36329297162863531095650281673907376823788652902172934243890803707619713627284303985633815383149523301004587187046842484071325327699593670582484336640 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G023082P07LogY * q11EdgeS002G023082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G023082P07LogY) * q11EdgeS002G023082P07LogP6) / ((1 : Rat) - (q11EdgeS002G023082P07LogY ^ 2))))) + ((q11EdgeS002G023082P07LogK : Rat) * L2.lo)) = N3.frac (1700842867868089333369968379028952404502372856804086321894486782816752444127337454638366814558941954229601644666290612835936693911690903883871699242465080041927413) (3464631763731339559140232245817887956980576791970532822026329394113513338783674620211965120615913705921610563950237511069424183626136176164864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (130795479696575705530956021886597776370879342019493303646154964487658199295544873303489926916301608670711627828506355034145565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7265859432572706219130056334781475364757730580434586848778160741523942725456860797126763076629904660200917437409368496814265065539918734116496867328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (36329297162863531095650281673907376823788652902172934243890803707619713627284303985633815383149523301004587187046842484071325327699593670582484336640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-26450935560757818266644483981210607987925730435488273905795992235466255251266066647855906723606720887017760506562796668972872 : Int) * 7265859432572706219130056334781475364757730580434586848778160741523942725456860797126763076629904660200917437409368496814265065539918734116496867328 + (1622526914532078923622300389368909576768657002734912898174978379369507541288262480195716049519082795127196210691449704518301068879711231 : Int) * 130795479696575705530956021886597776370879342019493303646154964487658199295544873303489926916301608670711627828506355034145565) * (36329297162863531095650281673907376823788652902172934243890803707619713627284303985633815383149523301004587187046842484071325327699593670582484336640 : Int) = (-7346919789970555167131262750250824852397242183405434418303498657938040144857252649741796819902396325533756438995440776568065894377093371427972252677 : Int) * 130795479696575705530956021886597776370879342019493303646154964487658199295544873303489926916301608670711627828506355034145565 * 7265859432572706219130056334781475364757730580434586848778160741523942725456860797126763076629904660200917437409368496814265065539918734116496867328 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G023082P07LogY * q11EdgeS002G023082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G023082P07LogY) * q11EdgeS002G023082P07LogP6) / ((1 : Rat) - (q11EdgeS002G023082P07LogY ^ 2))))) = N3.frac (-7346919789970555167131262750250824852397242183405434418303498657938040144857252649741796819902396325533756438995440776568065894377093371427972252677) (36329297162863531095650281673907376823788652902172934243890803707619713627284303985633815383149523301004587187046842484071325327699593670582484336640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (36329297162863531095650281673907376823788652902172934243890803707619713627284303985633815383149523301004587187046842484071325327699593670582484336640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (898197626888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (36329297162863531095650281673907376823788652902172934243890803707619713627284303985633815383149523301004587187046842484071325327699593670582484336640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7346919789970555167131262750250824852397242183405434418303498657938040144857252649741796819902396325533756438995440776568065894377093371427972252677 : Int) * 898197626888 + (1 : Int) * 36329297162863531095650281673907376823788652902172934243890803707619713627284303985633815383149523301004587187046842484071325327699593670582484336640) * (36329297162863531095650281673907376823788652902172934243890803707619713627284303985633815383149523301004587187046842484071325327699593670582484336640 : Int) = (-7346919789930108280972440174842886917464803951149648537770526649915151359596430247706552506109991729782248360222512230399000097396306319549524411397 : Int) * 36329297162863531095650281673907376823788652902172934243890803707619713627284303985633815383149523301004587187046842484071325327699593670582484336640 * 898197626888 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G023082P07LogY * q11EdgeS002G023082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G023082P07LogY) * q11EdgeS002G023082P07LogP6) / ((1 : Rat) - (q11EdgeS002G023082P07LogY ^ 2))))) + ((q11EdgeS002G023082P07LogUp - q11EdgeS002G023082P07LogDown) / q11EdgeS002G023082P07LogDown)) = N3.frac (-7346919789930108280972440174842886917464803951149648537770526649915151359596430247706552506109991729782248360222512230399000097396306319549524411397) (36329297162863531095650281673907376823788652902172934243890803707619713627284303985633815383149523301004587187046842484071325327699593670582484336640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G023082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (36329297162863531095650281673907376823788652902172934243890803707619713627284303985633815383149523301004587187046842484071325327699593670582484336640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (3464631763731339559140232245817887956980576791970532822026329394113513338783674620211965120615913705921610563950237511069424183626136176164864000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7346919789930108280972440174842886917464803951149648537770526649915151359596430247706552506109991729782248360222512230399000097396306319549524411397 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 36329297162863531095650281673907376823788652902172934243890803707619713627284303985633815383149523301004587187046842484071325327699593670582484336640) * (3464631763731339559140232245817887956980576791970532822026329394113513338783674620211965120615913705921610563950237511069424183626136176164864000000000000000000000 : Int) = (1700842867873494011270327786626210444923074609437884904675716735620060120757205798101858888783570980664722486847243641665223734737822429405275610729825041901686027 : Int) * 36329297162863531095650281673907376823788652902172934243890803707619713627284303985633815383149523301004587187046842484071325327699593670582484336640 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G023082P07LogY * q11EdgeS002G023082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G023082P07LogY) * q11EdgeS002G023082P07LogP6) / ((1 : Rat) - (q11EdgeS002G023082P07LogY ^ 2))))) + ((q11EdgeS002G023082P07LogUp - q11EdgeS002G023082P07LogDown) / q11EdgeS002G023082P07LogDown)) + ((q11EdgeS002G023082P07LogK : Rat) * L2.hi)) = N3.frac (1700842867873494011270327786626210444923074609437884904675716735620060120757205798101858888783570980664722486847243641665223734737822429405275610729825041901686027) (3464631763731339559140232245817887956980576791970532822026329394113513338783674620211965120615913705921610563950237511069424183626136176164864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3464631763731339559140232245817887956980576791970532822026329394113513338783674620211965120615913705921610563950237511069424183626136176164864000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (539767755354 : Int) * 3464631763731339559140232245817887956980576791970532822026329394113513338783674620211965120615913705921610563950237511069424183626136176164864000000000000000000000 ≤ (1700842867868089333369968379028952404502372856804086321894486782816752444127337454638366814558941954229601644666290612835936693911690903883871699242465080041927413 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3407768439889554620399864105958320660979597058088883746482950610473094238572404849690592574216400387126167329994534295367690389483174984540030259737740196066623488 rfl
  have hInt115 : (1700842867868089333369968379028952404502372856804086321894486782816752444127337454638366814558941954229601644666290612835936693911690903883871699242465080041927413 : Int) * 1099511627776 < ((539767755354 : Int)+1) * 3464631763731339559140232245817887956980576791970532822026329394113513338783674620211965120615913705921610563950237511069424183626136176164864000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56863323841784938740368139859567296000979733881649075543378783640419100211269770521372546399513318795443233955703215701733794142961191624833740262259803933376511 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G023082P07LogY * q11EdgeS002G023082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G023082P07LogY) * q11EdgeS002G023082P07LogP6) / ((1 : Rat) - (q11EdgeS002G023082P07LogY ^ 2))))) + ((q11EdgeS002G023082P07LogK : Rat) * L2.lo))) = N3.frac (539767755354) 1099511627776 := root129_rdn_cert (539767755354 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3464631763731339559140232245817887956980576791970532822026329394113513338783674620211965120615913705921610563950237511069424183626136176164864000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((539767755357 : Int)-1) * 3464631763731339559140232245817887956980576791970532822026329394113513338783674620211965120615913705921610563950237511069424183626136176164864000000000000000000000 < (1700842867873494011270327786626210444923074609437884904675716735620060120757205798101858888783570980664722486847243641665223734737822429405275610729825041901686027 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2421011108256021684815648671592332633622418462059848808562769710509243743121875769263136258402424616926612873180909153510883445339804480450879173010210105644285951 rfl
  have hInt119 : (1700842867873494011270327786626210444923074609437884904675716735620060120757205798101858888783570980664722486847243641665223734737822429405275610729825041901686027 : Int) * 1099511627776 ≤ (539767755357 : Int) * 3464631763731339559140232245817887956980576791970532822026329394113513338783674620211965120615913705921610563950237511069424183626136176164864000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1043620655475317874324583574225555323358158329910684013463559683604269595661798850948828862213489088994997690769328357558540738286331695713984826989789894355714048 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G023082P07LogY * q11EdgeS002G023082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G023082P07LogY) * q11EdgeS002G023082P07LogP6) / ((1 : Rat) - (q11EdgeS002G023082P07LogY ^ 2))))) + ((q11EdgeS002G023082P07LogUp - q11EdgeS002G023082P07LogDown) / q11EdgeS002G023082P07LogDown)) + ((q11EdgeS002G023082P07LogK : Rat) * L2.hi))) = N3.frac (539767755357) 1099511627776 := root129_rup_cert (539767755357 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G023082P07LogPositive.lo = N3.frac (269883877677) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G023082P07LogPositive.hi = N3.frac (539767755357) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (539767755354 : Int) * 549755813888 = (269883877677 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G023082P07LogY * q11EdgeS002G023082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G023082P07LogY) * q11EdgeS002G023082P07LogP6) / ((1 : Rat) - (q11EdgeS002G023082P07LogY ^ 2))))) + ((q11EdgeS002G023082P07LogK : Rat) * L2.lo))) = q11EdgeS002G023082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (539767755357 : Int) * 1099511627776 = (539767755357 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G023082P07LogY * q11EdgeS002G023082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G023082P07LogY) * q11EdgeS002G023082P07LogP6) / ((1 : Rat) - (q11EdgeS002G023082P07LogY ^ 2))))) + ((q11EdgeS002G023082P07LogUp - q11EdgeS002G023082P07LogDown) / q11EdgeS002G023082P07LogDown)) + ((q11EdgeS002G023082P07LogK : Rat) * L2.hi))) = q11EdgeS002G023082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G023082P07LogValue : QI := ⟨((269883877677 : Rat) / 549755813888), ((539767755357 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G023082P07LogValue_exact : logI q11EdgeS002G023082P07LogArgument = q11EdgeS002G023082P07LogValue := by
  refine q11LogI082_exact q11EdgeS002G023082P07LogArgument q11EdgeS002G023082P07LogK q11EdgeS002G023082P07LogPositive q11EdgeS002G023082P07LogValue q11EdgeS002G023082P07LogK_exact q11EdgeS002G023082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P07LogArgument = N3.frac (646310911967885567257569453734794615604329) (395584636161280509304283020206485812890625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (395584636161280509304283020206485812890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395584636161280509304283020206485812890624 rfl
  have hInt7 : (0 : Int) * 395584636161280509304283020206485812890625 < (646310911967885567257569453734794615604329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646310911967885567257569453734794615604328 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G023082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G023082P07LogPositive.lo = N3.frac (269883877677) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G023082P07LogPositive.hi = N3.frac (539767755357) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G023082P07LogValue.lo = N3.frac (269883877677) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G023082P07LogValue.hi = N3.frac (539767755357) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (269883877677 : Int) * 549755813888 = (269883877677 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G023082P07LogPositive.lo = q11EdgeS002G023082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (539767755357 : Int) * 1099511627776 = (539767755357 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G023082P07LogPositive.hi = q11EdgeS002G023082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G023082P07AtanMagnitude : Rat := ((795831336508099250323 : Rat) / 113856909318750000000)
def q11EdgeS002G023082P07AtanReduced : Rat := ((113856909318750000000 : Rat) / 795831336508099250323)
def q11EdgeS002G023082P07AtanRatio : Rat := ((-340403699233099250323 : Rat) / 3297182255351147001292)
def q11EdgeS002G023082P07AtanDown : Rat := ((-56757224269 : Rat) / 549755813888)
def q11EdgeS002G023082P07AtanUp : Rat := ((-113514448537 : Rat) / 1099511627776)
def q11EdgeS002G023082P07AtanIndex : Nat := 1
theorem q11EdgeS002G023082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G023082P07AtanArgument = q11EdgeS002G023082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS002G023082P07AtanArgument = N3.frac (795831336508099250323) (113856909318750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (113856909318750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113856909318749999999 rfl
  have hInt5 : (0 : Int) * 113856909318750000000 ≤ (795831336508099250323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 795831336508099250323 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G023082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G023082P07AtanMagnitude = N3.frac (795831336508099250323) (113856909318750000000) := rfl
  have hInt8 : (113856909318750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (113856909318750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (795831336508099250323 : Int) * 113856909318750000000 = (795831336508099250323 : Int) * 113856909318750000000 := rfl
  have hBridge11 : q11EdgeS002G023082P07AtanArgument = q11EdgeS002G023082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G023082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS002G023082P07AtanMagnitude = q11EdgeS002G023082P07AtanReduced := by
  have hBridge1 : q11EdgeS002G023082P07AtanMagnitude = N3.frac (795831336508099250323) (113856909318750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (113856909318750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113856909318749999999 rfl
  have hInt5 : (1 : Int) * 113856909318750000000 < (795831336508099250323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 681974427189349250322 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G023082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (113856909318750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (795831336508099250323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (795831336508099250323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 113856909318750000000 * (795831336508099250323 : Int) = (113856909318750000000 : Int) * 1 * (795831336508099250323 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G023082P07AtanMagnitude) = N3.frac (113856909318750000000) (795831336508099250323) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G023082P07AtanReduced = N3.frac (113856909318750000000) (795831336508099250323) := rfl
  have hInt14 : (795831336508099250323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (795831336508099250323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (113856909318750000000 : Int) * 795831336508099250323 = (113856909318750000000 : Int) * 795831336508099250323 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G023082P07AtanMagnitude) = q11EdgeS002G023082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G023082P07AtanIndex_exact : atIdx q11EdgeS002G023082P07AtanReduced = q11EdgeS002G023082P07AtanIndex := by
  have hBridge1 : q11EdgeS002G023082P07AtanReduced = N3.frac (113856909318750000000) (795831336508099250323) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (795831336508099250323 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 795831336508099250322 rfl
  have hInt12 : (1 : Int) * 795831336508099250323 ≤ (113856909318750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115023938041900749677 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G023082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (795831336508099250323 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 795831336508099250322 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (113856909318750000000 : Int) * 8 < (3 : Int) * 795831336508099250323 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1476638734974297750968 rfl
  have hBridge25 : q11EdgeS002G023082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G023082P07AtanIndex]
theorem q11EdgeS002G023082P07AtanRatio_exact : (q11EdgeS002G023082P07AtanReduced - (q11EdgeS002G023082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS002G023082P07AtanReduced * ((q11EdgeS002G023082P07AtanIndex : Rat) / 4)) = q11EdgeS002G023082P07AtanRatio := by
  have hBridge1 : q11EdgeS002G023082P07AtanReduced = N3.frac (113856909318750000000) (795831336508099250323) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G023082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G023082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G023082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G023082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (795831336508099250323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3183325346032397001292 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((113856909318750000000 : Int) * 4 - (1 : Int) * 795831336508099250323) * (3183325346032397001292 : Int) = (-340403699233099250323 : Int) * 795831336508099250323 * 4 := rfl
  have hBridge16 : (q11EdgeS002G023082P07AtanReduced - ((q11EdgeS002G023082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-340403699233099250323) (3183325346032397001292) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (795831336508099250323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (795831336508099250323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (113856909318750000000 : Int) * (1 : Int) * (795831336508099250323 : Int) = (28464227329687500000 : Int) * 795831336508099250323 * 4 := rfl
  have hBridge22 : (q11EdgeS002G023082P07AtanReduced * ((q11EdgeS002G023082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (28464227329687500000) (795831336508099250323) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (795831336508099250323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (795831336508099250323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 795831336508099250323 + (28464227329687500000 : Int) * 1) * (795831336508099250323 : Int) = (824295563837786750323 : Int) * 1 * 795831336508099250323 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G023082P07AtanReduced * ((q11EdgeS002G023082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (824295563837786750323) (795831336508099250323) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3183325346032397001292 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (795831336508099250323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3297182255351147001292 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (824295563837786750323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-340403699233099250323 : Int) * 795831336508099250323 * (3297182255351147001292 : Int) = (-340403699233099250323 : Int) * 3183325346032397001292 * (824295563837786750323 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G023082P07AtanReduced - ((q11EdgeS002G023082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G023082P07AtanReduced * ((q11EdgeS002G023082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-340403699233099250323) (3297182255351147001292) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G023082P07AtanRatio = N3.frac (-340403699233099250323) (3297182255351147001292) := rfl
  have hInt35 : (3297182255351147001292 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3297182255351147001292 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-340403699233099250323 : Int) * 3297182255351147001292 = (-340403699233099250323 : Int) * 3297182255351147001292 := rfl
  have hBridge38 : ((q11EdgeS002G023082P07AtanReduced - ((q11EdgeS002G023082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G023082P07AtanReduced * ((q11EdgeS002G023082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G023082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G023082P07AtanDown_exact : rdn q11EdgeS002G023082P07AtanRatio = q11EdgeS002G023082P07AtanDown := by
  have hBridge1 : q11EdgeS002G023082P07AtanRatio = N3.frac (-340403699233099250323) (3297182255351147001292) := rfl
  have hInt2 : 0 < (3297182255351147001292 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-113514448538 : Int) * 3297182255351147001292 ≤ (-340403699233099250323 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 707671817426729739448 rfl
  have hInt4 : (-340403699233099250323 : Int) * 1099511627776 < ((-113514448538 : Int)+1) * 3297182255351147001292 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2589510437924417261843 rfl
  have hBridge5 : (rdn q11EdgeS002G023082P07AtanRatio) = N3.frac (-113514448538) 1099511627776 := root129_rdn_cert (-113514448538 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G023082P07AtanDown = N3.frac (-56757224269) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-113514448538 : Int) * 549755813888 = (-56757224269 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G023082P07AtanRatio) = q11EdgeS002G023082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G023082P07AtanUp_exact : rup q11EdgeS002G023082P07AtanRatio = q11EdgeS002G023082P07AtanUp := by
  have hBridge1 : q11EdgeS002G023082P07AtanRatio = N3.frac (-340403699233099250323) (3297182255351147001292) := rfl
  have hInt2 : 0 < (3297182255351147001292 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-113514448537 : Int)-1) * 3297182255351147001292 < (-340403699233099250323 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 707671817426729739447 rfl
  have hInt4 : (-340403699233099250323 : Int) * 1099511627776 ≤ (-113514448537 : Int) * 3297182255351147001292 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2589510437924417261844 rfl
  have hBridge5 : (rup q11EdgeS002G023082P07AtanRatio) = N3.frac (-113514448537) 1099511627776 := root129_rup_cert (-113514448537 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G023082P07AtanUp = N3.frac (-113514448537) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-113514448537 : Int) * 1099511627776 = (-113514448537 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G023082P07AtanRatio) = q11EdgeS002G023082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G023082P07AtanH0 : Rat := ((8706941554433801484688489907940369062441111359491406303166597634264570076229153310706694799129112631849424679904985006637 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS002G023082P07AtanH1 : Rat := ((9575807782613158828504390251772648060338120471304583984990454312588701805770939102973702953062043 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS002G023082P07AtanH2 : Rat := ((18987182360527249640275550662753322932669967408888249279392705717099402717 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G023082P07AtanH3 : Rat := ((8968727710836813414189749406504542808959101158319 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G023082P07AtanH4 : Rat := ((3295553561379736167182735 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G023082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G023082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G023082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G023082P07AtanP1 : Rat := ((3221382506721562584361 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G023082P07AtanP2 : Rat := ((10377305254611698209010001740481725241778321 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G023082P07AtanP3 : Rat := ((33429269614115875631676953259053633697722405298001918868223437881 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G023082P07AtanP4 : Rat := ((107688464347391562592817937099006347459460389923261513642925645017123461824206505579041 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G023082P07AtanP5 : Rat := ((346905735224395853108878969007427242319579003496724688143942343771165678526176171615795447290507788715977801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G023082P07AtanP6 : Rat := ((1117516066933250984462056286055976347668675087121052552717811197873125997970345580108029007154357306542071845995649601902665770161 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G023082P07AtanH6_exact : hsum (-q11EdgeS002G023082P07AtanDown ^ 2) 6 0 = q11EdgeS002G023082P07AtanH6 := by
  have hBridge1 : q11EdgeS002G023082P07AtanDown = N3.frac (-56757224269) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56757224269 : Int) * (-56757224269 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3221382506721562584361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G023082P07AtanDown * q11EdgeS002G023082P07AtanDown) = N3.frac (3221382506721562584361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P07AtanDown ^ 2) = (q11EdgeS002G023082P07AtanDown * q11EdgeS002G023082P07AtanDown) := pow_two q11EdgeS002G023082P07AtanDown
  have hBridge8 : (q11EdgeS002G023082P07AtanDown ^ 2) = N3.frac (3221382506721562584361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P07AtanDown ^ 2)) = N3.frac (-3221382506721562584361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3221382506721562584361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G023082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G023082P07AtanH5_exact : hsum (-q11EdgeS002G023082P07AtanDown ^ 2) 5 1 = q11EdgeS002G023082P07AtanH5 := by
  have hBridge1 : q11EdgeS002G023082P07AtanDown = N3.frac (-56757224269) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56757224269 : Int) * (-56757224269 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3221382506721562584361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G023082P07AtanDown * q11EdgeS002G023082P07AtanDown) = N3.frac (3221382506721562584361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P07AtanDown ^ 2) = (q11EdgeS002G023082P07AtanDown * q11EdgeS002G023082P07AtanDown) := pow_two q11EdgeS002G023082P07AtanDown
  have hBridge8 : (q11EdgeS002G023082P07AtanDown ^ 2) = N3.frac (3221382506721562584361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P07AtanDown ^ 2)) = N3.frac (-3221382506721562584361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3221382506721562584361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3221382506721562584361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G023082P07AtanDown ^ 2)) * q11EdgeS002G023082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G023082P07AtanDown ^ 2)) * q11EdgeS002G023082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G023082P07AtanDown ^ 2)) * q11EdgeS002G023082P07AtanH6)) = q11EdgeS002G023082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082P07AtanDown ^ 2) 5 0 q11EdgeS002G023082P07AtanH6 q11EdgeS002G023082P07AtanH5 q11EdgeS002G023082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_63f0cac7207bc00f : q11EdgeS002G023082P07AtanH4 = N3.frac (3295553561379736167182735) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G023082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P07AtanH4_exact : hsum (-q11EdgeS002G023082P07AtanDown ^ 2) 4 2 = q11EdgeS002G023082P07AtanH4 := by
  have hBridge1 : q11EdgeS002G023082P07AtanDown = N3.frac (-56757224269) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56757224269 : Int) * (-56757224269 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3221382506721562584361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G023082P07AtanDown * q11EdgeS002G023082P07AtanDown) = N3.frac (3221382506721562584361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P07AtanDown ^ 2) = (q11EdgeS002G023082P07AtanDown * q11EdgeS002G023082P07AtanDown) := pow_two q11EdgeS002G023082P07AtanDown
  have hBridge8 : (q11EdgeS002G023082P07AtanDown ^ 2) = N3.frac (3221382506721562584361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P07AtanDown ^ 2)) = N3.frac (-3221382506721562584361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3221382506721562584361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P07AtanH4 = N3.frac (3295553561379736167182735) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_63f0cac7207bc00f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3221382506721562584361 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3221382506721562584361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G023082P07AtanDown ^ 2)) * q11EdgeS002G023082P07AtanH5) = N3.frac (-3221382506721562584361) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3221382506721562584361 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3295553561379736167182735 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G023082P07AtanDown ^ 2)) * q11EdgeS002G023082P07AtanH5)) = N3.frac (3295553561379736167182735) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3295553561379736167182735 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3295553561379736167182735 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G023082P07AtanDown ^ 2)) * q11EdgeS002G023082P07AtanH5)) = q11EdgeS002G023082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082P07AtanDown ^ 2) 4 1 q11EdgeS002G023082P07AtanH5 q11EdgeS002G023082P07AtanH4 q11EdgeS002G023082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f628def5f7554321 : q11EdgeS002G023082P07AtanH3 = N3.frac (8968727710836813414189749406504542808959101158319) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G023082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P07AtanH3_exact : hsum (-q11EdgeS002G023082P07AtanDown ^ 2) 3 3 = q11EdgeS002G023082P07AtanH3 := by
  have hBridge1 : q11EdgeS002G023082P07AtanDown = N3.frac (-56757224269) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56757224269 : Int) * (-56757224269 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3221382506721562584361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G023082P07AtanDown * q11EdgeS002G023082P07AtanDown) = N3.frac (3221382506721562584361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P07AtanDown ^ 2) = (q11EdgeS002G023082P07AtanDown * q11EdgeS002G023082P07AtanDown) := pow_two q11EdgeS002G023082P07AtanDown
  have hBridge8 : (q11EdgeS002G023082P07AtanDown ^ 2) = N3.frac (3221382506721562584361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P07AtanDown ^ 2)) = N3.frac (-3221382506721562584361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3221382506721562584361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P07AtanH3 = N3.frac (8968727710836813414189749406504542808959101158319) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f628def5f7554321
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082P07AtanH4 = N3.frac (3295553561379736167182735) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_63f0cac7207bc00f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3221382506721562584361 : Int) * (3295553561379736167182735 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-10616238592592627456507213703922625023140207335 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082P07AtanDown ^ 2)) * q11EdgeS002G023082P07AtanH4) = N3.frac (-10616238592592627456507213703922625023140207335) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-10616238592592627456507213703922625023140207335 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8968727710836813414189749406504542808959101158319 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G023082P07AtanDown ^ 2)) * q11EdgeS002G023082P07AtanH4)) = N3.frac (8968727710836813414189749406504542808959101158319) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8968727710836813414189749406504542808959101158319 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8968727710836813414189749406504542808959101158319 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G023082P07AtanDown ^ 2)) * q11EdgeS002G023082P07AtanH4)) = q11EdgeS002G023082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082P07AtanDown ^ 2) 3 2 q11EdgeS002G023082P07AtanH4 q11EdgeS002G023082P07AtanH3 q11EdgeS002G023082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ad48a4d8b596ff5c : q11EdgeS002G023082P07AtanH2 = N3.frac (18987182360527249640275550662753322932669967408888249279392705717099402717) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G023082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P07AtanH2_exact : hsum (-q11EdgeS002G023082P07AtanDown ^ 2) 2 4 = q11EdgeS002G023082P07AtanH2 := by
  have hBridge1 : q11EdgeS002G023082P07AtanDown = N3.frac (-56757224269) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56757224269 : Int) * (-56757224269 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3221382506721562584361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G023082P07AtanDown * q11EdgeS002G023082P07AtanDown) = N3.frac (3221382506721562584361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P07AtanDown ^ 2) = (q11EdgeS002G023082P07AtanDown * q11EdgeS002G023082P07AtanDown) := pow_two q11EdgeS002G023082P07AtanDown
  have hBridge8 : (q11EdgeS002G023082P07AtanDown ^ 2) = N3.frac (3221382506721562584361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P07AtanDown ^ 2)) = N3.frac (-3221382506721562584361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3221382506721562584361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P07AtanH2 = N3.frac (18987182360527249640275550662753322932669967408888249279392705717099402717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ad48a4d8b596ff5c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082P07AtanH3 = N3.frac (8968727710836813414189749406504542808959101158319) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f628def5f7554321
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3221382506721562584361 : Int) * (8968727710836813414189749406504542808959101158319 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-28891702555238635698718517495718324304901332393612450303562286254449159 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082P07AtanDown ^ 2)) * q11EdgeS002G023082P07AtanH3) = N3.frac (-28891702555238635698718517495718324304901332393612450303562286254449159) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-28891702555238635698718517495718324304901332393612450303562286254449159 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18987182360527249640275550662753322932669967408888249279392705717099402717 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G023082P07AtanDown ^ 2)) * q11EdgeS002G023082P07AtanH3)) = N3.frac (18987182360527249640275550662753322932669967408888249279392705717099402717) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (18987182360527249640275550662753322932669967408888249279392705717099402717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18987182360527249640275550662753322932669967408888249279392705717099402717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G023082P07AtanDown ^ 2)) * q11EdgeS002G023082P07AtanH3)) = q11EdgeS002G023082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082P07AtanDown ^ 2) 2 3 q11EdgeS002G023082P07AtanH3 q11EdgeS002G023082P07AtanH2 q11EdgeS002G023082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_289e637e2c85aaf5 : q11EdgeS002G023082P07AtanH1 = N3.frac (9575807782613158828504390251772648060338120471304583984990454312588701805770939102973702953062043) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G023082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P07AtanH1_exact : hsum (-q11EdgeS002G023082P07AtanDown ^ 2) 1 5 = q11EdgeS002G023082P07AtanH1 := by
  have hBridge1 : q11EdgeS002G023082P07AtanDown = N3.frac (-56757224269) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56757224269 : Int) * (-56757224269 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3221382506721562584361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G023082P07AtanDown * q11EdgeS002G023082P07AtanDown) = N3.frac (3221382506721562584361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P07AtanDown ^ 2) = (q11EdgeS002G023082P07AtanDown * q11EdgeS002G023082P07AtanDown) := pow_two q11EdgeS002G023082P07AtanDown
  have hBridge8 : (q11EdgeS002G023082P07AtanDown ^ 2) = N3.frac (3221382506721562584361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P07AtanDown ^ 2)) = N3.frac (-3221382506721562584361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3221382506721562584361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P07AtanH1 = N3.frac (9575807782613158828504390251772648060338120471304583984990454312588701805770939102973702953062043) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_289e637e2c85aaf5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082P07AtanH2 = N3.frac (18987182360527249640275550662753322932669967408888249279392705717099402717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ad48a4d8b596ff5c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3221382506721562584361 : Int) * (18987182360527249640275550662753322932669967408888249279392705717099402717 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-61164977108134707301274086609510894217050322921720504419049816452953597653435253575208025108837 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082P07AtanDown ^ 2)) * q11EdgeS002G023082P07AtanH2) = N3.frac (-61164977108134707301274086609510894217050322921720504419049816452953597653435253575208025108837) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-61164977108134707301274086609510894217050322921720504419049816452953597653435253575208025108837 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9575807782613158828504390251772648060338120471304583984990454312588701805770939102973702953062043 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G023082P07AtanDown ^ 2)) * q11EdgeS002G023082P07AtanH2)) = N3.frac (9575807782613158828504390251772648060338120471304583984990454312588701805770939102973702953062043) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9575807782613158828504390251772648060338120471304583984990454312588701805770939102973702953062043 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9575807782613158828504390251772648060338120471304583984990454312588701805770939102973702953062043 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G023082P07AtanDown ^ 2)) * q11EdgeS002G023082P07AtanH2)) = q11EdgeS002G023082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082P07AtanDown ^ 2) 1 4 q11EdgeS002G023082P07AtanH2 q11EdgeS002G023082P07AtanH1 q11EdgeS002G023082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_af4d754067d18c91 : q11EdgeS002G023082P07AtanH0 = N3.frac (8706941554433801484688489907940369062441111359491406303166597634264570076229153310706694799129112631849424679904985006637) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G023082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P07AtanH0_exact : hsum (-q11EdgeS002G023082P07AtanDown ^ 2) 0 6 = q11EdgeS002G023082P07AtanH0 := by
  have hBridge1 : q11EdgeS002G023082P07AtanDown = N3.frac (-56757224269) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56757224269 : Int) * (-56757224269 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3221382506721562584361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G023082P07AtanDown * q11EdgeS002G023082P07AtanDown) = N3.frac (3221382506721562584361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P07AtanDown ^ 2) = (q11EdgeS002G023082P07AtanDown * q11EdgeS002G023082P07AtanDown) := pow_two q11EdgeS002G023082P07AtanDown
  have hBridge8 : (q11EdgeS002G023082P07AtanDown ^ 2) = N3.frac (3221382506721562584361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P07AtanDown ^ 2)) = N3.frac (-3221382506721562584361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3221382506721562584361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P07AtanH0 = N3.frac (8706941554433801484688489907940369062441111359491406303166597634264570076229153310706694799129112631849424679904985006637) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_af4d754067d18c91
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082P07AtanH1 = N3.frac (9575807782613158828504390251772648060338120471304583984990454312588701805770939102973702953062043) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_289e637e2c85aaf5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3221382506721562584361 : Int) * (9575807782613158828504390251772648060338120471304583984990454312588701805770939102973702953062043 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-30847339678638225426510024667478734973371621127011149917615911060961183818068114480532885554166260655853143225454509523 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082P07AtanDown ^ 2)) * q11EdgeS002G023082P07AtanH1) = N3.frac (-30847339678638225426510024667478734973371621127011149917615911060961183818068114480532885554166260655853143225454509523) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-30847339678638225426510024667478734973371621127011149917615911060961183818068114480532885554166260655853143225454509523 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8706941554433801484688489907940369062441111359491406303166597634264570076229153310706694799129112631849424679904985006637 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G023082P07AtanDown ^ 2)) * q11EdgeS002G023082P07AtanH1)) = N3.frac (8706941554433801484688489907940369062441111359491406303166597634264570076229153310706694799129112631849424679904985006637) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8706941554433801484688489907940369062441111359491406303166597634264570076229153310706694799129112631849424679904985006637 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8706941554433801484688489907940369062441111359491406303166597634264570076229153310706694799129112631849424679904985006637 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G023082P07AtanDown ^ 2)) * q11EdgeS002G023082P07AtanH1)) = q11EdgeS002G023082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082P07AtanDown ^ 2) 0 5 q11EdgeS002G023082P07AtanH1 q11EdgeS002G023082P07AtanH0 q11EdgeS002G023082P07AtanH1_exact hBridge33
theorem q11EdgeS002G023082P07AtanP0_exact : (q11EdgeS002G023082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G023082P07AtanP0 := by
  have hBridge1 : q11EdgeS002G023082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G023082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_08d19e09692a7c59 : q11EdgeS002G023082P07AtanP1 = N3.frac (3221382506721562584361) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G023082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P07AtanP1_exact : (q11EdgeS002G023082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G023082P07AtanP1 := by
  have hBridge1 : q11EdgeS002G023082P07AtanP1 = N3.frac (3221382506721562584361) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_08d19e09692a7c59
  have hBridge2 : q11EdgeS002G023082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G023082P07AtanDown = N3.frac (-56757224269) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56757224269 : Int) * (-56757224269 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3221382506721562584361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G023082P07AtanDown * q11EdgeS002G023082P07AtanDown) = N3.frac (3221382506721562584361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P07AtanDown ^ 2) = (q11EdgeS002G023082P07AtanDown * q11EdgeS002G023082P07AtanDown) := pow_two q11EdgeS002G023082P07AtanDown
  have hBridge10 : (q11EdgeS002G023082P07AtanDown ^ 2) = N3.frac (3221382506721562584361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3221382506721562584361 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3221382506721562584361 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P07AtanP0 * (q11EdgeS002G023082P07AtanDown ^ 2)) = N3.frac (3221382506721562584361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3221382506721562584361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3221382506721562584361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082P07AtanP0 * (q11EdgeS002G023082P07AtanDown ^ 2)) = q11EdgeS002G023082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P07AtanDown ^ 2) 0 q11EdgeS002G023082P07AtanP0 q11EdgeS002G023082P07AtanP1 q11EdgeS002G023082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bd0580fba50f7e17 : q11EdgeS002G023082P07AtanP2 = N3.frac (10377305254611698209010001740481725241778321) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G023082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P07AtanP2_exact : (q11EdgeS002G023082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G023082P07AtanP2 := by
  have hBridge1 : q11EdgeS002G023082P07AtanP2 = N3.frac (10377305254611698209010001740481725241778321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bd0580fba50f7e17
  have hBridge2 : q11EdgeS002G023082P07AtanP1 = N3.frac (3221382506721562584361) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_08d19e09692a7c59
  have hBridge3 : q11EdgeS002G023082P07AtanDown = N3.frac (-56757224269) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56757224269 : Int) * (-56757224269 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3221382506721562584361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G023082P07AtanDown * q11EdgeS002G023082P07AtanDown) = N3.frac (3221382506721562584361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P07AtanDown ^ 2) = (q11EdgeS002G023082P07AtanDown * q11EdgeS002G023082P07AtanDown) := pow_two q11EdgeS002G023082P07AtanDown
  have hBridge10 : (q11EdgeS002G023082P07AtanDown ^ 2) = N3.frac (3221382506721562584361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3221382506721562584361 : Int) * (3221382506721562584361 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (10377305254611698209010001740481725241778321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P07AtanP1 * (q11EdgeS002G023082P07AtanDown ^ 2)) = N3.frac (10377305254611698209010001740481725241778321) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10377305254611698209010001740481725241778321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (10377305254611698209010001740481725241778321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082P07AtanP1 * (q11EdgeS002G023082P07AtanDown ^ 2)) = q11EdgeS002G023082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P07AtanDown ^ 2) 1 q11EdgeS002G023082P07AtanP1 q11EdgeS002G023082P07AtanP2 q11EdgeS002G023082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0e25ef4709e4ae40 : q11EdgeS002G023082P07AtanP3 = N3.frac (33429269614115875631676953259053633697722405298001918868223437881) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G023082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P07AtanP3_exact : (q11EdgeS002G023082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G023082P07AtanP3 := by
  have hBridge1 : q11EdgeS002G023082P07AtanP3 = N3.frac (33429269614115875631676953259053633697722405298001918868223437881) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0e25ef4709e4ae40
  have hBridge2 : q11EdgeS002G023082P07AtanP2 = N3.frac (10377305254611698209010001740481725241778321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bd0580fba50f7e17
  have hBridge3 : q11EdgeS002G023082P07AtanDown = N3.frac (-56757224269) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56757224269 : Int) * (-56757224269 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3221382506721562584361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G023082P07AtanDown * q11EdgeS002G023082P07AtanDown) = N3.frac (3221382506721562584361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P07AtanDown ^ 2) = (q11EdgeS002G023082P07AtanDown * q11EdgeS002G023082P07AtanDown) := pow_two q11EdgeS002G023082P07AtanDown
  have hBridge10 : (q11EdgeS002G023082P07AtanDown ^ 2) = N3.frac (3221382506721562584361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10377305254611698209010001740481725241778321 : Int) * (3221382506721562584361 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (33429269614115875631676953259053633697722405298001918868223437881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P07AtanP2 * (q11EdgeS002G023082P07AtanDown ^ 2)) = N3.frac (33429269614115875631676953259053633697722405298001918868223437881) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33429269614115875631676953259053633697722405298001918868223437881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (33429269614115875631676953259053633697722405298001918868223437881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082P07AtanP2 * (q11EdgeS002G023082P07AtanDown ^ 2)) = q11EdgeS002G023082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P07AtanDown ^ 2) 2 q11EdgeS002G023082P07AtanP2 q11EdgeS002G023082P07AtanP3 q11EdgeS002G023082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_55da5fddfd4cd8d6 : q11EdgeS002G023082P07AtanP4 = N3.frac (107688464347391562592817937099006347459460389923261513642925645017123461824206505579041) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G023082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P07AtanP4_exact : (q11EdgeS002G023082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G023082P07AtanP4 := by
  have hBridge1 : q11EdgeS002G023082P07AtanP4 = N3.frac (107688464347391562592817937099006347459460389923261513642925645017123461824206505579041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_55da5fddfd4cd8d6
  have hBridge2 : q11EdgeS002G023082P07AtanP3 = N3.frac (33429269614115875631676953259053633697722405298001918868223437881) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0e25ef4709e4ae40
  have hBridge3 : q11EdgeS002G023082P07AtanDown = N3.frac (-56757224269) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56757224269 : Int) * (-56757224269 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3221382506721562584361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G023082P07AtanDown * q11EdgeS002G023082P07AtanDown) = N3.frac (3221382506721562584361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P07AtanDown ^ 2) = (q11EdgeS002G023082P07AtanDown * q11EdgeS002G023082P07AtanDown) := pow_two q11EdgeS002G023082P07AtanDown
  have hBridge10 : (q11EdgeS002G023082P07AtanDown ^ 2) = N3.frac (3221382506721562584361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33429269614115875631676953259053633697722405298001918868223437881 : Int) * (3221382506721562584361 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (107688464347391562592817937099006347459460389923261513642925645017123461824206505579041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P07AtanP3 * (q11EdgeS002G023082P07AtanDown ^ 2)) = N3.frac (107688464347391562592817937099006347459460389923261513642925645017123461824206505579041) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (107688464347391562592817937099006347459460389923261513642925645017123461824206505579041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (107688464347391562592817937099006347459460389923261513642925645017123461824206505579041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082P07AtanP3 * (q11EdgeS002G023082P07AtanDown ^ 2)) = q11EdgeS002G023082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P07AtanDown ^ 2) 3 q11EdgeS002G023082P07AtanP3 q11EdgeS002G023082P07AtanP4 q11EdgeS002G023082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_92554389696bc860 : q11EdgeS002G023082P07AtanP5 = N3.frac (346905735224395853108878969007427242319579003496724688143942343771165678526176171615795447290507788715977801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G023082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P07AtanP5_exact : (q11EdgeS002G023082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G023082P07AtanP5 := by
  have hBridge1 : q11EdgeS002G023082P07AtanP5 = N3.frac (346905735224395853108878969007427242319579003496724688143942343771165678526176171615795447290507788715977801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_92554389696bc860
  have hBridge2 : q11EdgeS002G023082P07AtanP4 = N3.frac (107688464347391562592817937099006347459460389923261513642925645017123461824206505579041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_55da5fddfd4cd8d6
  have hBridge3 : q11EdgeS002G023082P07AtanDown = N3.frac (-56757224269) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56757224269 : Int) * (-56757224269 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3221382506721562584361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G023082P07AtanDown * q11EdgeS002G023082P07AtanDown) = N3.frac (3221382506721562584361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P07AtanDown ^ 2) = (q11EdgeS002G023082P07AtanDown * q11EdgeS002G023082P07AtanDown) := pow_two q11EdgeS002G023082P07AtanDown
  have hBridge10 : (q11EdgeS002G023082P07AtanDown ^ 2) = N3.frac (3221382506721562584361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (107688464347391562592817937099006347459460389923261513642925645017123461824206505579041 : Int) * (3221382506721562584361 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (346905735224395853108878969007427242319579003496724688143942343771165678526176171615795447290507788715977801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P07AtanP4 * (q11EdgeS002G023082P07AtanDown ^ 2)) = N3.frac (346905735224395853108878969007427242319579003496724688143942343771165678526176171615795447290507788715977801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (346905735224395853108878969007427242319579003496724688143942343771165678526176171615795447290507788715977801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (346905735224395853108878969007427242319579003496724688143942343771165678526176171615795447290507788715977801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082P07AtanP4 * (q11EdgeS002G023082P07AtanDown ^ 2)) = q11EdgeS002G023082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P07AtanDown ^ 2) 4 q11EdgeS002G023082P07AtanP4 q11EdgeS002G023082P07AtanP5 q11EdgeS002G023082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_55a006bfbe5c9e6f : q11EdgeS002G023082P07AtanP6 = N3.frac (1117516066933250984462056286055976347668675087121052552717811197873125997970345580108029007154357306542071845995649601902665770161) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G023082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P07AtanP6_exact : (q11EdgeS002G023082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G023082P07AtanP6 := by
  have hBridge1 : q11EdgeS002G023082P07AtanP6 = N3.frac (1117516066933250984462056286055976347668675087121052552717811197873125997970345580108029007154357306542071845995649601902665770161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_55a006bfbe5c9e6f
  have hBridge2 : q11EdgeS002G023082P07AtanP5 = N3.frac (346905735224395853108878969007427242319579003496724688143942343771165678526176171615795447290507788715977801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_92554389696bc860
  have hBridge3 : q11EdgeS002G023082P07AtanDown = N3.frac (-56757224269) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56757224269 : Int) * (-56757224269 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3221382506721562584361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G023082P07AtanDown * q11EdgeS002G023082P07AtanDown) = N3.frac (3221382506721562584361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P07AtanDown ^ 2) = (q11EdgeS002G023082P07AtanDown * q11EdgeS002G023082P07AtanDown) := pow_two q11EdgeS002G023082P07AtanDown
  have hBridge10 : (q11EdgeS002G023082P07AtanDown ^ 2) = N3.frac (3221382506721562584361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (346905735224395853108878969007427242319579003496724688143942343771165678526176171615795447290507788715977801 : Int) * (3221382506721562584361 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1117516066933250984462056286055976347668675087121052552717811197873125997970345580108029007154357306542071845995649601902665770161 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P07AtanP5 * (q11EdgeS002G023082P07AtanDown ^ 2)) = N3.frac (1117516066933250984462056286055976347668675087121052552717811197873125997970345580108029007154357306542071845995649601902665770161) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1117516066933250984462056286055976347668675087121052552717811197873125997970345580108029007154357306542071845995649601902665770161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1117516066933250984462056286055976347668675087121052552717811197873125997970345580108029007154357306542071845995649601902665770161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082P07AtanP5 * (q11EdgeS002G023082P07AtanDown ^ 2)) = q11EdgeS002G023082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P07AtanDown ^ 2) 5 q11EdgeS002G023082P07AtanP5 q11EdgeS002G023082P07AtanP6 q11EdgeS002G023082P07AtanP5_exact hBridge19
def q11EdgeS002G023082P07AtanSeries : QI := ⟨((-1941644832770985423386866900069109327456134336370712306973946334289320687694379399629610885901809017626459292830276416617804006494218335258886044477761992101 : Rat) / (45045 * 2 ^ 507)), ((-1941644832753380448288617331748744138971724750285756330195352874053846839391203485357065086773713750870485792149676824060462171650803267899865340230211258971 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G023082P07AtanShifted : QI := ⟨((255773610938741163715421824198325249563872714861023866527396335640927677439519614758347966731203312814256335167478006472883431807648126849664105297225431401379030916189547 : Rat) / (4295825958251953125 * 2 ^ 507)), ((255773610940420104978238895882507579350297741119274806178347979806182305695783183479124880176104941258842233320368936921759853512814534326953773688048294165518427486630549 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS002G023082P07AtanPositive : QI := ⟨((2571542426469308524168852001073717818224095912925149822470062948742721155508404029974074088048978963951933746415697114641988830014984793725671198477309975383246821504109931 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2571542426470987465440668699218635115694526318205226885400531111521501775796056445110615793172289318307452072626987724824682493583342481927973695928259144759330015897137813 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS002G023082P07AtanValue : QI := ⟨((1570865641789 : Rat) / 1099511627776), ((1570865641791 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_063dba20a9d8fb19 : q11EdgeS002G023082P07AtanSeries.lo = N3.frac (-1941644832770985423386866900069109327456134336370712306973946334289320687694379399629610885901809017626459292830276416617804006494218335258886044477761992101) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G023082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cd33dcd1993d56a6 : q11EdgeS002G023082P07AtanSeries.hi = N3.frac (-1941644832753380448288617331748744138971724750285756330195352874053846839391203485357065086773713750870485792149676824060462171650803267899865340230211258971) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G023082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P07AtanSeries_exact : atser q11EdgeS002G023082P07AtanRatio = q11EdgeS002G023082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G023082P07AtanRatio q11EdgeS002G023082P07AtanDown q11EdgeS002G023082P07AtanUp q11EdgeS002G023082P07AtanH0 q11EdgeS002G023082P07AtanP6 q11EdgeS002G023082P07AtanSeries
    q11EdgeS002G023082P07AtanDown_exact q11EdgeS002G023082P07AtanUp_exact q11EdgeS002G023082P07AtanH0_exact q11EdgeS002G023082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P07AtanDown = N3.frac (-56757224269) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G023082P07AtanUp = N3.frac (-113514448537) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G023082P07AtanH0 = N3.frac (8706941554433801484688489907940369062441111359491406303166597634264570076229153310706694799129112631849424679904985006637) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_af4d754067d18c91
  have hBridge7 : q11EdgeS002G023082P07AtanP6 = N3.frac (1117516066933250984462056286055976347668675087121052552717811197873125997970345580108029007154357306542071845995649601902665770161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_55a006bfbe5c9e6f
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-56757224269 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56757224268 rfl
  have hBridge11 : q11EdgeS002G023082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-56757224269 : Int) * (8706941554433801484688489907940369062441111359491406303166597634264570076229153310706694799129112631849424679904985006637 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-494181834502074742180689791307914690755599422036257229327026786797639042697404480291763715593906951532838628795990771632778662473353 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G023082P07AtanDown * q11EdgeS002G023082P07AtanH0) = N3.frac (-494181834502074742180689791307914690755599422036257229327026786797639042697404480291763715593906951532838628795990771632778662473353) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G023082P07AtanDown) = N3.frac (56757224269) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-56757224269) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (56757224269 : Int) * (1117516066933250984462056286055976347668675087121052552717811197873125997970345580108029007154357306542071845995649601902665770161 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (63427110035141341178377962948580267052390507225822693285939755628484548074897342901624307606617263147967152647085914053530170225977485237309 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G023082P07AtanDown) * q11EdgeS002G023082P07AtanP6) = N3.frac (63427110035141341178377962948580267052390507225822693285939755628484548074897342901624307606617263147967152647085914053530170225977485237309) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (63427110035141341178377962948580267052390507225822693285939755628484548074897342901624307606617263147967152647085914053530170225977485237309 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (63427110035141341178377962948580267052390507225822693285939755628484548074897342901624307606617263147967152647085914053530170225977485237309 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G023082P07AtanDown) * q11EdgeS002G023082P07AtanP6) / (13 : Rat)) = N3.frac (63427110035141341178377962948580267052390507225822693285939755628484548074897342901624307606617263147967152647085914053530170225977485237309) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-494181834502074742180689791307914690755599422036257229327026786797639042697404480291763715593906951532838628795990771632778662473353 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (63427110035141341178377962948580267052390507225822693285939755628484548074897342901624307606617263147967152647085914053530170225977485237309 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1941644832770985423386866900069109327456134336370712306973946334289320687694379399629610885901809017626459292830276416617804006494218335258886044477761992101 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G023082P07AtanDown * q11EdgeS002G023082P07AtanH0) - (((-q11EdgeS002G023082P07AtanDown) * q11EdgeS002G023082P07AtanP6) / (13 : Rat))) = N3.frac (-1941644832770985423386866900069109327456134336370712306973946334289320687694379399629610885901809017626459292830276416617804006494218335258886044477761992101) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-494181834502074742180689791307914690755599422036257229327026786797639042697404480291763715593906951532838628795990771632778662473353 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (63427110035141341178377962948580267052390507225822693285939755628484548074897342901624307606617263147967152647085914053530170225977485237309 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1941644832770545873514323370574743168172900675120039240758871383024849125187874001711451847315500761174745435196661004249959701109827371179220020505067440731 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G023082P07AtanDown * q11EdgeS002G023082P07AtanH0) + (((-q11EdgeS002G023082P07AtanDown) * q11EdgeS002G023082P07AtanP6) / (13 : Rat))) = N3.frac (-1941644832770545873514323370574743168172900675120039240758871383024849125187874001711451847315500761174745435196661004249959701109827371179220020505067440731) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-113514448537 : Int) * 549755813888 - (-56757224269 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS002G023082P07AtanUp - q11EdgeS002G023082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-1941644832770545873514323370574743168172900675120039240758871383024849125187874001711451847315500761174745435196661004249959701109827371179220020505067440731 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1941644832753380448288617331748744138971724750285756330195352874053846839391203485357065086773713750870485792149676824060462171650803267899865340230211258971 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G023082P07AtanDown * q11EdgeS002G023082P07AtanH0) + (((-q11EdgeS002G023082P07AtanDown) * q11EdgeS002G023082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G023082P07AtanUp - q11EdgeS002G023082P07AtanDown)) = N3.frac (-1941644832753380448288617331748744138971724750285756330195352874053846839391203485357065086773713750870485792149676824060462171650803267899865340230211258971) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G023082P07AtanSeries.lo = N3.frac (-1941644832770985423386866900069109327456134336370712306973946334289320687694379399629610885901809017626459292830276416617804006494218335258886044477761992101) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_063dba20a9d8fb19
  have hBridge53 : q11EdgeS002G023082P07AtanSeries.hi = N3.frac (-1941644832753380448288617331748744138971724750285756330195352874053846839391203485357065086773713750870485792149676824060462171650803267899865340230211258971) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cd33dcd1993d56a6
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-1941644832770985423386866900069109327456134336370712306973946334289320687694379399629610885901809017626459292830276416617804006494218335258886044477761992101 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1941644832770985423386866900069109327456134336370712306973946334289320687694379399629610885901809017626459292830276416617804006494218335258886044477761992101 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G023082P07AtanDown * q11EdgeS002G023082P07AtanH0) - (((-q11EdgeS002G023082P07AtanDown) * q11EdgeS002G023082P07AtanP6) / (13 : Rat))) = q11EdgeS002G023082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-1941644832753380448288617331748744138971724750285756330195352874053846839391203485357065086773713750870485792149676824060462171650803267899865340230211258971 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1941644832753380448288617331748744138971724750285756330195352874053846839391203485357065086773713750870485792149676824060462171650803267899865340230211258971 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G023082P07AtanDown * q11EdgeS002G023082P07AtanH0) + (((-q11EdgeS002G023082P07AtanDown) * q11EdgeS002G023082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G023082P07AtanUp - q11EdgeS002G023082P07AtanDown)) = q11EdgeS002G023082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_a9fc1f13c3264ed4 : q11EdgeS002G023082P07AtanShifted.lo = N3.frac (255773610938741163715421824198325249563872714861023866527396335640927677439519614758347966731203312814256335167478006472883431807648126849664105297225431401379030916189547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G023082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b45fa42138bbbf66 : q11EdgeS002G023082P07AtanShifted.hi = N3.frac (255773610940420104978238895882507579350297741119274806178347979806182305695783183479124880176104941258842233320368936921759853512814534326953773688048294165518427486630549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G023082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P07AtanShifted_exact : atanS q11EdgeS002G023082P07AtanReduced = q11EdgeS002G023082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G023082P07AtanReduced q11EdgeS002G023082P07AtanRatio q11EdgeS002G023082P07AtanIndex q11EdgeS002G023082P07AtanSeries q11EdgeS002G023082P07AtanShifted
    q11EdgeS002G023082P07AtanIndex_exact q11EdgeS002G023082P07AtanRatio_exact q11EdgeS002G023082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G023082P07AtanSeries.lo = N3.frac (-1941644832770985423386866900069109327456134336370712306973946334289320687694379399629610885901809017626459292830276416617804006494218335258886044477761992101) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_063dba20a9d8fb19
  have hBridge9 : q11EdgeS002G023082P07AtanSeries.hi = N3.frac (-1941644832753380448288617331748744138971724750285756330195352874053846839391203485357065086773713750870485792149676824060462171650803267899865340230211258971) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cd33dcd1993d56a6
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1941644832770985423386866900069109327456134336370712306973946334289320687694379399629610885901809017626459292830276416617804006494218335258886044477761992101 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (255773610938741163715421824198325249563872714861023866527396335640927677439519614758347966731203312814256335167478006472883431807648126849664105297225431401379030916189547 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G023082P07AtanSeries.lo) = N3.frac (255773610938741163715421824198325249563872714861023866527396335640927677439519614758347966731203312814256335167478006472883431807648126849664105297225431401379030916189547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1941644832753380448288617331748744138971724750285756330195352874053846839391203485357065086773713750870485792149676824060462171650803267899865340230211258971 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (255773610940420104978238895882507579350297741119274806178347979806182305695783183479124880176104941258842233320368936921759853512814534326953773688048294165518427486630549 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G023082P07AtanSeries.hi) = N3.frac (255773610940420104978238895882507579350297741119274806178347979806182305695783183479124880176104941258842233320368936921759853512814534326953773688048294165518427486630549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G023082P07AtanShifted.lo = N3.frac (255773610938741163715421824198325249563872714861023866527396335640927677439519614758347966731203312814256335167478006472883431807648126849664105297225431401379030916189547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a9fc1f13c3264ed4
  have hBridge21 : q11EdgeS002G023082P07AtanShifted.hi = N3.frac (255773610940420104978238895882507579350297741119274806178347979806182305695783183479124880176104941258842233320368936921759853512814534326953773688048294165518427486630549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b45fa42138bbbf66
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (255773610938741163715421824198325249563872714861023866527396335640927677439519614758347966731203312814256335167478006472883431807648126849664105297225431401379030916189547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (255773610938741163715421824198325249563872714861023866527396335640927677439519614758347966731203312814256335167478006472883431807648126849664105297225431401379030916189547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G023082P07AtanSeries.lo) = q11EdgeS002G023082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (255773610940420104978238895882507579350297741119274806178347979806182305695783183479124880176104941258842233320368936921759853512814534326953773688048294165518427486630549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (255773610940420104978238895882507579350297741119274806178347979806182305695783183479124880176104941258842233320368936921759853512814534326953773688048294165518427486630549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G023082P07AtanSeries.hi) = q11EdgeS002G023082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G023082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_bf60877e1acee298 : q11EdgeS002G023082P07AtanPositive.lo = N3.frac (2571542426469308524168852001073717818224095912925149822470062948742721155508404029974074088048978963951933746415697114641988830014984793725671198477309975383246821504109931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G023082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b538649661e495b4 : q11EdgeS002G023082P07AtanPositive.hi = N3.frac (2571542426470987465440668699218635115694526318205226885400531111521501775796056445110615793172289318307452072626987724824682493583342481927973695928259144759330015897137813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G023082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P07AtanPositive_exact : atanP q11EdgeS002G023082P07AtanMagnitude = q11EdgeS002G023082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G023082P07AtanMagnitude q11EdgeS002G023082P07AtanReduced q11EdgeS002G023082P07AtanShifted q11EdgeS002G023082P07AtanPositive
    q11EdgeS002G023082P07AtanReduced_exact q11EdgeS002G023082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P07AtanMagnitude = N3.frac (795831336508099250323) (113856909318750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (113856909318750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113856909318749999999 rfl
  have hInt7 : (1 : Int) * 113856909318750000000 < (795831336508099250323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 681974427189349250322 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G023082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G023082P07AtanShifted.lo = N3.frac (255773610938741163715421824198325249563872714861023866527396335640927677439519614758347966731203312814256335167478006472883431807648126849664105297225431401379030916189547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a9fc1f13c3264ed4
  have hBridge24 : q11EdgeS002G023082P07AtanShifted.hi = N3.frac (255773610940420104978238895882507579350297741119274806178347979806182305695783183479124880176104941258842233320368936921759853512814534326953773688048294165518427486630549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b45fa42138bbbf66
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (255773610940420104978238895882507579350297741119274806178347979806182305695783183479124880176104941258842233320368936921759853512814534326953773688048294165518427486630549 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2571542426469308524168852001073717818224095912925149822470062948742721155508404029974074088048978963951933746415697114641988830014984793725671198477309975383246821504109931 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G023082P07AtanShifted.hi) = N3.frac (2571542426469308524168852001073717818224095912925149822470062948742721155508404029974074088048978963951933746415697114641988830014984793725671198477309975383246821504109931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (255773610938741163715421824198325249563872714861023866527396335640927677439519614758347966731203312814256335167478006472883431807648126849664105297225431401379030916189547 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2571542426470987465440668699218635115694526318205226885400531111521501775796056445110615793172289318307452072626987724824682493583342481927973695928259144759330015897137813 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G023082P07AtanShifted.lo) = N3.frac (2571542426470987465440668699218635115694526318205226885400531111521501775796056445110615793172289318307452072626987724824682493583342481927973695928259144759330015897137813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G023082P07AtanPositive.lo = N3.frac (2571542426469308524168852001073717818224095912925149822470062948742721155508404029974074088048978963951933746415697114641988830014984793725671198477309975383246821504109931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bf60877e1acee298
  have hBridge46 : q11EdgeS002G023082P07AtanPositive.hi = N3.frac (2571542426470987465440668699218635115694526318205226885400531111521501775796056445110615793172289318307452072626987724824682493583342481927973695928259144759330015897137813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b538649661e495b4
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2571542426469308524168852001073717818224095912925149822470062948742721155508404029974074088048978963951933746415697114641988830014984793725671198477309975383246821504109931 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2571542426469308524168852001073717818224095912925149822470062948742721155508404029974074088048978963951933746415697114641988830014984793725671198477309975383246821504109931 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G023082P07AtanShifted.hi) = q11EdgeS002G023082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2571542426470987465440668699218635115694526318205226885400531111521501775796056445110615793172289318307452072626987724824682493583342481927973695928259144759330015897137813 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2571542426470987465440668699218635115694526318205226885400531111521501775796056445110615793172289318307452072626987724824682493583342481927973695928259144759330015897137813 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G023082P07AtanShifted.lo) = q11EdgeS002G023082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G023082P07AtanValue_exact : atanI q11EdgeS002G023082P07AtanArgument = q11EdgeS002G023082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G023082P07AtanArgument q11EdgeS002G023082P07AtanMagnitude q11EdgeS002G023082P07AtanPositive q11EdgeS002G023082P07AtanValue
    q11EdgeS002G023082P07AtanMagnitude_exact q11EdgeS002G023082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P07AtanArgument = N3.frac (795831336508099250323) (113856909318750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (113856909318750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113856909318749999999 rfl
  have hInt7 : (0 : Int) * 113856909318750000000 ≤ (795831336508099250323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 795831336508099250323 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G023082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G023082P07AtanPositive.lo = N3.frac (2571542426469308524168852001073717818224095912925149822470062948742721155508404029974074088048978963951933746415697114641988830014984793725671198477309975383246821504109931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bf60877e1acee298
  have hBridge10 : q11EdgeS002G023082P07AtanPositive.hi = N3.frac (2571542426470987465440668699218635115694526318205226885400531111521501775796056445110615793172289318307452072626987724824682493583342481927973695928259144759330015897137813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b538649661e495b4
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1570865641789 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2571542426469308524168852001073717818224095912925149822470062948742721155508404029974074088048978963951933746415697114641988830014984793725671198477309975383246821504109931 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1573880000189767727980341238961084873585853228628322217953428890034999377740044955138793202597034093267273724571032609013635946542703160747861353130538151962030907857043456 rfl
  have hInt13 : (2571542426469308524168852001073717818224095912925149822470062948742721155508404029974074088048978963951933746415697114641988830014984793725671198477309975383246821504109931 : Int) * 1099511627776 < ((1570865641789 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 226045291957225808820734565404139782317450494076876188324340393117958957941700227047692409082901853496174648067223535988929865482558161640898211386837848037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS002G023082P07AtanPositive.lo) = N3.frac (1570865641789) 1099511627776 := root129_rdn_cert (1570865641789 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1570865641791 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2571542426470987465440668699218635115694526318205226885400531111521501775796056445110615793172289318307452072626987724824682493583342481927973695928259144759330015897137813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1619970158758259641194922717207602354503466151323362174316874811761717362534971272393874109988424407278931063690567238416940536835332001802313725545525542237953751030693887 rfl
  have hInt17 : (2571542426470987465440668699218635115694526318205226885400531111521501775796056445110615793172289318307452072626987724824682493583342481927973695928259144759330015897137813 : Int) * 1099511627776 ≤ (1570865641791 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 179955133388733895606153087157622301399837571381836231960894471391240973146773909792611501691511539484517308947688906585625275189929320586445838971850457762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS002G023082P07AtanPositive.hi) = N3.frac (1570865641791) 1099511627776 := root129_rup_cert (1570865641791 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G023082P07AtanValue.lo = N3.frac (1570865641789) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G023082P07AtanValue.hi = N3.frac (1570865641791) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1570865641789 : Int) * 1099511627776 = (1570865641789 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G023082P07AtanPositive.lo) = q11EdgeS002G023082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1570865641791 : Int) * 1099511627776 = (1570865641791 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G023082P07AtanPositive.hi) = q11EdgeS002G023082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G023082P07 : EV := ⟨⟨((-191345050795 : Rat) / 274877906944), ((-765380203177 : Rat) / 1099511627776)⟩, ⟨((269883877677 : Rat) / 1099511627776), ((539767755357 : Rat) / 2199023255552)⟩, ⟨((1570865641789 : Rat) / 1099511627776), ((1570865641791 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G023082P07AtU_exact : edge q11EdgeS002G023082P07U q11EdgeS002G023082Y = q11EdgeS002G023082P07 := by
  refine q11Edge082_exact q11EdgeS002G023082P07U q11EdgeS002G023082Y q11EdgeS002G023082P07LogArgument q11EdgeS002G023082P07AtanArgument q11EdgeS002G023082P07LogValue q11EdgeS002G023082P07AtanValue q11EdgeS002G023082P07
    q11EdgeS002G023082P07LogArgument_exact q11EdgeS002G023082P07AtanArgument_exact q11EdgeS002G023082P07LogValue_exact q11EdgeS002G023082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P07U = N3.frac (795831336508099250323) (628955194080850650625) := rfl
  have hBridge5 : q11EdgeS002G023082Y = N3.frac (182171054910000000) (1006328310529361041) := rfl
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
  have hInt17 : 0 < (628955194080850650625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 628955194080850650624 rfl
  have hInt18 : (0 : Int) * 628955194080850650625 ≤ (795831336508099250323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 795831336508099250323 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G023082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006328310529361041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006328310529361040 rfl
  have hInt22 : (0 : Int) * 1006328310529361041 ≤ (182171054910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 182171054910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G023082P07LogValue.lo = N3.frac (269883877677) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G023082P07LogValue.hi = N3.frac (539767755357) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (269883877677 : Int) * (1099511627776 : Int) = (269883877677 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P07LogValue.lo) = N3.frac (269883877677) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (539767755357 : Int) * (2199023255552 : Int) = (539767755357 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P07LogValue.hi) = N3.frac (539767755357) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G023082P07AtanValue.lo = N3.frac (1570865641789) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G023082P07AtanValue.hi = N3.frac (1570865641791) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((269883877677 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-829627750099 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P07LogValue.lo) - (1 : Rat)) = N3.frac (-829627750099) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (628955194080850650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (691543549242006099019442421760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (795831336508099250323 : Int) * (-829627750099 : Int) * (691543549242006099019442421760000 : Int) = (-660243761165494540136459089031977 : Int) * 628955194080850650625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G023082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P07LogValue.lo) - (1 : Rat))) = N3.frac (-660243761165494540136459089031977) (691543549242006099019442421760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8644294365525076237743030272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (182171054910000000 : Int) * (1570865641789 : Int) * (8644294365525076237743030272 : Int) = (2235673836613877419015546875 : Int) * 1006328310529361041 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G023082Y * q11EdgeS002G023082P07AtanValue.lo) = N3.frac (2235673836613877419015546875) (8644294365525076237743030272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (691543549242006099019442421760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8644294365525076237743030272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (691543549242006099019442421760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-660243761165494540136459089031977 : Int) * 8644294365525076237743030272 + (2235673836613877419015546875 : Int) * 691543549242006099019442421760000) * (691543549242006099019442421760000 : Int) = (-481389854236384346615215339031977 : Int) * 691543549242006099019442421760000 * 8644294365525076237743030272 := rfl
  have hBridge57 : ((q11EdgeS002G023082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082P07AtanValue.lo)) = N3.frac (-481389854236384346615215339031977) (691543549242006099019442421760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((539767755357 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1659255500195 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1659255500195) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (628955194080850650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (276617419696802439607776968704000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (795831336508099250323 : Int) * (-1659255500195 : Int) * (276617419696802439607776968704000 : Int) = (-264097504465720317252678776062597 : Int) * 628955194080850650625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G023082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P07LogValue.hi) - (1 : Rat))) = N3.frac (-264097504465720317252678776062597) (276617419696802439607776968704000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8644294365525076237743030272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (182171054910000000 : Int) * (1570865641791 : Int) * (8644294365525076237743030272 : Int) = (2235673836616723841748515625 : Int) * 1006328310529361041 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G023082Y * q11EdgeS002G023082P07AtanValue.hi) = N3.frac (2235673836616723841748515625) (8644294365525076237743030272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (276617419696802439607776968704000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8644294365525076237743030272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (276617419696802439607776968704000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-264097504465720317252678776062597 : Int) * 8644294365525076237743030272 + (2235673836616723841748515625 : Int) * 276617419696802439607776968704000) * (276617419696802439607776968704000 : Int) = (-192555941693985154316726276062597 : Int) * 276617419696802439607776968704000 * 8644294365525076237743030272 := rfl
  have hBridge77 : ((q11EdgeS002G023082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082P07AtanValue.hi)) = N3.frac (-192555941693985154316726276062597) (276617419696802439607776968704000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (691543549242006099019442421760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-765380203180 : Int) * 691543549242006099019442421760000 ≤ (-481389854236384346615215339031977 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 366640626638426189167313811406848 rfl
  have hInt80 : (-481389854236384346615215339031977 : Int) * 1099511627776 < ((-765380203180 : Int)+1) * 691543549242006099019442421760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 324902922603579909852128610353151 rfl
  have hBridge81 : (rdn ((q11EdgeS002G023082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082P07AtanValue.lo))) = N3.frac (-765380203180) 1099511627776 := root129_rdn_cert (-765380203180 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (276617419696802439607776968704000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-765380203177 : Int)-1) * 276617419696802439607776968704000 < (-192555941693985154316726276062597 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218586492764150078559695801417727 rfl
  have hInt84 : (-192555941693985154316726276062597 : Int) * 1099511627776 ≤ (-765380203177 : Int) * 276617419696802439607776968704000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58030926932652361048081167286272 rfl
  have hBridge85 : (rup ((q11EdgeS002G023082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082P07AtanValue.hi))) = N3.frac (-765380203177) 1099511627776 := root129_rup_cert (-765380203177 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G023082P07.g.lo = N3.frac (-191345050795) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-765380203180 : Int) * 274877906944 = (-191345050795 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G023082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082P07AtanValue.lo))) = q11EdgeS002G023082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G023082P07.g.hi = N3.frac (-765380203177) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-765380203177 : Int) * 1099511627776 = (-765380203177 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G023082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082P07AtanValue.hi))) = q11EdgeS002G023082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G023082P07.l.lo = N3.frac (269883877677) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (269883877677 : Int) * 1099511627776 = (269883877677 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P07LogValue.lo) = q11EdgeS002G023082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G023082P07.l.hi = N3.frac (539767755357) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (539767755357 : Int) * 2199023255552 = (539767755357 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P07LogValue.hi) = q11EdgeS002G023082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G023082P07.a.lo = N3.frac (1570865641789) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1570865641789 : Int) * 1099511627776 = (1570865641789 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G023082P07AtanValue.lo = q11EdgeS002G023082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G023082P07.a.hi = N3.frac (1570865641791) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1570865641791 : Int) * 1099511627776 = (1570865641791 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G023082P07AtanValue.hi = q11EdgeS002G023082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G023082P07_exact : edge (q11EdgeS002G023082X - pinnedEdge 7) q11EdgeS002G023082Y = q11EdgeS002G023082P07 := by
  rw [q11EdgeS002G023082P07U_exact]
  exact q11EdgeS002G023082P07AtU_exact

end Li2Lean.P0.Q11Data
end
