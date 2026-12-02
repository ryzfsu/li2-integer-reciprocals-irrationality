/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G032.Coordinates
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
def q11EdgeS003G032082P07U : Rat := ((192080205412423568507 : Rat) / 162632171100671605625)
def q11EdgeS003G032082P07LogArgument : Rat := ((42124296478315077194227673355048122209049 : Rat) / 26449223076918124571833895929115531640625)
def q11EdgeS003G032082P07AtanArgument : Rat := ((192080205412423568507 : Rat) / 72315220853125000000)
theorem q11EdgeS003G032082P07U_exact : q11EdgeS003G032082X - pinnedEdge 7 = q11EdgeS003G032082P07U := by
  have hBridge1 : q11EdgeS003G032082X = N3.frac (3000331183205432998681) (1301057368805372845000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (162632171100671605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3000331183205432998681 : Int) * 32 - (36 : Int) * 1301057368805372845000) * (162632171100671605625 : Int) = (192080205412423568507 : Int) * 1301057368805372845000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G032082X - pinnedEdge 7) = N3.frac (192080205412423568507) (162632171100671605625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G032082P07U = N3.frac (192080205412423568507) (162632171100671605625) := rfl
  have hInt9 : (162632171100671605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (162632171100671605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (192080205412423568507 : Int) * 162632171100671605625 = (192080205412423568507 : Int) * 162632171100671605625 := rfl
  have hBridge12 : (q11EdgeS003G032082X - pinnedEdge 7) = q11EdgeS003G032082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G032082P07LogArgument_exact : q11EdgeS003G032082P07U ^ 2 + q11EdgeS003G032082Y ^ 2 = q11EdgeS003G032082P07LogArgument := by
  have hBridge1 : q11EdgeS003G032082P07U = N3.frac (192080205412423568507) (162632171100671605625) := rfl
  have hInt2 : (162632171100671605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (162632171100671605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26449223076918124571833895929115531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (192080205412423568507 : Int) * (192080205412423568507 : Int) * (26449223076918124571833895929115531640625 : Int) = (36894805311278832341405407730048122209049 : Int) * 162632171100671605625 * 162632171100671605625 := rfl
  have hBridge6 : (q11EdgeS003G032082P07U * q11EdgeS003G032082P07U) = N3.frac (36894805311278832341405407730048122209049) (26449223076918124571833895929115531640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P07U ^ 2) = (q11EdgeS003G032082P07U * q11EdgeS003G032082P07U) := pow_two q11EdgeS003G032082P07U
  have hBridge8 : (q11EdgeS003G032082P07U ^ 2) = N3.frac (36894805311278832341405407730048122209049) (26449223076918124571833895929115531640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082Y = N3.frac (115704353365000000) (260211473761074569) := rfl
  have hInt10 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (67710011076910398903894773578535761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (115704353365000000 : Int) * (115704353365000000 : Int) * (67710011076910398903894773578535761 : Int) = (13387497387612786823225000000000000 : Int) * 260211473761074569 * 260211473761074569 := rfl
  have hBridge14 : (q11EdgeS003G032082Y * q11EdgeS003G032082Y) = N3.frac (13387497387612786823225000000000000) (67710011076910398903894773578535761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G032082Y ^ 2) = (q11EdgeS003G032082Y * q11EdgeS003G032082Y) := pow_two q11EdgeS003G032082Y
  have hBridge16 : (q11EdgeS003G032082Y ^ 2) = N3.frac (13387497387612786823225000000000000) (67710011076910398903894773578535761) := hBridge15.trans hBridge14
  have hInt17 : (26449223076918124571833895929115531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (67710011076910398903894773578535761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26449223076918124571833895929115531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((36894805311278832341405407730048122209049 : Int) * 67710011076910398903894773578535761 + (13387497387612786823225000000000000 : Int) * 26449223076918124571833895929115531640625) * (26449223076918124571833895929115531640625 : Int) = (42124296478315077194227673355048122209049 : Int) * 26449223076918124571833895929115531640625 * 67710011076910398903894773578535761 := rfl
  have hBridge21 : ((q11EdgeS003G032082P07U ^ 2) + (q11EdgeS003G032082Y ^ 2)) = N3.frac (42124296478315077194227673355048122209049) (26449223076918124571833895929115531640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G032082P07LogArgument = N3.frac (42124296478315077194227673355048122209049) (26449223076918124571833895929115531640625) := rfl
  have hInt23 : (26449223076918124571833895929115531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26449223076918124571833895929115531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42124296478315077194227673355048122209049 : Int) * 26449223076918124571833895929115531640625 = (42124296478315077194227673355048122209049 : Int) * 26449223076918124571833895929115531640625 := rfl
  have hBridge26 : ((q11EdgeS003G032082P07U ^ 2) + (q11EdgeS003G032082Y ^ 2)) = q11EdgeS003G032082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G032082P07AtanArgument_exact : q11EdgeS003G032082P07U / q11EdgeS003G032082Y = q11EdgeS003G032082P07AtanArgument := by
  have hBridge1 : q11EdgeS003G032082P07U = N3.frac (192080205412423568507) (162632171100671605625) := rfl
  have hBridge2 : q11EdgeS003G032082Y = N3.frac (115704353365000000) (260211473761074569) := rfl
  have hInt3 : (162632171100671605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (72315220853125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (115704353365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (192080205412423568507 : Int) * 260211473761074569 * (72315220853125000000 : Int) = (192080205412423568507 : Int) * 162632171100671605625 * (115704353365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G032082P07U / q11EdgeS003G032082Y) = N3.frac (192080205412423568507) (72315220853125000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G032082P07AtanArgument = N3.frac (192080205412423568507) (72315220853125000000) := rfl
  have hInt10 : (72315220853125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (72315220853125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (192080205412423568507 : Int) * 72315220853125000000 = (192080205412423568507 : Int) * 72315220853125000000 := rfl
  have hBridge13 : (q11EdgeS003G032082P07U / q11EdgeS003G032082Y) = q11EdgeS003G032082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G032082P07LogK : Int := 1
def q11EdgeS003G032082P07LogDown : Rat := ((437783688911 : Rat) / 549755813888)
def q11EdgeS003G032082P07LogUp : Rat := ((875567377823 : Rat) / 1099511627776)
def q11EdgeS003G032082P07LogY : Rat := ((-111972124977 : Rat) / 987539502799)
theorem q11EdgeS003G032082P07LogK_exact : logRed q11EdgeS003G032082P07LogArgument = q11EdgeS003G032082P07LogK := by
  have hBridge1 : q11EdgeS003G032082P07LogArgument = N3.frac (42124296478315077194227673355048122209049) (26449223076918124571833895929115531640625) := rfl
  have hInt2 : (26449223076918124571833895929115531640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-342011069188714448046875311049407361551 : Int) * 42124296478315077194227673355048122209049 + (544703170882312568376199428799583951352 : Int) * 26449223076918124571833895929115531640625 = 1 := rfl
  have hBridge4 : q11EdgeS003G032082P07LogArgument.num = (42124296478315077194227673355048122209049 : Int) ∧ q11EdgeS003G032082P07LogArgument.den = (26449223076918124571833895929115531640625 : Nat) := N3.canonical hInt2 (-342011069188714448046875311049407361551) (544703170882312568376199428799583951352) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 42124296478315077194227673355048122209049 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (42124296478315077194227673355048122209049 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 42124296478315077194227673355048122209049 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 26449223076918124571833895929115531640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (26449223076918124571833895929115531640625 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 26449223076918124571833895929115531640625 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (26449223076918124571833895929115531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26449223076918124571833895929115531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42124296478315077194227673355048122209049 : Int) * 1 * (26449223076918124571833895929115531640625 : Int) = (42124296478315077194227673355048122209049 : Int) * 26449223076918124571833895929115531640625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G032082P07LogArgument / pow2z (0 : Int)) = N3.frac (42124296478315077194227673355048122209049) (26449223076918124571833895929115531640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (26449223076918124571833895929115531640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26449223076918124571833895929115531640624 rfl
  have hInt41 : (4 : Int) * 26449223076918124571833895929115531640625 < (42124296478315077194227673355048122209049 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20575997127272733295347436348682240064646 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G032082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (134 : Int) - 134 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G032082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G032082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 42124296478315077194227673355048122209049 : Int) - (Nat.log2 26449223076918124571833895929115531640625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G032082P07LogArgument (0) he hBridge42
theorem q11EdgeS003G032082P07LogDown_exact : rdn (q11EdgeS003G032082P07LogArgument / pow2z q11EdgeS003G032082P07LogK) = q11EdgeS003G032082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G032082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G032082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G032082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P07LogArgument = N3.frac (42124296478315077194227673355048122209049) (26449223076918124571833895929115531640625) := rfl
  have hInt10 : (26449223076918124571833895929115531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (52898446153836249143667791858231063281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42124296478315077194227673355048122209049 : Int) * 1 * (52898446153836249143667791858231063281250 : Int) = (42124296478315077194227673355048122209049 : Int) * 26449223076918124571833895929115531640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P07LogArgument / pow2z q11EdgeS003G032082P07LogK) = N3.frac (42124296478315077194227673355048122209049) (52898446153836249143667791858231063281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (52898446153836249143667791858231063281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (875567377822 : Int) * 52898446153836249143667791858231063281250 ≤ (42124296478315077194227673355048122209049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18368922935262568965931192332633148507524 rfl
  have hInt18 : (42124296478315077194227673355048122209049 : Int) * 1099511627776 < ((875567377822 : Int)+1) * 52898446153836249143667791858231063281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34529523218573680177736599525597914773725 rfl
  have hBridge19 : (rdn (q11EdgeS003G032082P07LogArgument / pow2z q11EdgeS003G032082P07LogK)) = N3.frac (875567377822) 1099511627776 := root129_rdn_cert (875567377822 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G032082P07LogDown = N3.frac (437783688911) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (875567377822 : Int) * 549755813888 = (437783688911 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G032082P07LogArgument / pow2z q11EdgeS003G032082P07LogK)) = q11EdgeS003G032082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G032082P07LogUp_exact : rup (q11EdgeS003G032082P07LogArgument / pow2z q11EdgeS003G032082P07LogK) = q11EdgeS003G032082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G032082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G032082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G032082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P07LogArgument = N3.frac (42124296478315077194227673355048122209049) (26449223076918124571833895929115531640625) := rfl
  have hInt10 : (26449223076918124571833895929115531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (52898446153836249143667791858231063281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42124296478315077194227673355048122209049 : Int) * 1 * (52898446153836249143667791858231063281250 : Int) = (42124296478315077194227673355048122209049 : Int) * 26449223076918124571833895929115531640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P07LogArgument / pow2z q11EdgeS003G032082P07LogK) = N3.frac (42124296478315077194227673355048122209049) (52898446153836249143667791858231063281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (52898446153836249143667791858231063281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((875567377823 : Int)-1) * 52898446153836249143667791858231063281250 < (42124296478315077194227673355048122209049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18368922935262568965931192332633148507523 rfl
  have hInt18 : (42124296478315077194227673355048122209049 : Int) * 1099511627776 ≤ (875567377823 : Int) * 52898446153836249143667791858231063281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34529523218573680177736599525597914773726 rfl
  have hBridge19 : (rup (q11EdgeS003G032082P07LogArgument / pow2z q11EdgeS003G032082P07LogK)) = N3.frac (875567377823) 1099511627776 := root129_rup_cert (875567377823 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G032082P07LogUp = N3.frac (875567377823) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (875567377823 : Int) * 1099511627776 = (875567377823 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G032082P07LogArgument / pow2z q11EdgeS003G032082P07LogK)) = q11EdgeS003G032082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G032082P07LogY_exact : logCoordinate q11EdgeS003G032082P07LogDown = q11EdgeS003G032082P07LogY := by
  have hBridge1 : q11EdgeS003G032082P07LogDown = N3.frac (437783688911) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((437783688911 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-111972124977 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G032082P07LogDown - (1 : Rat)) = N3.frac (-111972124977) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((437783688911 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (987539502799 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G032082P07LogDown + (1 : Rat)) = N3.frac (987539502799) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (987539502799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (987539502799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-111972124977 : Int) * 549755813888 * (987539502799 : Int) = (-111972124977 : Int) * 549755813888 * (987539502799 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G032082P07LogDown - (1 : Rat)) / (q11EdgeS003G032082P07LogDown + (1 : Rat))) = N3.frac (-111972124977) (987539502799) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G032082P07LogDown = ((q11EdgeS003G032082P07LogDown - (1 : Rat)) / (q11EdgeS003G032082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G032082P07LogDown = N3.frac (-111972124977) (987539502799) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G032082P07LogY = N3.frac (-111972124977) (987539502799) := rfl
  have hInt23 : (987539502799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (987539502799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-111972124977 : Int) * 987539502799 = (-111972124977 : Int) * 987539502799 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G032082P07LogDown = q11EdgeS003G032082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G032082P07LogH0 : Rat := ((341096346752166096427245716895197911869392440949901970525871141722832041140639971940453902228697511302325592218038861708172 : Rat) / 339629573018939899900594948216664414014756897306486052949156103668272056651050038717160188477888227719647130909626342220385)
def q11EdgeS003G032082P07LogH1 : Rat := ((350965589757893453449617685680533296490001651709514459141709357079226363271836493820373332072293409 : Rat) / 1044763038820142912560905637993625143547863145291685501433019686599239017266846482427418301179729155)
def q11EdgeS003G032082P07LogH2 : Rat := ((72082099263471443340526591395432321719128553597437377227185882868573843552 : Rat) / 357098142603549236350195976069161741278220160850233827937963816018624532385)
def q11EdgeS003G032082P07LogH3 : Rat := ((10567611971037750312962394388911277667744005654135 : Rat) / 73233304804645180993691852129618670307305839217677)
def q11EdgeS003G032082P07LogH4 : Rat := ((10840416776420241582433172 : Rat) / 96548192689261116754605699)
def q11EdgeS003G032082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G032082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G032082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G032082P07LogP1 : Rat := ((12537756771864907250529 : Rat) / 975234269588496128834401)
def q11EdgeS003G032082P07LogP2 : Rat := ((157195344870444339914961990715735634370779841 : Rat) / 951081880579807545372621456228813900094881028801)
def q11EdgeS003G032082P07LogP3 : Rat := ((1970876999655053034075294221054233651137712608387314234216889785889 : Rat) / 927527643126101912597911626153666860462909508701906046592113807840583201)
def q11EdgeS003G032082P07LogP4 : Rat := ((24710376448937931649244110644963630790466648080260788415419938654629825282586078491985281 : Rat) / 904556743567223300918533019907900557184297095490636797777506222163843304992940677426336191497601)
def q11EdgeS003G032082P07LogP5 : Rat := ((309812689658002672048033006295689793150998654006147446897202691301160396243992323504667101701362822952447463649 : Rat) / 882154735114129610131415449913414062375991941055807929738067801735771575717013087577039450591917474596486054310717772001)
def q11EdgeS003G032082P07LogP6 : Rat := ((3884356147769303917397415706318069841092370005855180409126802743180179169999663505915277983613811277631687335639085267274976263520321 : Rat) / 860307528763061468555367647018066900672256197577676279093645164269678271699706172564677614096434311310390183653324083331341580195292531803406401)
theorem q11EdgeS003G032082P07LogH6_exact : hsum (q11EdgeS003G032082P07LogY ^ 2) 6 0 = q11EdgeS003G032082P07LogH6 := by
  have hBridge1 : q11EdgeS003G032082P07LogY = N3.frac (-111972124977) (987539502799) := rfl
  have hInt2 : (987539502799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (987539502799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (975234269588496128834401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-111972124977 : Int) * (-111972124977 : Int) * (975234269588496128834401 : Int) = (12537756771864907250529 : Int) * 987539502799 * 987539502799 := rfl
  have hBridge6 : (q11EdgeS003G032082P07LogY * q11EdgeS003G032082P07LogY) = N3.frac (12537756771864907250529) (975234269588496128834401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P07LogY ^ 2) = (q11EdgeS003G032082P07LogY * q11EdgeS003G032082P07LogY) := pow_two q11EdgeS003G032082P07LogY
  have hBridge8 : (q11EdgeS003G032082P07LogY ^ 2) = N3.frac (12537756771864907250529) (975234269588496128834401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G032082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G032082P07LogH5_exact : hsum (q11EdgeS003G032082P07LogY ^ 2) 5 1 = q11EdgeS003G032082P07LogH5 := by
  have hBridge1 : q11EdgeS003G032082P07LogY = N3.frac (-111972124977) (987539502799) := rfl
  have hInt2 : (987539502799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (987539502799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (975234269588496128834401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-111972124977 : Int) * (-111972124977 : Int) * (975234269588496128834401 : Int) = (12537756771864907250529 : Int) * 987539502799 * 987539502799 := rfl
  have hBridge6 : (q11EdgeS003G032082P07LogY * q11EdgeS003G032082P07LogY) = N3.frac (12537756771864907250529) (975234269588496128834401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P07LogY ^ 2) = (q11EdgeS003G032082P07LogY * q11EdgeS003G032082P07LogY) := pow_two q11EdgeS003G032082P07LogY
  have hBridge8 : (q11EdgeS003G032082P07LogY ^ 2) = N3.frac (12537756771864907250529) (975234269588496128834401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (975234269588496128834401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12537756771864907250529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 975234269588496128834401 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G032082P07LogY ^ 2) * q11EdgeS003G032082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G032082P07LogY ^ 2) * q11EdgeS003G032082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G032082P07LogY ^ 2) * q11EdgeS003G032082P07LogH6)) = q11EdgeS003G032082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082P07LogY ^ 2) 5 0 q11EdgeS003G032082P07LogH6 q11EdgeS003G032082P07LogH5 q11EdgeS003G032082P07LogH6_exact hBridge32
theorem q11EdgeS003G032082P07LogH4_exact : hsum (q11EdgeS003G032082P07LogY ^ 2) 4 2 = q11EdgeS003G032082P07LogH4 := by
  have hBridge1 : q11EdgeS003G032082P07LogY = N3.frac (-111972124977) (987539502799) := rfl
  have hInt2 : (987539502799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (987539502799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (975234269588496128834401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-111972124977 : Int) * (-111972124977 : Int) * (975234269588496128834401 : Int) = (12537756771864907250529 : Int) * 987539502799 * 987539502799 := rfl
  have hBridge6 : (q11EdgeS003G032082P07LogY * q11EdgeS003G032082P07LogY) = N3.frac (12537756771864907250529) (975234269588496128834401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P07LogY ^ 2) = (q11EdgeS003G032082P07LogY * q11EdgeS003G032082P07LogY) := pow_two q11EdgeS003G032082P07LogY
  have hBridge8 : (q11EdgeS003G032082P07LogY ^ 2) = N3.frac (12537756771864907250529) (975234269588496128834401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P07LogH4 = N3.frac (10840416776420241582433172) (96548192689261116754605699) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (975234269588496128834401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10727576965473457417178411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12537756771864907250529 : Int) * (1 : Int) * (10727576965473457417178411 : Int) = (12537756771864907250529 : Int) * 975234269588496128834401 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G032082P07LogY ^ 2) * q11EdgeS003G032082P07LogH5) = N3.frac (12537756771864907250529) (10727576965473457417178411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10727576965473457417178411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (96548192689261116754605699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10727576965473457417178411 + (12537756771864907250529 : Int) * 9) * (96548192689261116754605699 : Int) = (10840416776420241582433172 : Int) * 9 * 10727576965473457417178411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G032082P07LogY ^ 2) * q11EdgeS003G032082P07LogH5)) = N3.frac (10840416776420241582433172) (96548192689261116754605699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (96548192689261116754605699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (96548192689261116754605699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10840416776420241582433172 : Int) * 96548192689261116754605699 = (10840416776420241582433172 : Int) * 96548192689261116754605699 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G032082P07LogY ^ 2) * q11EdgeS003G032082P07LogH5)) = q11EdgeS003G032082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082P07LogY ^ 2) 4 1 q11EdgeS003G032082P07LogH5 q11EdgeS003G032082P07LogH4 q11EdgeS003G032082P07LogH5_exact hBridge32
theorem q11EdgeS003G032082P07LogH3_exact : hsum (q11EdgeS003G032082P07LogY ^ 2) 3 3 = q11EdgeS003G032082P07LogH3 := by
  have hBridge1 : q11EdgeS003G032082P07LogY = N3.frac (-111972124977) (987539502799) := rfl
  have hInt2 : (987539502799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (987539502799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (975234269588496128834401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-111972124977 : Int) * (-111972124977 : Int) * (975234269588496128834401 : Int) = (12537756771864907250529 : Int) * 987539502799 * 987539502799 := rfl
  have hBridge6 : (q11EdgeS003G032082P07LogY * q11EdgeS003G032082P07LogY) = N3.frac (12537756771864907250529) (975234269588496128834401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P07LogY ^ 2) = (q11EdgeS003G032082P07LogY * q11EdgeS003G032082P07LogY) := pow_two q11EdgeS003G032082P07LogY
  have hBridge8 : (q11EdgeS003G032082P07LogY ^ 2) = N3.frac (12537756771864907250529) (975234269588496128834401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P07LogH3 = N3.frac (10567611971037750312962394388911277667744005654135) (73233304804645180993691852129618670307305839217677) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082P07LogH4 = N3.frac (10840416776420241582433172) (96548192689261116754605699) := rfl
  have hInt19 : (975234269588496128834401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (96548192689261116754605699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10461900686377882999098836018516952901043691316811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12537756771864907250529 : Int) * (10840416776420241582433172 : Int) * (10461900686377882999098836018516952901043691316811 : Int) = (15101612094266759123365481484903538100044905332 : Int) * 975234269588496128834401 * 96548192689261116754605699 := rfl
  have hBridge23 : ((q11EdgeS003G032082P07LogY ^ 2) * q11EdgeS003G032082P07LogH4) = N3.frac (15101612094266759123365481484903538100044905332) (10461900686377882999098836018516952901043691316811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10461900686377882999098836018516952901043691316811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (73233304804645180993691852129618670307305839217677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10461900686377882999098836018516952901043691316811 + (15101612094266759123365481484903538100044905332 : Int) * 7) * (73233304804645180993691852129618670307305839217677 : Int) = (10567611971037750312962394388911277667744005654135 : Int) * 7 * 10461900686377882999098836018516952901043691316811 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G032082P07LogY ^ 2) * q11EdgeS003G032082P07LogH4)) = N3.frac (10567611971037750312962394388911277667744005654135) (73233304804645180993691852129618670307305839217677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (73233304804645180993691852129618670307305839217677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (73233304804645180993691852129618670307305839217677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10567611971037750312962394388911277667744005654135 : Int) * 73233304804645180993691852129618670307305839217677 = (10567611971037750312962394388911277667744005654135 : Int) * 73233304804645180993691852129618670307305839217677 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G032082P07LogY ^ 2) * q11EdgeS003G032082P07LogH4)) = q11EdgeS003G032082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082P07LogY ^ 2) 3 2 q11EdgeS003G032082P07LogH4 q11EdgeS003G032082P07LogH3 q11EdgeS003G032082P07LogH4_exact hBridge32
theorem q11EdgeS003G032082P07LogH2_exact : hsum (q11EdgeS003G032082P07LogY ^ 2) 2 4 = q11EdgeS003G032082P07LogH2 := by
  have hBridge1 : q11EdgeS003G032082P07LogY = N3.frac (-111972124977) (987539502799) := rfl
  have hInt2 : (987539502799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (987539502799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (975234269588496128834401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-111972124977 : Int) * (-111972124977 : Int) * (975234269588496128834401 : Int) = (12537756771864907250529 : Int) * 987539502799 * 987539502799 := rfl
  have hBridge6 : (q11EdgeS003G032082P07LogY * q11EdgeS003G032082P07LogY) = N3.frac (12537756771864907250529) (975234269588496128834401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P07LogY ^ 2) = (q11EdgeS003G032082P07LogY * q11EdgeS003G032082P07LogY) := pow_two q11EdgeS003G032082P07LogY
  have hBridge8 : (q11EdgeS003G032082P07LogY ^ 2) = N3.frac (12537756771864907250529) (975234269588496128834401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P07LogH2 = N3.frac (72082099263471443340526591395432321719128553597437377227185882868573843552) (357098142603549236350195976069161741278220160850233827937963816018624532385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082P07LogH3 = N3.frac (10567611971037750312962394388911277667744005654135) (73233304804645180993691852129618670307305839217677) := rfl
  have hInt19 : (975234269588496128834401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (73233304804645180993691852129618670307305839217677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71419628520709847270039195213832348255644032170046765587592763203724906477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12537756771864907250529 : Int) * (10567611971037750312962394388911277667744005654135 : Int) * (71419628520709847270039195213832348255644032170046765587592763203724906477 : Int) = (132494148552319214097479236319994692696904285478122327918623932969787415 : Int) * 975234269588496128834401 * 73233304804645180993691852129618670307305839217677 := rfl
  have hBridge23 : ((q11EdgeS003G032082P07LogY ^ 2) * q11EdgeS003G032082P07LogH3) = N3.frac (132494148552319214097479236319994692696904285478122327918623932969787415) (71419628520709847270039195213832348255644032170046765587592763203724906477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71419628520709847270039195213832348255644032170046765587592763203724906477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (357098142603549236350195976069161741278220160850233827937963816018624532385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 71419628520709847270039195213832348255644032170046765587592763203724906477 + (132494148552319214097479236319994692696904285478122327918623932969787415 : Int) * 5) * (357098142603549236350195976069161741278220160850233827937963816018624532385 : Int) = (72082099263471443340526591395432321719128553597437377227185882868573843552 : Int) * 5 * 71419628520709847270039195213832348255644032170046765587592763203724906477 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G032082P07LogY ^ 2) * q11EdgeS003G032082P07LogH3)) = N3.frac (72082099263471443340526591395432321719128553597437377227185882868573843552) (357098142603549236350195976069161741278220160850233827937963816018624532385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (357098142603549236350195976069161741278220160850233827937963816018624532385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (357098142603549236350195976069161741278220160850233827937963816018624532385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (72082099263471443340526591395432321719128553597437377227185882868573843552 : Int) * 357098142603549236350195976069161741278220160850233827937963816018624532385 = (72082099263471443340526591395432321719128553597437377227185882868573843552 : Int) * 357098142603549236350195976069161741278220160850233827937963816018624532385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G032082P07LogY ^ 2) * q11EdgeS003G032082P07LogH3)) = q11EdgeS003G032082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082P07LogY ^ 2) 2 3 q11EdgeS003G032082P07LogH3 q11EdgeS003G032082P07LogH2 q11EdgeS003G032082P07LogH3_exact hBridge32
theorem q11EdgeS003G032082P07LogH1_exact : hsum (q11EdgeS003G032082P07LogY ^ 2) 1 5 = q11EdgeS003G032082P07LogH1 := by
  have hBridge1 : q11EdgeS003G032082P07LogY = N3.frac (-111972124977) (987539502799) := rfl
  have hInt2 : (987539502799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (987539502799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (975234269588496128834401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-111972124977 : Int) * (-111972124977 : Int) * (975234269588496128834401 : Int) = (12537756771864907250529 : Int) * 987539502799 * 987539502799 := rfl
  have hBridge6 : (q11EdgeS003G032082P07LogY * q11EdgeS003G032082P07LogY) = N3.frac (12537756771864907250529) (975234269588496128834401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P07LogY ^ 2) = (q11EdgeS003G032082P07LogY * q11EdgeS003G032082P07LogY) := pow_two q11EdgeS003G032082P07LogY
  have hBridge8 : (q11EdgeS003G032082P07LogY ^ 2) = N3.frac (12537756771864907250529) (975234269588496128834401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P07LogH1 = N3.frac (350965589757893453449617685680533296490001651709514459141709357079226363271836493820373332072293409) (1044763038820142912560905637993625143547863145291685501433019686599239017266846482427418301179729155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082P07LogH2 = N3.frac (72082099263471443340526591395432321719128553597437377227185882868573843552) (357098142603549236350195976069161741278220160850233827937963816018624532385) := rfl
  have hInt19 : (975234269588496128834401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (357098142603549236350195976069161741278220160850233827937963816018624532385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (348254346273380970853635212664541714515954381763895167144339895533079672422282160809139433726576385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12537756771864907250529 : Int) * (72082099263471443340526591395432321719128553597437377227185882868573843552 : Int) * (348254346273380970853635212664541714515954381763895167144339895533079672422282160809139433726576385 : Int) = (903747828170827531994157671997193991349089981873097332456487182048896949851444337077966115239008 : Int) * 975234269588496128834401 * 357098142603549236350195976069161741278220160850233827937963816018624532385 := rfl
  have hBridge23 : ((q11EdgeS003G032082P07LogY ^ 2) * q11EdgeS003G032082P07LogH2) = N3.frac (903747828170827531994157671997193991349089981873097332456487182048896949851444337077966115239008) (348254346273380970853635212664541714515954381763895167144339895533079672422282160809139433726576385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (348254346273380970853635212664541714515954381763895167144339895533079672422282160809139433726576385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1044763038820142912560905637993625143547863145291685501433019686599239017266846482427418301179729155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 348254346273380970853635212664541714515954381763895167144339895533079672422282160809139433726576385 + (903747828170827531994157671997193991349089981873097332456487182048896949851444337077966115239008 : Int) * 3) * (1044763038820142912560905637993625143547863145291685501433019686599239017266846482427418301179729155 : Int) = (350965589757893453449617685680533296490001651709514459141709357079226363271836493820373332072293409 : Int) * 3 * 348254346273380970853635212664541714515954381763895167144339895533079672422282160809139433726576385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G032082P07LogY ^ 2) * q11EdgeS003G032082P07LogH2)) = N3.frac (350965589757893453449617685680533296490001651709514459141709357079226363271836493820373332072293409) (1044763038820142912560905637993625143547863145291685501433019686599239017266846482427418301179729155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1044763038820142912560905637993625143547863145291685501433019686599239017266846482427418301179729155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1044763038820142912560905637993625143547863145291685501433019686599239017266846482427418301179729155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (350965589757893453449617685680533296490001651709514459141709357079226363271836493820373332072293409 : Int) * 1044763038820142912560905637993625143547863145291685501433019686599239017266846482427418301179729155 = (350965589757893453449617685680533296490001651709514459141709357079226363271836493820373332072293409 : Int) * 1044763038820142912560905637993625143547863145291685501433019686599239017266846482427418301179729155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G032082P07LogY ^ 2) * q11EdgeS003G032082P07LogH2)) = q11EdgeS003G032082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082P07LogY ^ 2) 1 4 q11EdgeS003G032082P07LogH2 q11EdgeS003G032082P07LogH1 q11EdgeS003G032082P07LogH2_exact hBridge32
theorem q11EdgeS003G032082P07LogH0_exact : hsum (q11EdgeS003G032082P07LogY ^ 2) 0 6 = q11EdgeS003G032082P07LogH0 := by
  have hBridge1 : q11EdgeS003G032082P07LogY = N3.frac (-111972124977) (987539502799) := rfl
  have hInt2 : (987539502799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (987539502799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (975234269588496128834401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-111972124977 : Int) * (-111972124977 : Int) * (975234269588496128834401 : Int) = (12537756771864907250529 : Int) * 987539502799 * 987539502799 := rfl
  have hBridge6 : (q11EdgeS003G032082P07LogY * q11EdgeS003G032082P07LogY) = N3.frac (12537756771864907250529) (975234269588496128834401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P07LogY ^ 2) = (q11EdgeS003G032082P07LogY * q11EdgeS003G032082P07LogY) := pow_two q11EdgeS003G032082P07LogY
  have hBridge8 : (q11EdgeS003G032082P07LogY ^ 2) = N3.frac (12537756771864907250529) (975234269588496128834401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P07LogH0 = N3.frac (341096346752166096427245716895197911869392440949901970525871141722832041140639971940453902228697511302325592218038861708172) (339629573018939899900594948216664414014756897306486052949156103668272056651050038717160188477888227719647130909626342220385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082P07LogH1 = N3.frac (350965589757893453449617685680533296490001651709514459141709357079226363271836493820373332072293409) (1044763038820142912560905637993625143547863145291685501433019686599239017266846482427418301179729155) := rfl
  have hInt19 : (975234269588496128834401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1044763038820142912560905637993625143547863145291685501433019686599239017266846482427418301179729155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (339629573018939899900594948216664414014756897306486052949156103668272056651050038717160188477888227719647130909626342220385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12537756771864907250529 : Int) * (350965589757893453449617685680533296490001651709514459141709357079226363271836493820373332072293409 : Int) * (339629573018939899900594948216664414014756897306486052949156103668272056651050038717160188477888227719647130909626342220385 : Int) = (1466773733226196526650768678533497854635543643415917576715038054559984489589933223293713750809283582678461308412519487787 : Int) * 975234269588496128834401 * 1044763038820142912560905637993625143547863145291685501433019686599239017266846482427418301179729155 := rfl
  have hBridge23 : ((q11EdgeS003G032082P07LogY ^ 2) * q11EdgeS003G032082P07LogH1) = N3.frac (1466773733226196526650768678533497854635543643415917576715038054559984489589933223293713750809283582678461308412519487787) (339629573018939899900594948216664414014756897306486052949156103668272056651050038717160188477888227719647130909626342220385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (339629573018939899900594948216664414014756897306486052949156103668272056651050038717160188477888227719647130909626342220385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (339629573018939899900594948216664414014756897306486052949156103668272056651050038717160188477888227719647130909626342220385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 339629573018939899900594948216664414014756897306486052949156103668272056651050038717160188477888227719647130909626342220385 + (1466773733226196526650768678533497854635543643415917576715038054559984489589933223293713750809283582678461308412519487787 : Int) * 1) * (339629573018939899900594948216664414014756897306486052949156103668272056651050038717160188477888227719647130909626342220385 : Int) = (341096346752166096427245716895197911869392440949901970525871141722832041140639971940453902228697511302325592218038861708172 : Int) * 1 * 339629573018939899900594948216664414014756897306486052949156103668272056651050038717160188477888227719647130909626342220385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G032082P07LogY ^ 2) * q11EdgeS003G032082P07LogH1)) = N3.frac (341096346752166096427245716895197911869392440949901970525871141722832041140639971940453902228697511302325592218038861708172) (339629573018939899900594948216664414014756897306486052949156103668272056651050038717160188477888227719647130909626342220385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (339629573018939899900594948216664414014756897306486052949156103668272056651050038717160188477888227719647130909626342220385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (339629573018939899900594948216664414014756897306486052949156103668272056651050038717160188477888227719647130909626342220385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (341096346752166096427245716895197911869392440949901970525871141722832041140639971940453902228697511302325592218038861708172 : Int) * 339629573018939899900594948216664414014756897306486052949156103668272056651050038717160188477888227719647130909626342220385 = (341096346752166096427245716895197911869392440949901970525871141722832041140639971940453902228697511302325592218038861708172 : Int) * 339629573018939899900594948216664414014756897306486052949156103668272056651050038717160188477888227719647130909626342220385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G032082P07LogY ^ 2) * q11EdgeS003G032082P07LogH1)) = q11EdgeS003G032082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082P07LogY ^ 2) 0 5 q11EdgeS003G032082P07LogH1 q11EdgeS003G032082P07LogH0 q11EdgeS003G032082P07LogH1_exact hBridge32
theorem q11EdgeS003G032082P07LogP0_exact : (q11EdgeS003G032082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G032082P07LogP0 := by
  have hBridge1 : q11EdgeS003G032082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G032082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G032082P07LogP1_exact : (q11EdgeS003G032082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G032082P07LogP1 := by
  have hBridge1 : q11EdgeS003G032082P07LogP1 = N3.frac (12537756771864907250529) (975234269588496128834401) := rfl
  have hBridge2 : q11EdgeS003G032082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G032082P07LogY = N3.frac (-111972124977) (987539502799) := rfl
  have hInt4 : (987539502799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (987539502799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (975234269588496128834401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-111972124977 : Int) * (-111972124977 : Int) * (975234269588496128834401 : Int) = (12537756771864907250529 : Int) * 987539502799 * 987539502799 := rfl
  have hBridge8 : (q11EdgeS003G032082P07LogY * q11EdgeS003G032082P07LogY) = N3.frac (12537756771864907250529) (975234269588496128834401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P07LogY ^ 2) = (q11EdgeS003G032082P07LogY * q11EdgeS003G032082P07LogY) := pow_two q11EdgeS003G032082P07LogY
  have hBridge10 : (q11EdgeS003G032082P07LogY ^ 2) = N3.frac (12537756771864907250529) (975234269588496128834401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (975234269588496128834401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (975234269588496128834401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (12537756771864907250529 : Int) * (975234269588496128834401 : Int) = (12537756771864907250529 : Int) * 1 * 975234269588496128834401 := rfl
  have hBridge15 : (q11EdgeS003G032082P07LogP0 * (q11EdgeS003G032082P07LogY ^ 2)) = N3.frac (12537756771864907250529) (975234269588496128834401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (975234269588496128834401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (975234269588496128834401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12537756771864907250529 : Int) * 975234269588496128834401 = (12537756771864907250529 : Int) * 975234269588496128834401 := rfl
  have hBridge19 : (q11EdgeS003G032082P07LogP0 * (q11EdgeS003G032082P07LogY ^ 2)) = q11EdgeS003G032082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P07LogY ^ 2) 0 q11EdgeS003G032082P07LogP0 q11EdgeS003G032082P07LogP1 q11EdgeS003G032082P07LogP0_exact hBridge19
theorem q11EdgeS003G032082P07LogP2_exact : (q11EdgeS003G032082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G032082P07LogP2 := by
  have hBridge1 : q11EdgeS003G032082P07LogP2 = N3.frac (157195344870444339914961990715735634370779841) (951081880579807545372621456228813900094881028801) := rfl
  have hBridge2 : q11EdgeS003G032082P07LogP1 = N3.frac (12537756771864907250529) (975234269588496128834401) := rfl
  have hBridge3 : q11EdgeS003G032082P07LogY = N3.frac (-111972124977) (987539502799) := rfl
  have hInt4 : (987539502799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (987539502799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (975234269588496128834401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-111972124977 : Int) * (-111972124977 : Int) * (975234269588496128834401 : Int) = (12537756771864907250529 : Int) * 987539502799 * 987539502799 := rfl
  have hBridge8 : (q11EdgeS003G032082P07LogY * q11EdgeS003G032082P07LogY) = N3.frac (12537756771864907250529) (975234269588496128834401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P07LogY ^ 2) = (q11EdgeS003G032082P07LogY * q11EdgeS003G032082P07LogY) := pow_two q11EdgeS003G032082P07LogY
  have hBridge10 : (q11EdgeS003G032082P07LogY ^ 2) = N3.frac (12537756771864907250529) (975234269588496128834401) := hBridge9.trans hBridge8
  have hInt11 : (975234269588496128834401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (975234269588496128834401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (951081880579807545372621456228813900094881028801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12537756771864907250529 : Int) * (12537756771864907250529 : Int) * (951081880579807545372621456228813900094881028801 : Int) = (157195344870444339914961990715735634370779841 : Int) * 975234269588496128834401 * 975234269588496128834401 := rfl
  have hBridge15 : (q11EdgeS003G032082P07LogP1 * (q11EdgeS003G032082P07LogY ^ 2)) = N3.frac (157195344870444339914961990715735634370779841) (951081880579807545372621456228813900094881028801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (951081880579807545372621456228813900094881028801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (951081880579807545372621456228813900094881028801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (157195344870444339914961990715735634370779841 : Int) * 951081880579807545372621456228813900094881028801 = (157195344870444339914961990715735634370779841 : Int) * 951081880579807545372621456228813900094881028801 := rfl
  have hBridge19 : (q11EdgeS003G032082P07LogP1 * (q11EdgeS003G032082P07LogY ^ 2)) = q11EdgeS003G032082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P07LogY ^ 2) 1 q11EdgeS003G032082P07LogP1 q11EdgeS003G032082P07LogP2 q11EdgeS003G032082P07LogP1_exact hBridge19
theorem q11EdgeS003G032082P07LogP3_exact : (q11EdgeS003G032082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G032082P07LogP3 := by
  have hBridge1 : q11EdgeS003G032082P07LogP3 = N3.frac (1970876999655053034075294221054233651137712608387314234216889785889) (927527643126101912597911626153666860462909508701906046592113807840583201) := rfl
  have hBridge2 : q11EdgeS003G032082P07LogP2 = N3.frac (157195344870444339914961990715735634370779841) (951081880579807545372621456228813900094881028801) := rfl
  have hBridge3 : q11EdgeS003G032082P07LogY = N3.frac (-111972124977) (987539502799) := rfl
  have hInt4 : (987539502799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (987539502799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (975234269588496128834401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-111972124977 : Int) * (-111972124977 : Int) * (975234269588496128834401 : Int) = (12537756771864907250529 : Int) * 987539502799 * 987539502799 := rfl
  have hBridge8 : (q11EdgeS003G032082P07LogY * q11EdgeS003G032082P07LogY) = N3.frac (12537756771864907250529) (975234269588496128834401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P07LogY ^ 2) = (q11EdgeS003G032082P07LogY * q11EdgeS003G032082P07LogY) := pow_two q11EdgeS003G032082P07LogY
  have hBridge10 : (q11EdgeS003G032082P07LogY ^ 2) = N3.frac (12537756771864907250529) (975234269588496128834401) := hBridge9.trans hBridge8
  have hInt11 : (951081880579807545372621456228813900094881028801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (975234269588496128834401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (927527643126101912597911626153666860462909508701906046592113807840583201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (157195344870444339914961990715735634370779841 : Int) * (12537756771864907250529 : Int) * (927527643126101912597911626153666860462909508701906046592113807840583201 : Int) = (1970876999655053034075294221054233651137712608387314234216889785889 : Int) * 951081880579807545372621456228813900094881028801 * 975234269588496128834401 := rfl
  have hBridge15 : (q11EdgeS003G032082P07LogP2 * (q11EdgeS003G032082P07LogY ^ 2)) = N3.frac (1970876999655053034075294221054233651137712608387314234216889785889) (927527643126101912597911626153666860462909508701906046592113807840583201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (927527643126101912597911626153666860462909508701906046592113807840583201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (927527643126101912597911626153666860462909508701906046592113807840583201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1970876999655053034075294221054233651137712608387314234216889785889 : Int) * 927527643126101912597911626153666860462909508701906046592113807840583201 = (1970876999655053034075294221054233651137712608387314234216889785889 : Int) * 927527643126101912597911626153666860462909508701906046592113807840583201 := rfl
  have hBridge19 : (q11EdgeS003G032082P07LogP2 * (q11EdgeS003G032082P07LogY ^ 2)) = q11EdgeS003G032082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P07LogY ^ 2) 2 q11EdgeS003G032082P07LogP2 q11EdgeS003G032082P07LogP3 q11EdgeS003G032082P07LogP2_exact hBridge19
theorem q11EdgeS003G032082P07LogP4_exact : (q11EdgeS003G032082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G032082P07LogP4 := by
  have hBridge1 : q11EdgeS003G032082P07LogP4 = N3.frac (24710376448937931649244110644963630790466648080260788415419938654629825282586078491985281) (904556743567223300918533019907900557184297095490636797777506222163843304992940677426336191497601) := rfl
  have hBridge2 : q11EdgeS003G032082P07LogP3 = N3.frac (1970876999655053034075294221054233651137712608387314234216889785889) (927527643126101912597911626153666860462909508701906046592113807840583201) := rfl
  have hBridge3 : q11EdgeS003G032082P07LogY = N3.frac (-111972124977) (987539502799) := rfl
  have hInt4 : (987539502799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (987539502799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (975234269588496128834401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-111972124977 : Int) * (-111972124977 : Int) * (975234269588496128834401 : Int) = (12537756771864907250529 : Int) * 987539502799 * 987539502799 := rfl
  have hBridge8 : (q11EdgeS003G032082P07LogY * q11EdgeS003G032082P07LogY) = N3.frac (12537756771864907250529) (975234269588496128834401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P07LogY ^ 2) = (q11EdgeS003G032082P07LogY * q11EdgeS003G032082P07LogY) := pow_two q11EdgeS003G032082P07LogY
  have hBridge10 : (q11EdgeS003G032082P07LogY ^ 2) = N3.frac (12537756771864907250529) (975234269588496128834401) := hBridge9.trans hBridge8
  have hInt11 : (927527643126101912597911626153666860462909508701906046592113807840583201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (975234269588496128834401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (904556743567223300918533019907900557184297095490636797777506222163843304992940677426336191497601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1970876999655053034075294221054233651137712608387314234216889785889 : Int) * (12537756771864907250529 : Int) * (904556743567223300918533019907900557184297095490636797777506222163843304992940677426336191497601 : Int) = (24710376448937931649244110644963630790466648080260788415419938654629825282586078491985281 : Int) * 927527643126101912597911626153666860462909508701906046592113807840583201 * 975234269588496128834401 := rfl
  have hBridge15 : (q11EdgeS003G032082P07LogP3 * (q11EdgeS003G032082P07LogY ^ 2)) = N3.frac (24710376448937931649244110644963630790466648080260788415419938654629825282586078491985281) (904556743567223300918533019907900557184297095490636797777506222163843304992940677426336191497601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (904556743567223300918533019907900557184297095490636797777506222163843304992940677426336191497601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (904556743567223300918533019907900557184297095490636797777506222163843304992940677426336191497601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24710376448937931649244110644963630790466648080260788415419938654629825282586078491985281 : Int) * 904556743567223300918533019907900557184297095490636797777506222163843304992940677426336191497601 = (24710376448937931649244110644963630790466648080260788415419938654629825282586078491985281 : Int) * 904556743567223300918533019907900557184297095490636797777506222163843304992940677426336191497601 := rfl
  have hBridge19 : (q11EdgeS003G032082P07LogP3 * (q11EdgeS003G032082P07LogY ^ 2)) = q11EdgeS003G032082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P07LogY ^ 2) 3 q11EdgeS003G032082P07LogP3 q11EdgeS003G032082P07LogP4 q11EdgeS003G032082P07LogP3_exact hBridge19
theorem q11EdgeS003G032082P07LogP5_exact : (q11EdgeS003G032082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G032082P07LogP5 := by
  have hBridge1 : q11EdgeS003G032082P07LogP5 = N3.frac (309812689658002672048033006295689793150998654006147446897202691301160396243992323504667101701362822952447463649) (882154735114129610131415449913414062375991941055807929738067801735771575717013087577039450591917474596486054310717772001) := rfl
  have hBridge2 : q11EdgeS003G032082P07LogP4 = N3.frac (24710376448937931649244110644963630790466648080260788415419938654629825282586078491985281) (904556743567223300918533019907900557184297095490636797777506222163843304992940677426336191497601) := rfl
  have hBridge3 : q11EdgeS003G032082P07LogY = N3.frac (-111972124977) (987539502799) := rfl
  have hInt4 : (987539502799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (987539502799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (975234269588496128834401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-111972124977 : Int) * (-111972124977 : Int) * (975234269588496128834401 : Int) = (12537756771864907250529 : Int) * 987539502799 * 987539502799 := rfl
  have hBridge8 : (q11EdgeS003G032082P07LogY * q11EdgeS003G032082P07LogY) = N3.frac (12537756771864907250529) (975234269588496128834401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P07LogY ^ 2) = (q11EdgeS003G032082P07LogY * q11EdgeS003G032082P07LogY) := pow_two q11EdgeS003G032082P07LogY
  have hBridge10 : (q11EdgeS003G032082P07LogY ^ 2) = N3.frac (12537756771864907250529) (975234269588496128834401) := hBridge9.trans hBridge8
  have hInt11 : (904556743567223300918533019907900557184297095490636797777506222163843304992940677426336191497601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (975234269588496128834401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (882154735114129610131415449913414062375991941055807929738067801735771575717013087577039450591917474596486054310717772001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24710376448937931649244110644963630790466648080260788415419938654629825282586078491985281 : Int) * (12537756771864907250529 : Int) * (882154735114129610131415449913414062375991941055807929738067801735771575717013087577039450591917474596486054310717772001 : Int) = (309812689658002672048033006295689793150998654006147446897202691301160396243992323504667101701362822952447463649 : Int) * 904556743567223300918533019907900557184297095490636797777506222163843304992940677426336191497601 * 975234269588496128834401 := rfl
  have hBridge15 : (q11EdgeS003G032082P07LogP4 * (q11EdgeS003G032082P07LogY ^ 2)) = N3.frac (309812689658002672048033006295689793150998654006147446897202691301160396243992323504667101701362822952447463649) (882154735114129610131415449913414062375991941055807929738067801735771575717013087577039450591917474596486054310717772001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (882154735114129610131415449913414062375991941055807929738067801735771575717013087577039450591917474596486054310717772001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (882154735114129610131415449913414062375991941055807929738067801735771575717013087577039450591917474596486054310717772001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (309812689658002672048033006295689793150998654006147446897202691301160396243992323504667101701362822952447463649 : Int) * 882154735114129610131415449913414062375991941055807929738067801735771575717013087577039450591917474596486054310717772001 = (309812689658002672048033006295689793150998654006147446897202691301160396243992323504667101701362822952447463649 : Int) * 882154735114129610131415449913414062375991941055807929738067801735771575717013087577039450591917474596486054310717772001 := rfl
  have hBridge19 : (q11EdgeS003G032082P07LogP4 * (q11EdgeS003G032082P07LogY ^ 2)) = q11EdgeS003G032082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P07LogY ^ 2) 4 q11EdgeS003G032082P07LogP4 q11EdgeS003G032082P07LogP5 q11EdgeS003G032082P07LogP4_exact hBridge19
theorem q11EdgeS003G032082P07LogP6_exact : (q11EdgeS003G032082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G032082P07LogP6 := by
  have hBridge1 : q11EdgeS003G032082P07LogP6 = N3.frac (3884356147769303917397415706318069841092370005855180409126802743180179169999663505915277983613811277631687335639085267274976263520321) (860307528763061468555367647018066900672256197577676279093645164269678271699706172564677614096434311310390183653324083331341580195292531803406401) := rfl
  have hBridge2 : q11EdgeS003G032082P07LogP5 = N3.frac (309812689658002672048033006295689793150998654006147446897202691301160396243992323504667101701362822952447463649) (882154735114129610131415449913414062375991941055807929738067801735771575717013087577039450591917474596486054310717772001) := rfl
  have hBridge3 : q11EdgeS003G032082P07LogY = N3.frac (-111972124977) (987539502799) := rfl
  have hInt4 : (987539502799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (987539502799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (975234269588496128834401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-111972124977 : Int) * (-111972124977 : Int) * (975234269588496128834401 : Int) = (12537756771864907250529 : Int) * 987539502799 * 987539502799 := rfl
  have hBridge8 : (q11EdgeS003G032082P07LogY * q11EdgeS003G032082P07LogY) = N3.frac (12537756771864907250529) (975234269588496128834401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P07LogY ^ 2) = (q11EdgeS003G032082P07LogY * q11EdgeS003G032082P07LogY) := pow_two q11EdgeS003G032082P07LogY
  have hBridge10 : (q11EdgeS003G032082P07LogY ^ 2) = N3.frac (12537756771864907250529) (975234269588496128834401) := hBridge9.trans hBridge8
  have hInt11 : (882154735114129610131415449913414062375991941055807929738067801735771575717013087577039450591917474596486054310717772001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (975234269588496128834401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (860307528763061468555367647018066900672256197577676279093645164269678271699706172564677614096434311310390183653324083331341580195292531803406401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (309812689658002672048033006295689793150998654006147446897202691301160396243992323504667101701362822952447463649 : Int) * (12537756771864907250529 : Int) * (860307528763061468555367647018066900672256197577676279093645164269678271699706172564677614096434311310390183653324083331341580195292531803406401 : Int) = (3884356147769303917397415706318069841092370005855180409126802743180179169999663505915277983613811277631687335639085267274976263520321 : Int) * 882154735114129610131415449913414062375991941055807929738067801735771575717013087577039450591917474596486054310717772001 * 975234269588496128834401 := rfl
  have hBridge15 : (q11EdgeS003G032082P07LogP5 * (q11EdgeS003G032082P07LogY ^ 2)) = N3.frac (3884356147769303917397415706318069841092370005855180409126802743180179169999663505915277983613811277631687335639085267274976263520321) (860307528763061468555367647018066900672256197577676279093645164269678271699706172564677614096434311310390183653324083331341580195292531803406401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (860307528763061468555367647018066900672256197577676279093645164269678271699706172564677614096434311310390183653324083331341580195292531803406401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (860307528763061468555367647018066900672256197577676279093645164269678271699706172564677614096434311310390183653324083331341580195292531803406401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3884356147769303917397415706318069841092370005855180409126802743180179169999663505915277983613811277631687335639085267274976263520321 : Int) * 860307528763061468555367647018066900672256197577676279093645164269678271699706172564677614096434311310390183653324083331341580195292531803406401 = (3884356147769303917397415706318069841092370005855180409126802743180179169999663505915277983613811277631687335639085267274976263520321 : Int) * 860307528763061468555367647018066900672256197577676279093645164269678271699706172564677614096434311310390183653324083331341580195292531803406401 := rfl
  have hBridge19 : (q11EdgeS003G032082P07LogP5 * (q11EdgeS003G032082P07LogY ^ 2)) = q11EdgeS003G032082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P07LogY ^ 2) 5 q11EdgeS003G032082P07LogP5 q11EdgeS003G032082P07LogP6 q11EdgeS003G032082P07LogP5_exact hBridge19
def q11EdgeS003G032082P07LogPositive : QI := ⟨((511710406023 : Rat) / 1099511627776), ((127927601507 : Rat) / 274877906944)⟩
theorem q11EdgeS003G032082P07LogPositive_exact : logPos q11EdgeS003G032082P07LogArgument q11EdgeS003G032082P07LogK = q11EdgeS003G032082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G032082P07LogArgument q11EdgeS003G032082P07LogK q11EdgeS003G032082P07LogDown q11EdgeS003G032082P07LogUp q11EdgeS003G032082P07LogY q11EdgeS003G032082P07LogH0 q11EdgeS003G032082P07LogP6 q11EdgeS003G032082P07LogPositive
    q11EdgeS003G032082P07LogDown_exact q11EdgeS003G032082P07LogUp_exact q11EdgeS003G032082P07LogY_exact q11EdgeS003G032082P07LogH0_exact q11EdgeS003G032082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082P07LogDown = N3.frac (437783688911) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G032082P07LogUp = N3.frac (875567377823) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G032082P07LogY = N3.frac (-111972124977) (987539502799) := rfl
  have hBridge7 : q11EdgeS003G032082P07LogH0 = N3.frac (341096346752166096427245716895197911869392440949901970525871141722832041140639971940453902228697511302325592218038861708172) (339629573018939899900594948216664414014756897306486052949156103668272056651050038717160188477888227719647130909626342220385) := rfl
  have hBridge8 : q11EdgeS003G032082P07LogP6 = N3.frac (3884356147769303917397415706318069841092370005855180409126802743180179169999663505915277983613811277631687335639085267274976263520321) (860307528763061468555367647018066900672256197577676279093645164269678271699706172564677614096434311310390183653324083331341580195292531803406401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (437783688911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 437783688910 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G032082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (987539502799 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 987539502798 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-111972124977 : Int) * 1 < (0 : Int) * 987539502799 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111972124976 rfl
  have hBridge16 : q11EdgeS003G032082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G032082P07LogY) = N3.frac (111972124977) (987539502799) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-111972124977) (987539502799))
  have hInt18 : (987539502799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (339629573018939899900594948216664414014756897306486052949156103668272056651050038717160188477888227719647130909626342220385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (335397619674960574157896364686175927142369713814903139047237606243201486856643116276014072318690869007755617222219262599192024582357615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-111972124977 : Int) * (341096346752166096427245716895197911869392440949901970525871141722832041140639971940453902228697511302325592218038861708172 : Int) * (335397619674960574157896364686175927142369713814903139047237606243201486856643116276014072318690869007755617222219262599192024582357615 : Int) = (-38193282767731670194613790600077060998989042099101516039621413892786628404979744571878277542459056571472871242583786057030254886212044 : Int) * 987539502799 * 339629573018939899900594948216664414014756897306486052949156103668272056651050038717160188477888227719647130909626342220385 := rfl
  have hBridge22 : (q11EdgeS003G032082P07LogY * q11EdgeS003G032082P07LogH0) = N3.frac (-38193282767731670194613790600077060998989042099101516039621413892786628404979744571878277542459056571472871242583786057030254886212044) (335397619674960574157896364686175927142369713814903139047237606243201486856643116276014072318690869007755617222219262599192024582357615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (335397619674960574157896364686175927142369713814903139047237606243201486856643116276014072318690869007755617222219262599192024582357615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (335397619674960574157896364686175927142369713814903139047237606243201486856643116276014072318690869007755617222219262599192024582357615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-38193282767731670194613790600077060998989042099101516039621413892786628404979744571878277542459056571472871242583786057030254886212044 : Int) * (335397619674960574157896364686175927142369713814903139047237606243201486856643116276014072318690869007755617222219262599192024582357615 : Int) = (-76386565535463340389227581200154121997978084198203032079242827785573256809959489143756555084918113142945742485167572114060509772424088 : Int) * 1 * 335397619674960574157896364686175927142369713814903139047237606243201486856643116276014072318690869007755617222219262599192024582357615 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G032082P07LogY * q11EdgeS003G032082P07LogH0)) = N3.frac (-76386565535463340389227581200154121997978084198203032079242827785573256809959489143756555084918113142945742485167572114060509772424088) (335397619674960574157896364686175927142369713814903139047237606243201486856643116276014072318690869007755617222219262599192024582357615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (987539502799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (860307528763061468555367647018066900672256197577676279093645164269678271699706172564677614096434311310390183653324083331341580195292531803406401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (849587669208910114134242538938872322059998804209404740837914703883408760386021466288913025694518333430226704127693962636645507679694172177493852058074016399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (111972124977 : Int) * (3884356147769303917397415706318069841092370005855180409126802743180179169999663505915277983613811277631687335639085267274976263520321 : Int) * (849587669208910114134242538938872322059998804209404740837914703883408760386021466288913025694518333430226704127693962636645507679694172177493852058074016399 : Int) = (434939612033202778003119116044669644760209384496742482533628348199797456452454451132291485154902234482267338921567801713273090403605868991157617 : Int) * 987539502799 * 860307528763061468555367647018066900672256197577676279093645164269678271699706172564677614096434311310390183653324083331341580195292531803406401 := rfl
  have hBridge32 : ((-q11EdgeS003G032082P07LogY) * q11EdgeS003G032082P07LogP6) = N3.frac (434939612033202778003119116044669644760209384496742482533628348199797456452454451132291485154902234482267338921567801713273090403605868991157617) (849587669208910114134242538938872322059998804209404740837914703883408760386021466288913025694518333430226704127693962636645507679694172177493852058074016399) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (987539502799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (987539502799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (975234269588496128834401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-111972124977 : Int) * (-111972124977 : Int) * (975234269588496128834401 : Int) = (12537756771864907250529 : Int) * 987539502799 * 987539502799 := rfl
  have hBridge37 : (q11EdgeS003G032082P07LogY * q11EdgeS003G032082P07LogY) = N3.frac (12537756771864907250529) (975234269588496128834401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G032082P07LogY ^ 2) = (q11EdgeS003G032082P07LogY * q11EdgeS003G032082P07LogY) := pow_two q11EdgeS003G032082P07LogY
  have hBridge39 : (q11EdgeS003G032082P07LogY ^ 2) = N3.frac (12537756771864907250529) (975234269588496128834401) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (975234269588496128834401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (975234269588496128834401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 975234269588496128834401 - (12537756771864907250529 : Int) * 1) * (975234269588496128834401 : Int) = (962696512816631221583872 : Int) * 1 * 975234269588496128834401 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G032082P07LogY ^ 2)) = N3.frac (962696512816631221583872) (975234269588496128834401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (849587669208910114134242538938872322059998804209404740837914703883408760386021466288913025694518333430226704127693962636645507679694172177493852058074016399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (975234269588496128834401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (838665243813203341170935385291283311995267133374474796719951311031098815001027898340040610970929159680828435221950172037766359918242479578200103826099273728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (962696512816631221583872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (434939612033202778003119116044669644760209384496742482533628348199797456452454451132291485154902234482267338921567801713273090403605868991157617 : Int) * 975234269588496128834401 * (838665243813203341170935385291283311995267133374474796719951311031098815001027898340040610970929159680828435221950172037766359918242479578200103826099273728 : Int) = (434939612033202778003119116044669644760209384496742482533628348199797456452454451132291485154902234482267338921567801713273090403605868991157617 : Int) * 849587669208910114134242538938872322059998804209404740837914703883408760386021466288913025694518333430226704127693962636645507679694172177493852058074016399 * (962696512816631221583872 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G032082P07LogY) * q11EdgeS003G032082P07LogP6) / ((1 : Rat) - (q11EdgeS003G032082P07LogY ^ 2))) = N3.frac (434939612033202778003119116044669644760209384496742482533628348199797456452454451132291485154902234482267338921567801713273090403605868991157617) (838665243813203341170935385291283311995267133374474796719951311031098815001027898340040610970929159680828435221950172037766359918242479578200103826099273728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (838665243813203341170935385291283311995267133374474796719951311031098815001027898340040610970929159680828435221950172037766359918242479578200103826099273728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (419332621906601670585467692645641655997633566687237398359975655515549407500513949170020305485464579840414217610975086018883179959121239789100051913049636864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (434939612033202778003119116044669644760209384496742482533628348199797456452454451132291485154902234482267338921567801713273090403605868991157617 : Int) * (419332621906601670585467692645641655997633566687237398359975655515549407500513949170020305485464579840414217610975086018883179959121239789100051913049636864 : Int) = (434939612033202778003119116044669644760209384496742482533628348199797456452454451132291485154902234482267338921567801713273090403605868991157617 : Int) * 1 * 838665243813203341170935385291283311995267133374474796719951311031098815001027898340040610970929159680828435221950172037766359918242479578200103826099273728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G032082P07LogY) * q11EdgeS003G032082P07LogP6) / ((1 : Rat) - (q11EdgeS003G032082P07LogY ^ 2)))) = N3.frac (434939612033202778003119116044669644760209384496742482533628348199797456452454451132291485154902234482267338921567801713273090403605868991157617) (419332621906601670585467692645641655997633566687237398359975655515549407500513949170020305485464579840414217610975086018883179959121239789100051913049636864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G032082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G032082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G032082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G032082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((875567377823 : Int) * 549755813888 - (437783688911 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G032082P07LogUp - q11EdgeS003G032082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (875567377822 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (437783688911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (875567377822 : Int) = (1 : Int) * 1099511627776 * (437783688911 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G032082P07LogUp - q11EdgeS003G032082P07LogDown) / q11EdgeS003G032082P07LogDown) = N3.frac (1) (875567377822) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (335397619674960574157896364686175927142369713814903139047237606243201486856643116276014072318690869007755617222219262599192024582357615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (419332621906601670585467692645641655997633566687237398359975655515549407500513949170020305485464579840414217610975086018883179959121239789100051913049636864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (161443059434041643175405061668572037559088923174586398368590627373486521887697870430457817611903863238559473780225408117270024284261677318803519986524110192640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-76386565535463340389227581200154121997978084198203032079242827785573256809959489143756555084918113142945742485167572114060509772424088 : Int) * 419332621906601670585467692645641655997633566687237398359975655515549407500513949170020305485464579840414217610975086018883179959121239789100051913049636864 - (434939612033202778003119116044669644760209384496742482533628348199797456452454451132291485154902234482267338921567801713273090403605868991157617 : Int) * 335397619674960574157896364686175927142369713814903139047237606243201486856643116276014072318690869007755617222219262599192024582357615) * (161443059434041643175405061668572037559088923174586398368590627373486521887697870430457817611903863238559473780225408117270024284261677318803519986524110192640 : Int) = (-36768540133682263961832802094881567595663980331202963412898238845743196017869587169973351632452611361499181583876808520048055741792174805354842797109718236913 : Int) * 335397619674960574157896364686175927142369713814903139047237606243201486856643116276014072318690869007755617222219262599192024582357615 * 419332621906601670585467692645641655997633566687237398359975655515549407500513949170020305485464579840414217610975086018883179959121239789100051913049636864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G032082P07LogY * q11EdgeS003G032082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G032082P07LogY) * q11EdgeS003G032082P07LogP6) / ((1 : Rat) - (q11EdgeS003G032082P07LogY ^ 2))))) = N3.frac (-36768540133682263961832802094881567595663980331202963412898238845743196017869587169973351632452611361499181583876808520048055741792174805354842797109718236913) (161443059434041643175405061668572037559088923174586398368590627373486521887697870430457817611903863238559473780225408117270024284261677318803519986524110192640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G032082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (161443059434041643175405061668572037559088923174586398368590627373486521887697870430457817611903863238559473780225408117270024284261677318803519986524110192640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (15396409934429325406589990774972156291874782865008010708674490678166057766694819491430074464025865863662669542334118663527491024423759204750396727230464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-36768540133682263961832802094881567595663980331202963412898238845743196017869587169973351632452611361499181583876808520048055741792174805354842797109718236913 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 161443059434041643175405061668572037559088923174586398368590627373486521887697870430457817611903863238559473780225408117270024284261677318803519986524110192640) * (15396409934429325406589990774972156291874782865008010708674490678166057766694819491430074464025865863662669542334118663527491024423759204750396727230464000000000000000000000 : Int) = (7165456899070299232081130080140164234694397546012538794542129310428609490914299862994193815058475831706814351343460951996973580704230535453203861741633863087430887923088863 : Int) * 161443059434041643175405061668572037559088923174586398368590627373486521887697870430457817611903863238559473780225408117270024284261677318803519986524110192640 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G032082P07LogY * q11EdgeS003G032082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G032082P07LogY) * q11EdgeS003G032082P07LogP6) / ((1 : Rat) - (q11EdgeS003G032082P07LogY ^ 2))))) + ((q11EdgeS003G032082P07LogK : Rat) * L2.lo)) = N3.frac (7165456899070299232081130080140164234694397546012538794542129310428609490914299862994193815058475831706814351343460951996973580704230535453203861741633863087430887923088863) (15396409934429325406589990774972156291874782865008010708674490678166057766694819491430074464025865863662669542334118663527491024423759204750396727230464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (335397619674960574157896364686175927142369713814903139047237606243201486856643116276014072318690869007755617222219262599192024582357615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (419332621906601670585467692645641655997633566687237398359975655515549407500513949170020305485464579840414217610975086018883179959121239789100051913049636864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (161443059434041643175405061668572037559088923174586398368590627373486521887697870430457817611903863238559473780225408117270024284261677318803519986524110192640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-76386565535463340389227581200154121997978084198203032079242827785573256809959489143756555084918113142945742485167572114060509772424088 : Int) * 419332621906601670585467692645641655997633566687237398359975655515549407500513949170020305485464579840414217610975086018883179959121239789100051913049636864 + (434939612033202778003119116044669644760209384496742482533628348199797456452454451132291485154902234482267338921567801713273090403605868991157617 : Int) * 335397619674960574157896364686175927142369713814903139047237606243201486856643116276014072318690869007755617222219262599192024582357615) * (161443059434041643175405061668572037559088923174586398368590627373486521887697870430457817611903863238559473780225408117270024284261677318803519986524110192640 : Int) = (-36768540133347360460567235955819165876309584704737602186835747134192302189755743128504961705080746917929906863325462669078448534472954525744066277986526871823 : Int) * 335397619674960574157896364686175927142369713814903139047237606243201486856643116276014072318690869007755617222219262599192024582357615 * 419332621906601670585467692645641655997633566687237398359975655515549407500513949170020305485464579840414217610975086018883179959121239789100051913049636864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G032082P07LogY * q11EdgeS003G032082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G032082P07LogY) * q11EdgeS003G032082P07LogP6) / ((1 : Rat) - (q11EdgeS003G032082P07LogY ^ 2))))) = N3.frac (-36768540133347360460567235955819165876309584704737602186835747134192302189755743128504961705080746917929906863325462669078448534472954525744066277986526871823) (161443059434041643175405061668572037559088923174586398368590627373486521887697870430457817611903863238559473780225408117270024284261677318803519986524110192640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (161443059434041643175405061668572037559088923174586398368590627373486521887697870430457817611903863238559473780225408117270024284261677318803519986524110192640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (875567377822 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (161443059434041643175405061668572037559088923174586398368590627373486521887697870430457817611903863238559473780225408117270024284261677318803519986524110192640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-36768540133347360460567235955819165876309584704737602186835747134192302189755743128504961705080746917929906863325462669078448534472954525744066277986526871823 : Int) * 875567377822 + (1 : Int) * 161443059434041643175405061668572037559088923174586398368590627373486521887697870430457817611903863238559473780225408117270024284261677318803519986524110192640) * (161443059434041643175405061668572037559088923174586398368590627373486521887697870430457817611903863238559473780225408117270024284261677318803519986524110192640 : Int) = (-36768540133162973669186730123358679780119579596209095734768433421601502046657391025031316133912874181949803673319429984748243594005144515938593764066327314703 : Int) * 161443059434041643175405061668572037559088923174586398368590627373486521887697870430457817611903863238559473780225408117270024284261677318803519986524110192640 * 875567377822 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G032082P07LogY * q11EdgeS003G032082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G032082P07LogY) * q11EdgeS003G032082P07LogP6) / ((1 : Rat) - (q11EdgeS003G032082P07LogY ^ 2))))) + ((q11EdgeS003G032082P07LogUp - q11EdgeS003G032082P07LogDown) / q11EdgeS003G032082P07LogDown)) = N3.frac (-36768540133162973669186730123358679780119579596209095734768433421601502046657391025031316133912874181949803673319429984748243594005144515938593764066327314703) (161443059434041643175405061668572037559088923174586398368590627373486521887697870430457817611903863238559473780225408117270024284261677318803519986524110192640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G032082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (161443059434041643175405061668572037559088923174586398368590627373486521887697870430457817611903863238559473780225408117270024284261677318803519986524110192640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (15396409934429325406589990774972156291874782865008010708674490678166057766694819491430074464025865863662669542334118663527491024423759204750396727230464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-36768540133162973669186730123358679780119579596209095734768433421601502046657391025031316133912874181949803673319429984748243594005144515938593764066327314703 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 161443059434041643175405061668572037559088923174586398368590627373486521887697870430457817611903863238559473780225408117270024284261677318803519986524110192640) * (15396409934429325406589990774972156291874782865008010708674490678166057766694819491430074464025865863662669542334118663527491024423759204750396727230464000000000000000000000 : Int) = (7165456899119822613582090909966226385527508908151519632906625002425782835486442156191398597585201128679073465434312010817542773740048225113611791860924462865492136701100577 : Int) * 161443059434041643175405061668572037559088923174586398368590627373486521887697870430457817611903863238559473780225408117270024284261677318803519986524110192640 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G032082P07LogY * q11EdgeS003G032082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G032082P07LogY) * q11EdgeS003G032082P07LogP6) / ((1 : Rat) - (q11EdgeS003G032082P07LogY ^ 2))))) + ((q11EdgeS003G032082P07LogUp - q11EdgeS003G032082P07LogDown) / q11EdgeS003G032082P07LogDown)) + ((q11EdgeS003G032082P07LogK : Rat) * L2.hi)) = N3.frac (7165456899119822613582090909966226385527508908151519632906625002425782835486442156191398597585201128679073465434312010817542773740048225113611791860924462865492136701100577) (15396409934429325406589990774972156291874782865008010708674490678166057766694819491430074464025865863662669542334118663527491024423759204750396727230464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (15396409934429325406589990774972156291874782865008010708674490678166057766694819491430074464025865863662669542334118663527491024423759204750396727230464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (511710406023 : Int) * 15396409934429325406589990774972156291874782865008010708674490678166057766694819491430074464025865863662669542334118663527491024423759204750396727230464000000000000000000000 ≤ (7165456899070299232081130080140164234694397546012538794542129310428609490914299862994193815058475831706814351343460951996973580704230535453203861741633863087430887923088863 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12173139116772395159682785289755103995694029210009829651358792782745836185742053931976334076554686421218875344172466015405788174907156236481985418379584586216455651027058688 rfl
  have hInt115 : (7165456899070299232081130080140164234694397546012538794542129310428609490914299862994193815058475831706814351343460951996973580704230535453203861741633863087430887923088863 : Int) * 1099511627776 < ((511710406023 : Int)+1) * 15396409934429325406589990774972156291874782865008010708674490678166057766694819491430074464025865863662669542334118663527491024423759204750396727230464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3223270817656930246907205485217052296180753654998181057315697895420221580952765559453740387471179442443794198161652648121702849516602968268411308850879413783544348972941311 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G032082P07LogY * q11EdgeS003G032082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G032082P07LogY) * q11EdgeS003G032082P07LogP6) / ((1 : Rat) - (q11EdgeS003G032082P07LogY ^ 2))))) + ((q11EdgeS003G032082P07LogK : Rat) * L2.lo))) = N3.frac (511710406023) 1099511627776 := root129_rdn_cert (511710406023 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (15396409934429325406589990774972156291874782865008010708674490678166057766694819491430074464025865863662669542334118663527491024423759204750396727230464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((511710406028 : Int)-1) * 15396409934429325406589990774972156291874782865008010708674490678166057766694819491430074464025865863662669542334118663527491024423759204750396727230464000000000000000000000 < (7165456899119822613582090909966226385527508908151519632906625002425782835486442156191398597585201128679073465434312010817542773740048225113611791860924462865492136701100577 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5039033186148381643392148600524387132306336481797594729812430551435912175714857775427849717216845816651543207813147506946495106902847323120463729809196563555406187962826751 rfl
  have hInt119 : (7165456899119822613582090909966226385527508908151519632906625002425782835486442156191398597585201128679073465434312010817542773740048225113611791860924462865492136701100577 : Int) * 1099511627776 ≤ (511710406028 : Int) * 15396409934429325406589990774972156291874782865008010708674490678166057766694819491430074464025865863662669542334118663527491024423759204750396727230464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10357376748280943763197842174447769159568446383210415978862060126730145590979961716002224746809020047011126334520971156580995917520911881629932997421267436444593812037173248 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G032082P07LogY * q11EdgeS003G032082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G032082P07LogY) * q11EdgeS003G032082P07LogP6) / ((1 : Rat) - (q11EdgeS003G032082P07LogY ^ 2))))) + ((q11EdgeS003G032082P07LogUp - q11EdgeS003G032082P07LogDown) / q11EdgeS003G032082P07LogDown)) + ((q11EdgeS003G032082P07LogK : Rat) * L2.hi))) = N3.frac (511710406028) 1099511627776 := root129_rup_cert (511710406028 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G032082P07LogPositive.lo = N3.frac (511710406023) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G032082P07LogPositive.hi = N3.frac (127927601507) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (511710406023 : Int) * 1099511627776 = (511710406023 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G032082P07LogY * q11EdgeS003G032082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G032082P07LogY) * q11EdgeS003G032082P07LogP6) / ((1 : Rat) - (q11EdgeS003G032082P07LogY ^ 2))))) + ((q11EdgeS003G032082P07LogK : Rat) * L2.lo))) = q11EdgeS003G032082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (511710406028 : Int) * 274877906944 = (127927601507 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G032082P07LogY * q11EdgeS003G032082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G032082P07LogY) * q11EdgeS003G032082P07LogP6) / ((1 : Rat) - (q11EdgeS003G032082P07LogY ^ 2))))) + ((q11EdgeS003G032082P07LogUp - q11EdgeS003G032082P07LogDown) / q11EdgeS003G032082P07LogDown)) + ((q11EdgeS003G032082P07LogK : Rat) * L2.hi))) = q11EdgeS003G032082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G032082P07LogValue : QI := ⟨((511710406023 : Rat) / 1099511627776), ((127927601507 : Rat) / 274877906944)⟩
theorem q11EdgeS003G032082P07LogValue_exact : logI q11EdgeS003G032082P07LogArgument = q11EdgeS003G032082P07LogValue := by
  refine q11LogI082_exact q11EdgeS003G032082P07LogArgument q11EdgeS003G032082P07LogK q11EdgeS003G032082P07LogPositive q11EdgeS003G032082P07LogValue q11EdgeS003G032082P07LogK_exact q11EdgeS003G032082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082P07LogArgument = N3.frac (42124296478315077194227673355048122209049) (26449223076918124571833895929115531640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26449223076918124571833895929115531640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26449223076918124571833895929115531640624 rfl
  have hInt7 : (0 : Int) * 26449223076918124571833895929115531640625 < (42124296478315077194227673355048122209049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42124296478315077194227673355048122209048 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G032082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G032082P07LogPositive.lo = N3.frac (511710406023) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G032082P07LogPositive.hi = N3.frac (127927601507) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G032082P07LogValue.lo = N3.frac (511710406023) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G032082P07LogValue.hi = N3.frac (127927601507) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (511710406023 : Int) * 1099511627776 = (511710406023 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G032082P07LogPositive.lo = q11EdgeS003G032082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (127927601507 : Int) * 274877906944 = (127927601507 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G032082P07LogPositive.hi = q11EdgeS003G032082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G032082P07AtanMagnitude : Rat := ((192080205412423568507 : Rat) / 72315220853125000000)
def q11EdgeS003G032082P07AtanReduced : Rat := ((72315220853125000000 : Rat) / 192080205412423568507)
def q11EdgeS003G032082P07AtanRatio : Rat := ((-47449763706173568507 : Rat) / 456475631677972137014)
def q11EdgeS003G032082P07AtanDown : Rat := ((-57146059187 : Rat) / 549755813888)
def q11EdgeS003G032082P07AtanUp : Rat := ((-114292118373 : Rat) / 1099511627776)
def q11EdgeS003G032082P07AtanIndex : Nat := 2
theorem q11EdgeS003G032082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G032082P07AtanArgument = q11EdgeS003G032082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS003G032082P07AtanArgument = N3.frac (192080205412423568507) (72315220853125000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (72315220853125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72315220853124999999 rfl
  have hInt5 : (0 : Int) * 72315220853125000000 ≤ (192080205412423568507 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 192080205412423568507 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G032082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G032082P07AtanMagnitude = N3.frac (192080205412423568507) (72315220853125000000) := rfl
  have hInt8 : (72315220853125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (72315220853125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (192080205412423568507 : Int) * 72315220853125000000 = (192080205412423568507 : Int) * 72315220853125000000 := rfl
  have hBridge11 : q11EdgeS003G032082P07AtanArgument = q11EdgeS003G032082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G032082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS003G032082P07AtanMagnitude = q11EdgeS003G032082P07AtanReduced := by
  have hBridge1 : q11EdgeS003G032082P07AtanMagnitude = N3.frac (192080205412423568507) (72315220853125000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (72315220853125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72315220853124999999 rfl
  have hInt5 : (1 : Int) * 72315220853125000000 < (192080205412423568507 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 119764984559298568506 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G032082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (72315220853125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (192080205412423568507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (192080205412423568507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 72315220853125000000 * (192080205412423568507 : Int) = (72315220853125000000 : Int) * 1 * (192080205412423568507 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G032082P07AtanMagnitude) = N3.frac (72315220853125000000) (192080205412423568507) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G032082P07AtanReduced = N3.frac (72315220853125000000) (192080205412423568507) := rfl
  have hInt14 : (192080205412423568507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (192080205412423568507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (72315220853125000000 : Int) * 192080205412423568507 = (72315220853125000000 : Int) * 192080205412423568507 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G032082P07AtanMagnitude) = q11EdgeS003G032082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G032082P07AtanIndex_exact : atIdx q11EdgeS003G032082P07AtanReduced = q11EdgeS003G032082P07AtanIndex := by
  have hBridge1 : q11EdgeS003G032082P07AtanReduced = N3.frac (72315220853125000000) (192080205412423568507) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (192080205412423568507 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192080205412423568506 rfl
  have hInt12 : (1 : Int) * 192080205412423568507 ≤ (72315220853125000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 386441561412576431493 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G032082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (192080205412423568507 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192080205412423568506 rfl
  have hInt24 : (3 : Int) * 192080205412423568507 ≤ (72315220853125000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2281150587729294479 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G032082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (192080205412423568507 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192080205412423568506 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (72315220853125000000 : Int) * 8 < (5 : Int) * 192080205412423568507 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 381879260237117842534 rfl
  have hBridge37 : q11EdgeS003G032082P07AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS003G032082P07AtanIndex]
theorem q11EdgeS003G032082P07AtanRatio_exact : (q11EdgeS003G032082P07AtanReduced - (q11EdgeS003G032082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS003G032082P07AtanReduced * ((q11EdgeS003G032082P07AtanIndex : Rat) / 4)) = q11EdgeS003G032082P07AtanRatio := by
  have hBridge1 : q11EdgeS003G032082P07AtanReduced = N3.frac (72315220853125000000) (192080205412423568507) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS003G032082P07AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS003G032082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G032082P07AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G032082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (192080205412423568507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (384160410824847137014 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((72315220853125000000 : Int) * 2 - (1 : Int) * 192080205412423568507) * (384160410824847137014 : Int) = (-47449763706173568507 : Int) * 192080205412423568507 * 2 := rfl
  have hBridge16 : (q11EdgeS003G032082P07AtanReduced - ((q11EdgeS003G032082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-47449763706173568507) (384160410824847137014) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (192080205412423568507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (192080205412423568507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72315220853125000000 : Int) * (1 : Int) * (192080205412423568507 : Int) = (36157610426562500000 : Int) * 192080205412423568507 * 2 := rfl
  have hBridge22 : (q11EdgeS003G032082P07AtanReduced * ((q11EdgeS003G032082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (36157610426562500000) (192080205412423568507) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (192080205412423568507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (192080205412423568507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 192080205412423568507 + (36157610426562500000 : Int) * 1) * (192080205412423568507 : Int) = (228237815838986068507 : Int) * 1 * 192080205412423568507 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G032082P07AtanReduced * ((q11EdgeS003G032082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (228237815838986068507) (192080205412423568507) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (384160410824847137014 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (192080205412423568507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (456475631677972137014 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (228237815838986068507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-47449763706173568507 : Int) * 192080205412423568507 * (456475631677972137014 : Int) = (-47449763706173568507 : Int) * 384160410824847137014 * (228237815838986068507 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G032082P07AtanReduced - ((q11EdgeS003G032082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G032082P07AtanReduced * ((q11EdgeS003G032082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-47449763706173568507) (456475631677972137014) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G032082P07AtanRatio = N3.frac (-47449763706173568507) (456475631677972137014) := rfl
  have hInt35 : (456475631677972137014 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (456475631677972137014 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-47449763706173568507 : Int) * 456475631677972137014 = (-47449763706173568507 : Int) * 456475631677972137014 := rfl
  have hBridge38 : ((q11EdgeS003G032082P07AtanReduced - ((q11EdgeS003G032082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G032082P07AtanReduced * ((q11EdgeS003G032082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G032082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G032082P07AtanDown_exact : rdn q11EdgeS003G032082P07AtanRatio = q11EdgeS003G032082P07AtanDown := by
  have hBridge1 : q11EdgeS003G032082P07AtanRatio = N3.frac (-47449763706173568507) (456475631677972137014) := rfl
  have hInt2 : 0 < (456475631677972137014 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-114292118374 : Int) * 456475631677972137014 ≤ (-47449763706173568507 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 423748842359614844804 rfl
  have hInt4 : (-47449763706173568507 : Int) * 1099511627776 < ((-114292118374 : Int)+1) * 456475631677972137014 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32726789318357292209 rfl
  have hBridge5 : (rdn q11EdgeS003G032082P07AtanRatio) = N3.frac (-114292118374) 1099511627776 := root129_rdn_cert (-114292118374 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G032082P07AtanDown = N3.frac (-57146059187) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-114292118374 : Int) * 549755813888 = (-57146059187 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G032082P07AtanRatio) = q11EdgeS003G032082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G032082P07AtanUp_exact : rup q11EdgeS003G032082P07AtanRatio = q11EdgeS003G032082P07AtanUp := by
  have hBridge1 : q11EdgeS003G032082P07AtanRatio = N3.frac (-47449763706173568507) (456475631677972137014) := rfl
  have hInt2 : 0 < (456475631677972137014 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-114292118373 : Int)-1) * 456475631677972137014 < (-47449763706173568507 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 423748842359614844803 rfl
  have hInt4 : (-47449763706173568507 : Int) * 1099511627776 ≤ (-114292118373 : Int) * 456475631677972137014 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32726789318357292210 rfl
  have hBridge5 : (rup q11EdgeS003G032082P07AtanRatio) = N3.frac (-114292118373) 1099511627776 := root129_rup_cert (-114292118373 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G032082P07AtanUp = N3.frac (-114292118373) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-114292118373 : Int) * 1099511627776 = (-114292118373 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G032082P07AtanRatio) = q11EdgeS003G032082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G032082P07AtanH0 : Rat := ((1243788595885456907387339266781963101645732622558003764371390042579229329821136798848668069848645241925919732894145513771 : Rat) / (495 * 2 ^ 390))
def q11EdgeS003G032082P07AtanH1 : Rat := ((1367853325767437173447173536368834702433039483601182276675638977790958230648767088861564072282061 : Rat) / (495 * 2 ^ 312))
def q11EdgeS003G032082P07AtanH2 : Rat := ((2712173255565653724101832009490970579443321707877817227593925917412202491 : Rat) / (495 * 2 ^ 234))
def q11EdgeS003G032082P07AtanH3 : Rat := ((8967715112215397215420203068316585405442916386735 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G032082P07AtanH4 : Rat := ((3295154955214793266533263 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G032082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G032082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G032082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G032082P07AtanP1 : Rat := ((3265672080604107100969 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G032082P07AtanP2 : Rat := ((10664614138037157786293353880481169560738961 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G032082P07AtanP3 : Rat := ((34827132641003781315135450639325116057180574964041420891079153209 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G032082P07AtanP4 : Rat := ((113733994713222029950083149519515508837976380666389900944793555899219084679000383359521 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G032082P07AtanP5 : Rat := ((371417931150544303876738468110717235575904189375226103166245920258777367807837403422912977417839860174475849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G032082P07AtanP6 : Rat := ((1212929167994071019608559534892512288880380475700769839791578712735651359728398955480684623082250601539949110025890843668494997681 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G032082P07AtanH6_exact : hsum (-q11EdgeS003G032082P07AtanDown ^ 2) 6 0 = q11EdgeS003G032082P07AtanH6 := by
  have hBridge1 : q11EdgeS003G032082P07AtanDown = N3.frac (-57146059187) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57146059187 : Int) * (-57146059187 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3265672080604107100969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G032082P07AtanDown * q11EdgeS003G032082P07AtanDown) = N3.frac (3265672080604107100969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P07AtanDown ^ 2) = (q11EdgeS003G032082P07AtanDown * q11EdgeS003G032082P07AtanDown) := pow_two q11EdgeS003G032082P07AtanDown
  have hBridge8 : (q11EdgeS003G032082P07AtanDown ^ 2) = N3.frac (3265672080604107100969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P07AtanDown ^ 2)) = N3.frac (-3265672080604107100969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3265672080604107100969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G032082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G032082P07AtanH5_exact : hsum (-q11EdgeS003G032082P07AtanDown ^ 2) 5 1 = q11EdgeS003G032082P07AtanH5 := by
  have hBridge1 : q11EdgeS003G032082P07AtanDown = N3.frac (-57146059187) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57146059187 : Int) * (-57146059187 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3265672080604107100969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G032082P07AtanDown * q11EdgeS003G032082P07AtanDown) = N3.frac (3265672080604107100969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P07AtanDown ^ 2) = (q11EdgeS003G032082P07AtanDown * q11EdgeS003G032082P07AtanDown) := pow_two q11EdgeS003G032082P07AtanDown
  have hBridge8 : (q11EdgeS003G032082P07AtanDown ^ 2) = N3.frac (3265672080604107100969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P07AtanDown ^ 2)) = N3.frac (-3265672080604107100969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3265672080604107100969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3265672080604107100969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G032082P07AtanDown ^ 2)) * q11EdgeS003G032082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G032082P07AtanDown ^ 2)) * q11EdgeS003G032082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G032082P07AtanDown ^ 2)) * q11EdgeS003G032082P07AtanH6)) = q11EdgeS003G032082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082P07AtanDown ^ 2) 5 0 q11EdgeS003G032082P07AtanH6 q11EdgeS003G032082P07AtanH5 q11EdgeS003G032082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3b7d6f5cf8929f8c : q11EdgeS003G032082P07AtanH4 = N3.frac (3295154955214793266533263) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G032082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P07AtanH4_exact : hsum (-q11EdgeS003G032082P07AtanDown ^ 2) 4 2 = q11EdgeS003G032082P07AtanH4 := by
  have hBridge1 : q11EdgeS003G032082P07AtanDown = N3.frac (-57146059187) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57146059187 : Int) * (-57146059187 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3265672080604107100969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G032082P07AtanDown * q11EdgeS003G032082P07AtanDown) = N3.frac (3265672080604107100969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P07AtanDown ^ 2) = (q11EdgeS003G032082P07AtanDown * q11EdgeS003G032082P07AtanDown) := pow_two q11EdgeS003G032082P07AtanDown
  have hBridge8 : (q11EdgeS003G032082P07AtanDown ^ 2) = N3.frac (3265672080604107100969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P07AtanDown ^ 2)) = N3.frac (-3265672080604107100969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3265672080604107100969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P07AtanH4 = N3.frac (3295154955214793266533263) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3b7d6f5cf8929f8c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3265672080604107100969 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3265672080604107100969 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G032082P07AtanDown ^ 2)) * q11EdgeS003G032082P07AtanH5) = N3.frac (-3265672080604107100969) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3265672080604107100969 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3295154955214793266533263 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G032082P07AtanDown ^ 2)) * q11EdgeS003G032082P07AtanH5)) = N3.frac (3295154955214793266533263) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3295154955214793266533263 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3295154955214793266533263 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G032082P07AtanDown ^ 2)) * q11EdgeS003G032082P07AtanH5)) = q11EdgeS003G032082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082P07AtanDown ^ 2) 4 1 q11EdgeS003G032082P07AtanH5 q11EdgeS003G032082P07AtanH4 q11EdgeS003G032082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_031b7340d501ccea : q11EdgeS003G032082P07AtanH3 = N3.frac (8967715112215397215420203068316585405442916386735) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G032082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P07AtanH3_exact : hsum (-q11EdgeS003G032082P07AtanDown ^ 2) 3 3 = q11EdgeS003G032082P07AtanH3 := by
  have hBridge1 : q11EdgeS003G032082P07AtanDown = N3.frac (-57146059187) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57146059187 : Int) * (-57146059187 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3265672080604107100969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G032082P07AtanDown * q11EdgeS003G032082P07AtanDown) = N3.frac (3265672080604107100969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P07AtanDown ^ 2) = (q11EdgeS003G032082P07AtanDown * q11EdgeS003G032082P07AtanDown) := pow_two q11EdgeS003G032082P07AtanDown
  have hBridge8 : (q11EdgeS003G032082P07AtanDown ^ 2) = N3.frac (3265672080604107100969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P07AtanDown ^ 2)) = N3.frac (-3265672080604107100969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3265672080604107100969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P07AtanH3 = N3.frac (8967715112215397215420203068316585405442916386735) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_031b7340d501ccea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082P07AtanH4 = N3.frac (3295154955214793266533263) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3b7d6f5cf8929f8c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3265672080604107100969 : Int) * (3295154955214793266533263 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-10760895538509227280728119159345111239738031847 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082P07AtanDown ^ 2)) * q11EdgeS003G032082P07AtanH4) = N3.frac (-10760895538509227280728119159345111239738031847) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-10760895538509227280728119159345111239738031847 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8967715112215397215420203068316585405442916386735 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G032082P07AtanDown ^ 2)) * q11EdgeS003G032082P07AtanH4)) = N3.frac (8967715112215397215420203068316585405442916386735) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8967715112215397215420203068316585405442916386735 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8967715112215397215420203068316585405442916386735 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G032082P07AtanDown ^ 2)) * q11EdgeS003G032082P07AtanH4)) = q11EdgeS003G032082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082P07AtanDown ^ 2) 3 2 q11EdgeS003G032082P07AtanH4 q11EdgeS003G032082P07AtanH3 q11EdgeS003G032082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_106815c0e1228ec6 : q11EdgeS003G032082P07AtanH2 = N3.frac (2712173255565653724101832009490970579443321707877817227593925917412202491) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G032082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P07AtanH2_exact : hsum (-q11EdgeS003G032082P07AtanDown ^ 2) 2 4 = q11EdgeS003G032082P07AtanH2 := by
  have hBridge1 : q11EdgeS003G032082P07AtanDown = N3.frac (-57146059187) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57146059187 : Int) * (-57146059187 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3265672080604107100969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G032082P07AtanDown * q11EdgeS003G032082P07AtanDown) = N3.frac (3265672080604107100969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P07AtanDown ^ 2) = (q11EdgeS003G032082P07AtanDown * q11EdgeS003G032082P07AtanDown) := pow_two q11EdgeS003G032082P07AtanDown
  have hBridge8 : (q11EdgeS003G032082P07AtanDown ^ 2) = N3.frac (3265672080604107100969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P07AtanDown ^ 2)) = N3.frac (-3265672080604107100969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3265672080604107100969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P07AtanH2 = N3.frac (2712173255565653724101832009490970579443321707877817227593925917412202491) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_106815c0e1228ec6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082P07AtanH3 = N3.frac (8967715112215397215420203068316585405442916386735) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_031b7340d501ccea
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3265672080604107100969 : Int) * (8967715112215397215420203068316585405442916386735 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-4183659552681907144466262394146299945463489020331169650086735042463745 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082P07AtanDown ^ 2)) * q11EdgeS003G032082P07AtanH3) = N3.frac (-4183659552681907144466262394146299945463489020331169650086735042463745) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-4183659552681907144466262394146299945463489020331169650086735042463745 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2712173255565653724101832009490970579443321707877817227593925917412202491 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G032082P07AtanDown ^ 2)) * q11EdgeS003G032082P07AtanH3)) = N3.frac (2712173255565653724101832009490970579443321707877817227593925917412202491) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2712173255565653724101832009490970579443321707877817227593925917412202491 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2712173255565653724101832009490970579443321707877817227593925917412202491 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G032082P07AtanDown ^ 2)) * q11EdgeS003G032082P07AtanH3)) = q11EdgeS003G032082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082P07AtanDown ^ 2) 2 3 q11EdgeS003G032082P07AtanH3 q11EdgeS003G032082P07AtanH2 q11EdgeS003G032082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f8a3ffe4bdc16b14 : q11EdgeS003G032082P07AtanH1 = N3.frac (1367853325767437173447173536368834702433039483601182276675638977790958230648767088861564072282061) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G032082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P07AtanH1_exact : hsum (-q11EdgeS003G032082P07AtanDown ^ 2) 1 5 = q11EdgeS003G032082P07AtanH1 := by
  have hBridge1 : q11EdgeS003G032082P07AtanDown = N3.frac (-57146059187) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57146059187 : Int) * (-57146059187 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3265672080604107100969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G032082P07AtanDown * q11EdgeS003G032082P07AtanDown) = N3.frac (3265672080604107100969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P07AtanDown ^ 2) = (q11EdgeS003G032082P07AtanDown * q11EdgeS003G032082P07AtanDown) := pow_two q11EdgeS003G032082P07AtanDown
  have hBridge8 : (q11EdgeS003G032082P07AtanDown ^ 2) = N3.frac (3265672080604107100969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P07AtanDown ^ 2)) = N3.frac (-3265672080604107100969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3265672080604107100969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P07AtanH1 = N3.frac (1367853325767437173447173536368834702433039483601182276675638977790958230648767088861564072282061) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f8a3ffe4bdc16b14
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082P07AtanH2 = N3.frac (2712173255565653724101832009490970579443321707877817227593925917412202491) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_106815c0e1228ec6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-3265672080604107100969 : Int) * (2712173255565653724101832009490970579443321707877817227593925917412202491 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-8857068478461903096492797685759433931984915574004078954290183500706826983286390645423210313779 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082P07AtanDown ^ 2)) * q11EdgeS003G032082P07AtanH2) = N3.frac (-8857068478461903096492797685759433931984915574004078954290183500706826983286390645423210313779) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-8857068478461903096492797685759433931984915574004078954290183500706826983286390645423210313779 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1367853325767437173447173536368834702433039483601182276675638977790958230648767088861564072282061 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G032082P07AtanDown ^ 2)) * q11EdgeS003G032082P07AtanH2)) = N3.frac (1367853325767437173447173536368834702433039483601182276675638977790958230648767088861564072282061) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1367853325767437173447173536368834702433039483601182276675638977790958230648767088861564072282061 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1367853325767437173447173536368834702433039483601182276675638977790958230648767088861564072282061 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G032082P07AtanDown ^ 2)) * q11EdgeS003G032082P07AtanH2)) = q11EdgeS003G032082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082P07AtanDown ^ 2) 1 4 q11EdgeS003G032082P07AtanH2 q11EdgeS003G032082P07AtanH1 q11EdgeS003G032082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3f1a374455cd5cad : q11EdgeS003G032082P07AtanH0 = N3.frac (1243788595885456907387339266781963101645732622558003764371390042579229329821136798848668069848645241925919732894145513771) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G032082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P07AtanH0_exact : hsum (-q11EdgeS003G032082P07AtanDown ^ 2) 0 6 = q11EdgeS003G032082P07AtanH0 := by
  have hBridge1 : q11EdgeS003G032082P07AtanDown = N3.frac (-57146059187) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57146059187 : Int) * (-57146059187 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3265672080604107100969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G032082P07AtanDown * q11EdgeS003G032082P07AtanDown) = N3.frac (3265672080604107100969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P07AtanDown ^ 2) = (q11EdgeS003G032082P07AtanDown * q11EdgeS003G032082P07AtanDown) := pow_two q11EdgeS003G032082P07AtanDown
  have hBridge8 : (q11EdgeS003G032082P07AtanDown ^ 2) = N3.frac (3265672080604107100969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P07AtanDown ^ 2)) = N3.frac (-3265672080604107100969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3265672080604107100969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P07AtanH0 = N3.frac (1243788595885456907387339266781963101645732622558003764371390042579229329821136798848668069848645241925919732894145513771) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3f1a374455cd5cad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082P07AtanH1 = N3.frac (1367853325767437173447173536368834702433039483601182276675638977790958230648767088861564072282061) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f8a3ffe4bdc16b14
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-3265672080604107100969 : Int) * (1367853325767437173447173536368834702433039483601182276675638977790958230648767088861564072282061 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-4466960416320194057660723590586583699193517530341586069211892467275135899894833320935885106108885574834241838774417109 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082P07AtanDown ^ 2)) * q11EdgeS003G032082P07AtanH1) = N3.frac (-4466960416320194057660723590586583699193517530341586069211892467275135899894833320935885106108885574834241838774417109) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-4466960416320194057660723590586583699193517530341586069211892467275135899894833320935885106108885574834241838774417109 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1243788595885456907387339266781963101645732622558003764371390042579229329821136798848668069848645241925919732894145513771 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G032082P07AtanDown ^ 2)) * q11EdgeS003G032082P07AtanH1)) = N3.frac (1243788595885456907387339266781963101645732622558003764371390042579229329821136798848668069848645241925919732894145513771) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1243788595885456907387339266781963101645732622558003764371390042579229329821136798848668069848645241925919732894145513771 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1243788595885456907387339266781963101645732622558003764371390042579229329821136798848668069848645241925919732894145513771 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G032082P07AtanDown ^ 2)) * q11EdgeS003G032082P07AtanH1)) = q11EdgeS003G032082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082P07AtanDown ^ 2) 0 5 q11EdgeS003G032082P07AtanH1 q11EdgeS003G032082P07AtanH0 q11EdgeS003G032082P07AtanH1_exact hBridge33
theorem q11EdgeS003G032082P07AtanP0_exact : (q11EdgeS003G032082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G032082P07AtanP0 := by
  have hBridge1 : q11EdgeS003G032082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G032082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_22ee8ad8c3f4aa03 : q11EdgeS003G032082P07AtanP1 = N3.frac (3265672080604107100969) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G032082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P07AtanP1_exact : (q11EdgeS003G032082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G032082P07AtanP1 := by
  have hBridge1 : q11EdgeS003G032082P07AtanP1 = N3.frac (3265672080604107100969) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_22ee8ad8c3f4aa03
  have hBridge2 : q11EdgeS003G032082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G032082P07AtanDown = N3.frac (-57146059187) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57146059187 : Int) * (-57146059187 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3265672080604107100969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G032082P07AtanDown * q11EdgeS003G032082P07AtanDown) = N3.frac (3265672080604107100969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P07AtanDown ^ 2) = (q11EdgeS003G032082P07AtanDown * q11EdgeS003G032082P07AtanDown) := pow_two q11EdgeS003G032082P07AtanDown
  have hBridge10 : (q11EdgeS003G032082P07AtanDown ^ 2) = N3.frac (3265672080604107100969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3265672080604107100969 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3265672080604107100969 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P07AtanP0 * (q11EdgeS003G032082P07AtanDown ^ 2)) = N3.frac (3265672080604107100969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3265672080604107100969 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3265672080604107100969 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082P07AtanP0 * (q11EdgeS003G032082P07AtanDown ^ 2)) = q11EdgeS003G032082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P07AtanDown ^ 2) 0 q11EdgeS003G032082P07AtanP0 q11EdgeS003G032082P07AtanP1 q11EdgeS003G032082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_017611c82e7e277f : q11EdgeS003G032082P07AtanP2 = N3.frac (10664614138037157786293353880481169560738961) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G032082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P07AtanP2_exact : (q11EdgeS003G032082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G032082P07AtanP2 := by
  have hBridge1 : q11EdgeS003G032082P07AtanP2 = N3.frac (10664614138037157786293353880481169560738961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_017611c82e7e277f
  have hBridge2 : q11EdgeS003G032082P07AtanP1 = N3.frac (3265672080604107100969) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_22ee8ad8c3f4aa03
  have hBridge3 : q11EdgeS003G032082P07AtanDown = N3.frac (-57146059187) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57146059187 : Int) * (-57146059187 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3265672080604107100969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G032082P07AtanDown * q11EdgeS003G032082P07AtanDown) = N3.frac (3265672080604107100969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P07AtanDown ^ 2) = (q11EdgeS003G032082P07AtanDown * q11EdgeS003G032082P07AtanDown) := pow_two q11EdgeS003G032082P07AtanDown
  have hBridge10 : (q11EdgeS003G032082P07AtanDown ^ 2) = N3.frac (3265672080604107100969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3265672080604107100969 : Int) * (3265672080604107100969 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (10664614138037157786293353880481169560738961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P07AtanP1 * (q11EdgeS003G032082P07AtanDown ^ 2)) = N3.frac (10664614138037157786293353880481169560738961) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10664614138037157786293353880481169560738961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (10664614138037157786293353880481169560738961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082P07AtanP1 * (q11EdgeS003G032082P07AtanDown ^ 2)) = q11EdgeS003G032082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P07AtanDown ^ 2) 1 q11EdgeS003G032082P07AtanP1 q11EdgeS003G032082P07AtanP2 q11EdgeS003G032082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9667d2ec747565fc : q11EdgeS003G032082P07AtanP3 = N3.frac (34827132641003781315135450639325116057180574964041420891079153209) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G032082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P07AtanP3_exact : (q11EdgeS003G032082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G032082P07AtanP3 := by
  have hBridge1 : q11EdgeS003G032082P07AtanP3 = N3.frac (34827132641003781315135450639325116057180574964041420891079153209) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9667d2ec747565fc
  have hBridge2 : q11EdgeS003G032082P07AtanP2 = N3.frac (10664614138037157786293353880481169560738961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_017611c82e7e277f
  have hBridge3 : q11EdgeS003G032082P07AtanDown = N3.frac (-57146059187) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57146059187 : Int) * (-57146059187 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3265672080604107100969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G032082P07AtanDown * q11EdgeS003G032082P07AtanDown) = N3.frac (3265672080604107100969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P07AtanDown ^ 2) = (q11EdgeS003G032082P07AtanDown * q11EdgeS003G032082P07AtanDown) := pow_two q11EdgeS003G032082P07AtanDown
  have hBridge10 : (q11EdgeS003G032082P07AtanDown ^ 2) = N3.frac (3265672080604107100969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10664614138037157786293353880481169560738961 : Int) * (3265672080604107100969 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (34827132641003781315135450639325116057180574964041420891079153209 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P07AtanP2 * (q11EdgeS003G032082P07AtanDown ^ 2)) = N3.frac (34827132641003781315135450639325116057180574964041420891079153209) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34827132641003781315135450639325116057180574964041420891079153209 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (34827132641003781315135450639325116057180574964041420891079153209 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082P07AtanP2 * (q11EdgeS003G032082P07AtanDown ^ 2)) = q11EdgeS003G032082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P07AtanDown ^ 2) 2 q11EdgeS003G032082P07AtanP2 q11EdgeS003G032082P07AtanP3 q11EdgeS003G032082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9fbe5239a06cf733 : q11EdgeS003G032082P07AtanP4 = N3.frac (113733994713222029950083149519515508837976380666389900944793555899219084679000383359521) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G032082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P07AtanP4_exact : (q11EdgeS003G032082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G032082P07AtanP4 := by
  have hBridge1 : q11EdgeS003G032082P07AtanP4 = N3.frac (113733994713222029950083149519515508837976380666389900944793555899219084679000383359521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9fbe5239a06cf733
  have hBridge2 : q11EdgeS003G032082P07AtanP3 = N3.frac (34827132641003781315135450639325116057180574964041420891079153209) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9667d2ec747565fc
  have hBridge3 : q11EdgeS003G032082P07AtanDown = N3.frac (-57146059187) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57146059187 : Int) * (-57146059187 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3265672080604107100969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G032082P07AtanDown * q11EdgeS003G032082P07AtanDown) = N3.frac (3265672080604107100969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P07AtanDown ^ 2) = (q11EdgeS003G032082P07AtanDown * q11EdgeS003G032082P07AtanDown) := pow_two q11EdgeS003G032082P07AtanDown
  have hBridge10 : (q11EdgeS003G032082P07AtanDown ^ 2) = N3.frac (3265672080604107100969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34827132641003781315135450639325116057180574964041420891079153209 : Int) * (3265672080604107100969 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (113733994713222029950083149519515508837976380666389900944793555899219084679000383359521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P07AtanP3 * (q11EdgeS003G032082P07AtanDown ^ 2)) = N3.frac (113733994713222029950083149519515508837976380666389900944793555899219084679000383359521) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (113733994713222029950083149519515508837976380666389900944793555899219084679000383359521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (113733994713222029950083149519515508837976380666389900944793555899219084679000383359521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082P07AtanP3 * (q11EdgeS003G032082P07AtanDown ^ 2)) = q11EdgeS003G032082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P07AtanDown ^ 2) 3 q11EdgeS003G032082P07AtanP3 q11EdgeS003G032082P07AtanP4 q11EdgeS003G032082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_dc9934a1409660c0 : q11EdgeS003G032082P07AtanP5 = N3.frac (371417931150544303876738468110717235575904189375226103166245920258777367807837403422912977417839860174475849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G032082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P07AtanP5_exact : (q11EdgeS003G032082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G032082P07AtanP5 := by
  have hBridge1 : q11EdgeS003G032082P07AtanP5 = N3.frac (371417931150544303876738468110717235575904189375226103166245920258777367807837403422912977417839860174475849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_dc9934a1409660c0
  have hBridge2 : q11EdgeS003G032082P07AtanP4 = N3.frac (113733994713222029950083149519515508837976380666389900944793555899219084679000383359521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9fbe5239a06cf733
  have hBridge3 : q11EdgeS003G032082P07AtanDown = N3.frac (-57146059187) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57146059187 : Int) * (-57146059187 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3265672080604107100969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G032082P07AtanDown * q11EdgeS003G032082P07AtanDown) = N3.frac (3265672080604107100969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P07AtanDown ^ 2) = (q11EdgeS003G032082P07AtanDown * q11EdgeS003G032082P07AtanDown) := pow_two q11EdgeS003G032082P07AtanDown
  have hBridge10 : (q11EdgeS003G032082P07AtanDown ^ 2) = N3.frac (3265672080604107100969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (113733994713222029950083149519515508837976380666389900944793555899219084679000383359521 : Int) * (3265672080604107100969 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (371417931150544303876738468110717235575904189375226103166245920258777367807837403422912977417839860174475849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P07AtanP4 * (q11EdgeS003G032082P07AtanDown ^ 2)) = N3.frac (371417931150544303876738468110717235575904189375226103166245920258777367807837403422912977417839860174475849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (371417931150544303876738468110717235575904189375226103166245920258777367807837403422912977417839860174475849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (371417931150544303876738468110717235575904189375226103166245920258777367807837403422912977417839860174475849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082P07AtanP4 * (q11EdgeS003G032082P07AtanDown ^ 2)) = q11EdgeS003G032082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P07AtanDown ^ 2) 4 q11EdgeS003G032082P07AtanP4 q11EdgeS003G032082P07AtanP5 q11EdgeS003G032082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9a21def0d394e1c8 : q11EdgeS003G032082P07AtanP6 = N3.frac (1212929167994071019608559534892512288880380475700769839791578712735651359728398955480684623082250601539949110025890843668494997681) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G032082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P07AtanP6_exact : (q11EdgeS003G032082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G032082P07AtanP6 := by
  have hBridge1 : q11EdgeS003G032082P07AtanP6 = N3.frac (1212929167994071019608559534892512288880380475700769839791578712735651359728398955480684623082250601539949110025890843668494997681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9a21def0d394e1c8
  have hBridge2 : q11EdgeS003G032082P07AtanP5 = N3.frac (371417931150544303876738468110717235575904189375226103166245920258777367807837403422912977417839860174475849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_dc9934a1409660c0
  have hBridge3 : q11EdgeS003G032082P07AtanDown = N3.frac (-57146059187) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57146059187 : Int) * (-57146059187 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3265672080604107100969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G032082P07AtanDown * q11EdgeS003G032082P07AtanDown) = N3.frac (3265672080604107100969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P07AtanDown ^ 2) = (q11EdgeS003G032082P07AtanDown * q11EdgeS003G032082P07AtanDown) := pow_two q11EdgeS003G032082P07AtanDown
  have hBridge10 : (q11EdgeS003G032082P07AtanDown ^ 2) = N3.frac (3265672080604107100969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (371417931150544303876738468110717235575904189375226103166245920258777367807837403422912977417839860174475849 : Int) * (3265672080604107100969 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1212929167994071019608559534892512288880380475700769839791578712735651359728398955480684623082250601539949110025890843668494997681 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P07AtanP5 * (q11EdgeS003G032082P07AtanDown ^ 2)) = N3.frac (1212929167994071019608559534892512288880380475700769839791578712735651359728398955480684623082250601539949110025890843668494997681) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1212929167994071019608559534892512288880380475700769839791578712735651359728398955480684623082250601539949110025890843668494997681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1212929167994071019608559534892512288880380475700769839791578712735651359728398955480684623082250601539949110025890843668494997681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082P07AtanP5 * (q11EdgeS003G032082P07AtanDown ^ 2)) = q11EdgeS003G032082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P07AtanDown ^ 2) 5 q11EdgeS003G032082P07AtanP5 q11EdgeS003G032082P07AtanP6 q11EdgeS003G032082P07AtanP5_exact hBridge19
def q11EdgeS003G032082P07AtanSeries : QI := ⟨((-279264589647431987764769427350225072478573995575400288086307202130074260813941638536524807828093789595929351180090704850328802856686503146712832754182282509 : Rat) / (6435 * 2 ^ 507)), ((-279264589644911163180293546519301952448032181992834395486109071622593402147346597004928686282604829281344236770640644220923084761760925453539490636852077299 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS003G032082P07AtanShifted : QI := ⟨((92585975920584334813658773627756301363399716414259452797106386067180907516994635818408660865559327074777253005399396262518230463771538135088672809127684392579416014148227 : Rat) / (613689422607421875 * 2 ^ 507)), ((18517195184164947876030783259617174696928338776779824242242473468699807797962156514070631881495646135703424354419590658554666914114090158230774230618298110711740549204249 : Rat) / (122737884521484375 * 2 ^ 507))⟩
def q11EdgeS003G032082P07AtanPositive : QI := ⟨((62263263027541584385314670939132122376625765624489450861997838775554576807871763870306481496363894013175889352325153671838152615251604928987082116963366733538695136245479 : Rat) / (122737884521484375 * 2 ^ 507)), ((311316315137948326494354158288952322244943002595204940335454677813166157230944801305729019120653905942609662393809993922848330306369977404573870223084397916093304959184253 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS003G032082P07AtanValue : QI := ⟨((1331206005785 : Rat) / 1099511627776), ((1331206005787 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a33557b3131ea81e : q11EdgeS003G032082P07AtanSeries.lo = N3.frac (-279264589647431987764769427350225072478573995575400288086307202130074260813941638536524807828093789595929351180090704850328802856686503146712832754182282509) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G032082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_baf4df5925cc7066 : q11EdgeS003G032082P07AtanSeries.hi = N3.frac (-279264589644911163180293546519301952448032181992834395486109071622593402147346597004928686282604829281344236770640644220923084761760925453539490636852077299) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G032082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P07AtanSeries_exact : atser q11EdgeS003G032082P07AtanRatio = q11EdgeS003G032082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G032082P07AtanRatio q11EdgeS003G032082P07AtanDown q11EdgeS003G032082P07AtanUp q11EdgeS003G032082P07AtanH0 q11EdgeS003G032082P07AtanP6 q11EdgeS003G032082P07AtanSeries
    q11EdgeS003G032082P07AtanDown_exact q11EdgeS003G032082P07AtanUp_exact q11EdgeS003G032082P07AtanH0_exact q11EdgeS003G032082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082P07AtanDown = N3.frac (-57146059187) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G032082P07AtanUp = N3.frac (-114292118373) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G032082P07AtanH0 = N3.frac (1243788595885456907387339266781963101645732622558003764371390042579229329821136798848668069848645241925919732894145513771) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3f1a374455cd5cad
  have hBridge7 : q11EdgeS003G032082P07AtanP6 = N3.frac (1212929167994071019608559534892512288880380475700769839791578712735651359728398955480684623082250601539949110025890843668494997681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9a21def0d394e1c8
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-57146059187 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57146059186 rfl
  have hBridge11 : q11EdgeS003G032082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-57146059187 : Int) * (1243788595885456907387339266781963101645732622558003764371390042579229329821136798848668069848645241925919732894145513771 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (-71077616716585945102094867273971246430697133554676414459336257222695089418805027630629698975687731126864542925380070335748089564177 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G032082P07AtanDown * q11EdgeS003G032082P07AtanH0) = N3.frac (-71077616716585945102094867273971246430697133554676414459336257222695089418805027630629698975687731126864542925380070335748089564177) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G032082P07AtanDown) = N3.frac (57146059187) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-57146059187) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (57146059187 : Int) * (1212929167994071019608559534892512288880380475700769839791578712735651359728398955480684623082250601539949110025890843668494997681 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (69314122023827848551632180752780698943483064627475408566194064862160803288036114954648181505939079244768285186507533254681179344691853745347 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G032082P07AtanDown) * q11EdgeS003G032082P07AtanP6) = N3.frac (69314122023827848551632180752780698943483064627475408566194064862160803288036114954648181505939079244768285186507533254681179344691853745347) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (69314122023827848551632180752780698943483064627475408566194064862160803288036114954648181505939079244768285186507533254681179344691853745347 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (69314122023827848551632180752780698943483064627475408566194064862160803288036114954648181505939079244768285186507533254681179344691853745347 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G032082P07AtanDown) * q11EdgeS003G032082P07AtanP6) / (13 : Rat)) = N3.frac (69314122023827848551632180752780698943483064627475408566194064862160803288036114954648181505939079244768285186507533254681179344691853745347) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-71077616716585945102094867273971246430697133554676414459336257222695089418805027630629698975687731126864542925380070335748089564177 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (69314122023827848551632180752780698943483064627475408566194064862160803288036114954648181505939079244768285186507533254681179344691853745347 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-279264589647431987764769427350225072478573995575400288086307202130074260813941638536524807828093789595929351180090704850328802856686503146712832754182282509 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G032082P07AtanDown * q11EdgeS003G032082P07AtanH0) - (((-q11EdgeS003G032082P07AtanDown) * q11EdgeS003G032082P07AtanP6) / (13 : Rat))) = N3.frac (-279264589647431987764769427350225072478573995575400288086307202130074260813941638536524807828093789595929351180090704850328802856686503146712832754182282509) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-71077616716585945102094867273971246430697133554676414459336257222695089418805027630629698975687731126864542925380070335748089564177 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (69314122023827848551632180752780698943483064627475408566194064862160803288036114954648181505939079244768285186507533254681179344691853745347 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-279264589647363366783965837780158956619628742683446239852326001475593728689728099341269652074288687896238471491638384247994160398764368779161587818974388979 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G032082P07AtanDown * q11EdgeS003G032082P07AtanH0) + (((-q11EdgeS003G032082P07AtanDown) * q11EdgeS003G032082P07AtanP6) / (13 : Rat))) = N3.frac (-279264589647363366783965837780158956619628742683446239852326001475593728689728099341269652074288687896238471491638384247994160398764368779161587818974388979) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-114292118373 : Int) * 549755813888 - (-57146059187 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G032082P07AtanUp - q11EdgeS003G032082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-279264589647363366783965837780158956619628742683446239852326001475593728689728099341269652074288687896238471491638384247994160398764368779161587818974388979 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-279264589644911163180293546519301952448032181992834395486109071622593402147346597004928686282604829281344236770640644220923084761760925453539490636852077299 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G032082P07AtanDown * q11EdgeS003G032082P07AtanH0) + (((-q11EdgeS003G032082P07AtanDown) * q11EdgeS003G032082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G032082P07AtanUp - q11EdgeS003G032082P07AtanDown)) = N3.frac (-279264589644911163180293546519301952448032181992834395486109071622593402147346597004928686282604829281344236770640644220923084761760925453539490636852077299) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G032082P07AtanSeries.lo = N3.frac (-279264589647431987764769427350225072478573995575400288086307202130074260813941638536524807828093789595929351180090704850328802856686503146712832754182282509) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a33557b3131ea81e
  have hBridge53 : q11EdgeS003G032082P07AtanSeries.hi = N3.frac (-279264589644911163180293546519301952448032181992834395486109071622593402147346597004928686282604829281344236770640644220923084761760925453539490636852077299) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_baf4df5925cc7066
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-279264589647431987764769427350225072478573995575400288086307202130074260813941638536524807828093789595929351180090704850328802856686503146712832754182282509 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (-279264589647431987764769427350225072478573995575400288086307202130074260813941638536524807828093789595929351180090704850328802856686503146712832754182282509 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G032082P07AtanDown * q11EdgeS003G032082P07AtanH0) - (((-q11EdgeS003G032082P07AtanDown) * q11EdgeS003G032082P07AtanP6) / (13 : Rat))) = q11EdgeS003G032082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-279264589644911163180293546519301952448032181992834395486109071622593402147346597004928686282604829281344236770640644220923084761760925453539490636852077299 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (-279264589644911163180293546519301952448032181992834395486109071622593402147346597004928686282604829281344236770640644220923084761760925453539490636852077299 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G032082P07AtanDown * q11EdgeS003G032082P07AtanH0) + (((-q11EdgeS003G032082P07AtanDown) * q11EdgeS003G032082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G032082P07AtanUp - q11EdgeS003G032082P07AtanDown)) = q11EdgeS003G032082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_cc9d49e6f80dae17 : q11EdgeS003G032082P07AtanShifted.lo = N3.frac (92585975920584334813658773627756301363399716414259452797106386067180907516994635818408660865559327074777253005399396262518230463771538135088672809127684392579416014148227) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G032082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8c9815024ffe1701 : q11EdgeS003G032082P07AtanShifted.hi = N3.frac (18517195184164947876030783259617174696928338776779824242242473468699807797962156514070631881495646135703424354419590658554666914114090158230774230618298110711740549204249) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G032082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P07AtanShifted_exact : atanS q11EdgeS003G032082P07AtanReduced = q11EdgeS003G032082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G032082P07AtanReduced q11EdgeS003G032082P07AtanRatio q11EdgeS003G032082P07AtanIndex q11EdgeS003G032082P07AtanSeries q11EdgeS003G032082P07AtanShifted
    q11EdgeS003G032082P07AtanIndex_exact q11EdgeS003G032082P07AtanRatio_exact q11EdgeS003G032082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G032082P07AtanSeries.lo = N3.frac (-279264589647431987764769427350225072478573995575400288086307202130074260813941638536524807828093789595929351180090704850328802856686503146712832754182282509) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a33557b3131ea81e
  have hBridge9 : q11EdgeS003G032082P07AtanSeries.hi = N3.frac (-279264589644911163180293546519301952448032181992834395486109071622593402147346597004928686282604829281344236770640644220923084761760925453539490636852077299) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_baf4df5925cc7066
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((463647609000806116214 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (-279264589647431987764769427350225072478573995575400288086307202130074260813941638536524807828093789595929351180090704850328802856686503146712832754182282509 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (92585975920584334813658773627756301363399716414259452797106386067180907516994635818408660865559327074777253005399396262518230463771538135088672809127684392579416014148227 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS003G032082P07AtanSeries.lo) = N3.frac (92585975920584334813658773627756301363399716414259452797106386067180907516994635818408660865559327074777253005399396262518230463771538135088672809127684392579416014148227) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt18 : ((463647609000806116215 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (-279264589644911163180293546519301952448032181992834395486109071622593402147346597004928686282604829281344236770640644220923084761760925453539490636852077299 : Int) * 1000000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (18517195184164947876030783259617174696928338776779824242242473468699807797962156514070631881495646135703424354419590658554666914114090158230774230618298110711740549204249 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS003G032082P07AtanSeries.hi) = N3.frac (18517195184164947876030783259617174696928338776779824242242473468699807797962156514070631881495646135703424354419590658554666914114090158230774230618298110711740549204249) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G032082P07AtanShifted.lo = N3.frac (92585975920584334813658773627756301363399716414259452797106386067180907516994635818408660865559327074777253005399396262518230463771538135088672809127684392579416014148227) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cc9d49e6f80dae17
  have hBridge21 : q11EdgeS003G032082P07AtanShifted.hi = N3.frac (18517195184164947876030783259617174696928338776779824242242473468699807797962156514070631881495646135703424354419590658554666914114090158230774230618298110711740549204249) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8c9815024ffe1701
  have hInt22 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (92585975920584334813658773627756301363399716414259452797106386067180907516994635818408660865559327074777253005399396262518230463771538135088672809127684392579416014148227 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (92585975920584334813658773627756301363399716414259452797106386067180907516994635818408660865559327074777253005399396262518230463771538135088672809127684392579416014148227 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS003G032082P07AtanSeries.lo) = q11EdgeS003G032082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt27 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt28 : (18517195184164947876030783259617174696928338776779824242242473468699807797962156514070631881495646135703424354419590658554666914114090158230774230618298110711740549204249 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (18517195184164947876030783259617174696928338776779824242242473468699807797962156514070631881495646135703424354419590658554666914114090158230774230618298110711740549204249 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS003G032082P07AtanSeries.hi) = q11EdgeS003G032082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G032082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c1b648a60d3bc1ad : q11EdgeS003G032082P07AtanPositive.lo = N3.frac (62263263027541584385314670939132122376625765624489450861997838775554576807871763870306481496363894013175889352325153671838152615251604928987082116963366733538695136245479) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G032082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e9da300dbe89dd03 : q11EdgeS003G032082P07AtanPositive.hi = N3.frac (311316315137948326494354158288952322244943002595204940335454677813166157230944801305729019120653905942609662393809993922848330306369977404573870223084397916093304959184253) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G032082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P07AtanPositive_exact : atanP q11EdgeS003G032082P07AtanMagnitude = q11EdgeS003G032082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G032082P07AtanMagnitude q11EdgeS003G032082P07AtanReduced q11EdgeS003G032082P07AtanShifted q11EdgeS003G032082P07AtanPositive
    q11EdgeS003G032082P07AtanReduced_exact q11EdgeS003G032082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082P07AtanMagnitude = N3.frac (192080205412423568507) (72315220853125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (72315220853125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72315220853124999999 rfl
  have hInt7 : (1 : Int) * 72315220853125000000 < (192080205412423568507 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 119764984559298568506 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G032082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G032082P07AtanShifted.lo = N3.frac (92585975920584334813658773627756301363399716414259452797106386067180907516994635818408660865559327074777253005399396262518230463771538135088672809127684392579416014148227) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cc9d49e6f80dae17
  have hBridge24 : q11EdgeS003G032082P07AtanShifted.hi = N3.frac (18517195184164947876030783259617174696928338776779824242242473468699807797962156514070631881495646135703424354419590658554666914114090158230774230618298110711740549204249) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8c9815024ffe1701
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt32 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) - (18517195184164947876030783259617174696928338776779824242242473468699807797962156514070631881495646135703424354419590658554666914114090158230774230618298110711740549204249 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (62263263027541584385314670939132122376625765624489450861997838775554576807871763870306481496363894013175889352325153671838152615251604928987082116963366733538695136245479 : Int) * 100000000000000000000 * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G032082P07AtanShifted.hi) = N3.frac (62263263027541584385314670939132122376625765624489450861997838775554576807871763870306481496363894013175889352325153671838152615251604928987082116963366733538695136245479) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (92585975920584334813658773627756301363399716414259452797106386067180907516994635818408660865559327074777253005399396262518230463771538135088672809127684392579416014148227 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (311316315137948326494354158288952322244943002595204940335454677813166157230944801305729019120653905942609662393809993922848330306369977404573870223084397916093304959184253 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G032082P07AtanShifted.lo) = N3.frac (311316315137948326494354158288952322244943002595204940335454677813166157230944801305729019120653905942609662393809993922848330306369977404573870223084397916093304959184253) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G032082P07AtanPositive.lo = N3.frac (62263263027541584385314670939132122376625765624489450861997838775554576807871763870306481496363894013175889352325153671838152615251604928987082116963366733538695136245479) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c1b648a60d3bc1ad
  have hBridge46 : q11EdgeS003G032082P07AtanPositive.hi = N3.frac (311316315137948326494354158288952322244943002595204940335454677813166157230944801305729019120653905942609662393809993922848330306369977404573870223084397916093304959184253) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e9da300dbe89dd03
  have hInt47 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (62263263027541584385314670939132122376625765624489450861997838775554576807871763870306481496363894013175889352325153671838152615251604928987082116963366733538695136245479 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (62263263027541584385314670939132122376625765624489450861997838775554576807871763870306481496363894013175889352325153671838152615251604928987082116963366733538695136245479 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G032082P07AtanShifted.hi) = q11EdgeS003G032082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (311316315137948326494354158288952322244943002595204940335454677813166157230944801305729019120653905942609662393809993922848330306369977404573870223084397916093304959184253 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (311316315137948326494354158288952322244943002595204940335454677813166157230944801305729019120653905942609662393809993922848330306369977404573870223084397916093304959184253 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G032082P07AtanShifted.lo) = q11EdgeS003G032082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G032082P07AtanValue_exact : atanI q11EdgeS003G032082P07AtanArgument = q11EdgeS003G032082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G032082P07AtanArgument q11EdgeS003G032082P07AtanMagnitude q11EdgeS003G032082P07AtanPositive q11EdgeS003G032082P07AtanValue
    q11EdgeS003G032082P07AtanMagnitude_exact q11EdgeS003G032082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082P07AtanArgument = N3.frac (192080205412423568507) (72315220853125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (72315220853125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72315220853124999999 rfl
  have hInt7 : (0 : Int) * 72315220853125000000 ≤ (192080205412423568507 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 192080205412423568507 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G032082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G032082P07AtanPositive.lo = N3.frac (62263263027541584385314670939132122376625765624489450861997838775554576807871763870306481496363894013175889352325153671838152615251604928987082116963366733538695136245479) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c1b648a60d3bc1ad
  have hBridge10 : q11EdgeS003G032082P07AtanPositive.hi = N3.frac (311316315137948326494354158288952322244943002595204940335454677813166157230944801305729019120653905942609662393809993922848330306369977404573870223084397916093304959184253) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e9da300dbe89dd03
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1331206005785 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) ≤ (62263263027541584385314670939132122376625765624489450861997838775554576807871763870306481496363894013175889352325153671838152615251604928987082116963366733538695136245479 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 46099846422526016543625875646630156504421701159126718195098970309408277119309675475430031214891682519174784820755563366196536467399692102053773953802741936280712410824704 rfl
  have hInt13 : (62263263027541584385314670939132122376625765624489450861997838775554576807871763870306481496363894013175889352325153671838152615251604928987082116963366733538695136245479 : Int) * 1099511627776 < ((1331206005785 : Int)+1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5326590495959513079262004478090547949958405203878950555694437780676246757311615444183843404535058816923740111766040776733915304750631394767927889550858063719287589175295 rfl
  have hBridge14 : (rdn q11EdgeS003G032082P07AtanPositive.lo) = N3.frac (1331206005785) 1099511627776 := root129_rdn_cert (1331206005785 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1331206005787 : Int)-1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) < (311316315137948326494354158288952322244943002595204940335454677813166157230944801305729019120653905942609662393809993922848330306369977404573870223084397916093304959184253 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 237694665165659517429208311534976147221677903455287277129364036697984491735519860137638389163657776061740043248252649556879164940344873151006067933004002368251257136611327 rfl
  have hInt17 : (311316315137948326494354158288952322244943002595204940335454677813166157230944801305729019120653905942609662393809993922848330306369977404573870223084397916093304959184253 : Int) * 1099511627776 ≤ (1331206005787 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 19437519426768130685231089088627375050222628359741066624603003752438127647586594460430983933475930618752581414355371157773093920406744333102441283763997631748742863388672 rfl
  have hBridge18 : (rup q11EdgeS003G032082P07AtanPositive.hi) = N3.frac (1331206005787) 1099511627776 := root129_rup_cert (1331206005787 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G032082P07AtanValue.lo = N3.frac (1331206005785) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G032082P07AtanValue.hi = N3.frac (1331206005787) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1331206005785 : Int) * 1099511627776 = (1331206005785 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G032082P07AtanPositive.lo) = q11EdgeS003G032082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1331206005787 : Int) * 1099511627776 = (1331206005787 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G032082P07AtanPositive.hi) = q11EdgeS003G032082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G032082P07 : EV := ⟨⟨((-3160085627 : Rat) / 8589934592), ((-404490960251 : Rat) / 1099511627776)⟩, ⟨((511710406023 : Rat) / 2199023255552), ((127927601507 : Rat) / 549755813888)⟩, ⟨((1331206005785 : Rat) / 1099511627776), ((1331206005787 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G032082P07AtU_exact : edge q11EdgeS003G032082P07U q11EdgeS003G032082Y = q11EdgeS003G032082P07 := by
  refine q11Edge082_exact q11EdgeS003G032082P07U q11EdgeS003G032082Y q11EdgeS003G032082P07LogArgument q11EdgeS003G032082P07AtanArgument q11EdgeS003G032082P07LogValue q11EdgeS003G032082P07AtanValue q11EdgeS003G032082P07
    q11EdgeS003G032082P07LogArgument_exact q11EdgeS003G032082P07AtanArgument_exact q11EdgeS003G032082P07LogValue_exact q11EdgeS003G032082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082P07U = N3.frac (192080205412423568507) (162632171100671605625) := rfl
  have hBridge5 : q11EdgeS003G032082Y = N3.frac (115704353365000000) (260211473761074569) := rfl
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
  have hInt17 : 0 < (162632171100671605625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 162632171100671605624 rfl
  have hInt18 : (0 : Int) * 162632171100671605625 ≤ (192080205412423568507 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 192080205412423568507 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G032082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (260211473761074569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260211473761074568 rfl
  have hInt22 : (0 : Int) * 260211473761074569 ≤ (115704353365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115704353365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G032082P07LogValue.lo = N3.frac (511710406023) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G032082P07LogValue.hi = N3.frac (127927601507) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (511710406023 : Int) * (2199023255552 : Int) = (511710406023 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P07LogValue.lo) = N3.frac (511710406023) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (127927601507 : Int) * (549755813888 : Int) = (127927601507 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P07LogValue.hi) = N3.frac (127927601507) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G032082P07AtanValue.lo = N3.frac (1331206005785) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G032082P07AtanValue.hi = N3.frac (1331206005787) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((511710406023 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1687312849529 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1687312849529) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (162632171100671605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (357631926351288765335134535680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (192080205412423568507 : Int) * (-1687312849529 : Int) * (357631926351288765335134535680000 : Int) = (-324099398732552060035464914183203 : Int) * 162632171100671605625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G032082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P07LogValue.lo) - (1 : Rat))) = N3.frac (-324099398732552060035464914183203) (357631926351288765335134535680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4470399079391109566689181696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (115704353365000000 : Int) * (1331206005785 : Int) * (4470399079391109566689181696 : Int) = (2406661407733716784633203125 : Int) * 260211473761074569 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G032082Y * q11EdgeS003G032082P07AtanValue.lo) = N3.frac (2406661407733716784633203125) (4470399079391109566689181696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (357631926351288765335134535680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4470399079391109566689181696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (357631926351288765335134535680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-324099398732552060035464914183203 : Int) * 4470399079391109566689181696 + (2406661407733716784633203125 : Int) * 357631926351288765335134535680000) * (357631926351288765335134535680000 : Int) = (-131566486113854717264808664183203 : Int) * 357631926351288765335134535680000 * 4470399079391109566689181696 := rfl
  have hBridge57 : ((q11EdgeS003G032082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082P07AtanValue.lo)) = N3.frac (-131566486113854717264808664183203) (357631926351288765335134535680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((127927601507 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-421828212381 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P07LogValue.hi) - (1 : Rat)) = N3.frac (-421828212381) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (162632171100671605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (89407981587822191333783633920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (192080205412423568507 : Int) * (-421828212381 : Int) * (89407981587822191333783633920000 : Int) = (-81024849682897914752100699085167 : Int) * 162632171100671605625 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G032082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P07LogValue.hi) - (1 : Rat))) = N3.frac (-81024849682897914752100699085167) (89407981587822191333783633920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4470399079391109566689181696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (115704353365000000 : Int) * (1331206005787 : Int) * (4470399079391109566689181696 : Int) = (2406661407737332545675859375 : Int) * 260211473761074569 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G032082Y * q11EdgeS003G032082P07AtanValue.hi) = N3.frac (2406661407737332545675859375) (4470399079391109566689181696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (89407981587822191333783633920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4470399079391109566689181696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (89407981587822191333783633920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-81024849682897914752100699085167 : Int) * 4470399079391109566689181696 + (2406661407737332545675859375 : Int) * 89407981587822191333783633920000) * (89407981587822191333783633920000 : Int) = (-32891621528151263838583511585167 : Int) * 89407981587822191333783633920000 * 4470399079391109566689181696 := rfl
  have hBridge77 : ((q11EdgeS003G032082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082P07AtanValue.hi)) = N3.frac (-32891621528151263838583511585167) (89407981587822191333783633920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (357631926351288765335134535680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-404490960256 : Int) * 357631926351288765335134535680000 ≤ (-131566486113854717264808664183203 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 222962427747189194890213926633472 rfl
  have hInt80 : (-131566486113854717264808664183203 : Int) * 1099511627776 < ((-404490960256 : Int)+1) * 357631926351288765335134535680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134669498604099570444920609046527 rfl
  have hBridge81 : (rdn ((q11EdgeS003G032082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082P07AtanValue.lo))) = N3.frac (-404490960256) 1099511627776 := root129_rdn_cert (-404490960256 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (89407981587822191333783633920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-404490960251 : Int)-1) * 89407981587822191333783633920000 < (-32891621528151263838583511585167 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41613130924411795581716721041407 rfl
  have hInt84 : (-32891621528151263838583511585167 : Int) * 1099511627776 ≤ (-404490960251 : Int) * 89407981587822191333783633920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47794850663410395752066912878592 rfl
  have hBridge85 : (rup ((q11EdgeS003G032082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082P07AtanValue.hi))) = N3.frac (-404490960251) 1099511627776 := root129_rup_cert (-404490960251 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G032082P07.g.lo = N3.frac (-3160085627) (8589934592) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-404490960256 : Int) * 8589934592 = (-3160085627 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G032082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082P07AtanValue.lo))) = q11EdgeS003G032082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G032082P07.g.hi = N3.frac (-404490960251) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-404490960251 : Int) * 1099511627776 = (-404490960251 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G032082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082P07AtanValue.hi))) = q11EdgeS003G032082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G032082P07.l.lo = N3.frac (511710406023) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (511710406023 : Int) * 2199023255552 = (511710406023 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P07LogValue.lo) = q11EdgeS003G032082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G032082P07.l.hi = N3.frac (127927601507) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (127927601507 : Int) * 549755813888 = (127927601507 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P07LogValue.hi) = q11EdgeS003G032082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G032082P07.a.lo = N3.frac (1331206005785) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1331206005785 : Int) * 1099511627776 = (1331206005785 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G032082P07AtanValue.lo = q11EdgeS003G032082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G032082P07.a.hi = N3.frac (1331206005787) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1331206005787 : Int) * 1099511627776 = (1331206005787 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G032082P07AtanValue.hi = q11EdgeS003G032082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G032082P07_exact : edge (q11EdgeS003G032082X - pinnedEdge 7) q11EdgeS003G032082Y = q11EdgeS003G032082P07 := by
  rw [q11EdgeS003G032082P07U_exact]
  exact q11EdgeS003G032082P07AtU_exact

end Li2Lean.P0.Q11Data
end
