/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G013.Coordinates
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
def q11EdgeS002G013082P00U : Rat := ((168307402970400197199 : Rat) / 78528165991004005000)
def q11EdgeS002G013082P00LogArgument : Rat := ((28492557111314435140605839219858087445601 : Rat) / 6166672853910678022690587926040025000000)
def q11EdgeS002G013082P00AtanArgument : Rat := ((168307402970400197199 : Rat) / 12852051068750000000)
theorem q11EdgeS002G013082P00U_exact : q11EdgeS002G013082X - pinnedEdge 0 = q11EdgeS002G013082P00U := by
  have hBridge1 : q11EdgeS002G013082X = N3.frac (187939444468151198449) (78528165991004005000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187939444468151198449 : Int) * 32 - (8 : Int) * 78528165991004005000) * (78528165991004005000 : Int) = (168307402970400197199 : Int) * 78528165991004005000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G013082X - pinnedEdge 0) = N3.frac (168307402970400197199) (78528165991004005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G013082P00U = N3.frac (168307402970400197199) (78528165991004005000) := rfl
  have hInt9 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (168307402970400197199 : Int) * 78528165991004005000 = (168307402970400197199 : Int) * 78528165991004005000 := rfl
  have hBridge12 : (q11EdgeS002G013082X - pinnedEdge 0) = q11EdgeS002G013082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G013082P00LogArgument_exact : q11EdgeS002G013082P00U ^ 2 + q11EdgeS002G013082Y ^ 2 = q11EdgeS002G013082P00LogArgument := by
  have hBridge1 : q11EdgeS002G013082P00U = N3.frac (168307402970400197199) (78528165991004005000) := rfl
  have hInt2 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (168307402970400197199 : Int) * (168307402970400197199 : Int) * (6166672853910678022690587926040025000000 : Int) = (28327381894640677123379276719858087445601 : Int) * 78528165991004005000 * 78528165991004005000 := rfl
  have hBridge6 : (q11EdgeS002G013082P00U * q11EdgeS002G013082P00U) = N3.frac (28327381894640677123379276719858087445601) (6166672853910678022690587926040025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P00U ^ 2) = (q11EdgeS002G013082P00U * q11EdgeS002G013082P00U) := pow_two q11EdgeS002G013082P00U
  have hBridge8 : (q11EdgeS002G013082P00U ^ 2) = N3.frac (28327381894640677123379276719858087445601) (6166672853910678022690587926040025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082Y = N3.frac (2570410213750000) (15705633198200801) := rfl
  have hInt10 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (246666914156427120907623517041601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2570410213750000 : Int) * (2570410213750000 : Int) * (246666914156427120907623517041601 : Int) = (6607008666950320689062500000000 : Int) * 15705633198200801 * 15705633198200801 := rfl
  have hBridge14 : (q11EdgeS002G013082Y * q11EdgeS002G013082Y) = N3.frac (6607008666950320689062500000000) (246666914156427120907623517041601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G013082Y ^ 2) = (q11EdgeS002G013082Y * q11EdgeS002G013082Y) := pow_two q11EdgeS002G013082Y
  have hBridge16 : (q11EdgeS002G013082Y ^ 2) = N3.frac (6607008666950320689062500000000) (246666914156427120907623517041601) := hBridge15.trans hBridge14
  have hInt17 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (246666914156427120907623517041601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((28327381894640677123379276719858087445601 : Int) * 246666914156427120907623517041601 + (6607008666950320689062500000000 : Int) * 6166672853910678022690587926040025000000) * (6166672853910678022690587926040025000000 : Int) = (28492557111314435140605839219858087445601 : Int) * 6166672853910678022690587926040025000000 * 246666914156427120907623517041601 := rfl
  have hBridge21 : ((q11EdgeS002G013082P00U ^ 2) + (q11EdgeS002G013082Y ^ 2)) = N3.frac (28492557111314435140605839219858087445601) (6166672853910678022690587926040025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G013082P00LogArgument = N3.frac (28492557111314435140605839219858087445601) (6166672853910678022690587926040025000000) := rfl
  have hInt23 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28492557111314435140605839219858087445601 : Int) * 6166672853910678022690587926040025000000 = (28492557111314435140605839219858087445601 : Int) * 6166672853910678022690587926040025000000 := rfl
  have hBridge26 : ((q11EdgeS002G013082P00U ^ 2) + (q11EdgeS002G013082Y ^ 2)) = q11EdgeS002G013082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G013082P00AtanArgument_exact : q11EdgeS002G013082P00U / q11EdgeS002G013082Y = q11EdgeS002G013082P00AtanArgument := by
  have hBridge1 : q11EdgeS002G013082P00U = N3.frac (168307402970400197199) (78528165991004005000) := rfl
  have hBridge2 : q11EdgeS002G013082Y = N3.frac (2570410213750000) (15705633198200801) := rfl
  have hInt3 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2570410213750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (168307402970400197199 : Int) * 15705633198200801 * (12852051068750000000 : Int) = (168307402970400197199 : Int) * 78528165991004005000 * (2570410213750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G013082P00U / q11EdgeS002G013082Y) = N3.frac (168307402970400197199) (12852051068750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G013082P00AtanArgument = N3.frac (168307402970400197199) (12852051068750000000) := rfl
  have hInt10 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (168307402970400197199 : Int) * 12852051068750000000 = (168307402970400197199 : Int) * 12852051068750000000 := rfl
  have hBridge13 : (q11EdgeS002G013082P00U / q11EdgeS002G013082Y) = q11EdgeS002G013082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G013082P00LogK : Int := 2
def q11EdgeS002G013082P00LogDown : Rat := ((1270048638509 : Rat) / 1099511627776)
def q11EdgeS002G013082P00LogUp : Rat := ((635024319255 : Rat) / 549755813888)
def q11EdgeS002G013082P00LogY : Rat := ((170537010733 : Rat) / 2369560266285)
theorem q11EdgeS002G013082P00LogK_exact : logRed q11EdgeS002G013082P00LogArgument = q11EdgeS002G013082P00LogK := by
  have hBridge1 : q11EdgeS002G013082P00LogArgument = N3.frac (28492557111314435140605839219858087445601) (6166672853910678022690587926040025000000) := rfl
  have hInt2 : (6166672853910678022690587926040025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2505061246320931927151865871681055914401 : Int) * 28492557111314435140605839219858087445601 + (-11574410110449734593880308325479525838696 : Int) * 6166672853910678022690587926040025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G013082P00LogArgument.num = (28492557111314435140605839219858087445601 : Int) ∧ q11EdgeS002G013082P00LogArgument.den = (6166672853910678022690587926040025000000 : Nat) := N3.canonical hInt2 (2505061246320931927151865871681055914401) (-11574410110449734593880308325479525838696) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 28492557111314435140605839219858087445601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (28492557111314435140605839219858087445601 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 28492557111314435140605839219858087445601 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6166672853910678022690587926040025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6166672853910678022690587926040025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6166672853910678022690587926040025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24666691415642712090762351704160100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28492557111314435140605839219858087445601 : Int) * 1 * (24666691415642712090762351704160100000000 : Int) = (28492557111314435140605839219858087445601 : Int) * 6166672853910678022690587926040025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G013082P00LogArgument / pow2z (2 : Int)) = N3.frac (28492557111314435140605839219858087445601) (24666691415642712090762351704160100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (24666691415642712090762351704160100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24666691415642712090762351704160099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (28492557111314435140605839219858087445601 : Int) * 3 ≤ (4 : Int) * 24666691415642712090762351704160100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13189094328627542941231889157066137663197 rfl
  have hBridge42 : (q11EdgeS002G013082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (24666691415642712090762351704160100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24666691415642712090762351704160099999999 rfl
  have hInt45 : (2 : Int) * 24666691415642712090762351704160100000000 ≤ (28492557111314435140605839219858087445601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36144288502657881240292814251254062336803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G013082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G013082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G013082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 28492557111314435140605839219858087445601 : Int) - (Nat.log2 6166672853910678022690587926040025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G013082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G013082P00LogDown_exact : rdn (q11EdgeS002G013082P00LogArgument / pow2z q11EdgeS002G013082P00LogK) = q11EdgeS002G013082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G013082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G013082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G013082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P00LogArgument = N3.frac (28492557111314435140605839219858087445601) (6166672853910678022690587926040025000000) := rfl
  have hInt10 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24666691415642712090762351704160100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28492557111314435140605839219858087445601 : Int) * 1 * (24666691415642712090762351704160100000000 : Int) = (28492557111314435140605839219858087445601 : Int) * 6166672853910678022690587926040025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P00LogArgument / pow2z q11EdgeS002G013082P00LogK) = N3.frac (28492557111314435140605839219858087445601) (24666691415642712090762351704160100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24666691415642712090762351704160100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1270048638509 : Int) * 24666691415642712090762351704160100000000 ≤ (28492557111314435140605839219858087445601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3314692352504097693156714669614460613376 rfl
  have hInt18 : (28492557111314435140605839219858087445601 : Int) * 1099511627776 < ((1270048638509 : Int)+1) * 24666691415642712090762351704160100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21351999063138614397605637034545639386623 rfl
  have hBridge19 : (rdn (q11EdgeS002G013082P00LogArgument / pow2z q11EdgeS002G013082P00LogK)) = N3.frac (1270048638509) 1099511627776 := root129_rdn_cert (1270048638509 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G013082P00LogDown = N3.frac (1270048638509) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1270048638509 : Int) * 1099511627776 = (1270048638509 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G013082P00LogArgument / pow2z q11EdgeS002G013082P00LogK)) = q11EdgeS002G013082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G013082P00LogUp_exact : rup (q11EdgeS002G013082P00LogArgument / pow2z q11EdgeS002G013082P00LogK) = q11EdgeS002G013082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G013082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G013082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G013082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P00LogArgument = N3.frac (28492557111314435140605839219858087445601) (6166672853910678022690587926040025000000) := rfl
  have hInt10 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24666691415642712090762351704160100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28492557111314435140605839219858087445601 : Int) * 1 * (24666691415642712090762351704160100000000 : Int) = (28492557111314435140605839219858087445601 : Int) * 6166672853910678022690587926040025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P00LogArgument / pow2z q11EdgeS002G013082P00LogK) = N3.frac (28492557111314435140605839219858087445601) (24666691415642712090762351704160100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24666691415642712090762351704160100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1270048638510 : Int)-1) * 24666691415642712090762351704160100000000 < (28492557111314435140605839219858087445601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3314692352504097693156714669614460613375 rfl
  have hInt18 : (28492557111314435140605839219858087445601 : Int) * 1099511627776 ≤ (1270048638510 : Int) * 24666691415642712090762351704160100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21351999063138614397605637034545639386624 rfl
  have hBridge19 : (rup (q11EdgeS002G013082P00LogArgument / pow2z q11EdgeS002G013082P00LogK)) = N3.frac (1270048638510) 1099511627776 := root129_rup_cert (1270048638510 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G013082P00LogUp = N3.frac (635024319255) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1270048638510 : Int) * 549755813888 = (635024319255 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G013082P00LogArgument / pow2z q11EdgeS002G013082P00LogK)) = q11EdgeS002G013082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G013082P00LogY_exact : logCoordinate q11EdgeS002G013082P00LogDown = q11EdgeS002G013082P00LogY := by
  have hBridge1 : q11EdgeS002G013082P00LogDown = N3.frac (1270048638509) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1270048638509 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (170537010733 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G013082P00LogDown - (1 : Rat)) = N3.frac (170537010733) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1270048638509 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2369560266285 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G013082P00LogDown + (1 : Rat)) = N3.frac (2369560266285) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2369560266285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2369560266285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (170537010733 : Int) * 1099511627776 * (2369560266285 : Int) = (170537010733 : Int) * 1099511627776 * (2369560266285 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G013082P00LogDown - (1 : Rat)) / (q11EdgeS002G013082P00LogDown + (1 : Rat))) = N3.frac (170537010733) (2369560266285) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G013082P00LogDown = ((q11EdgeS002G013082P00LogDown - (1 : Rat)) / (q11EdgeS002G013082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G013082P00LogDown = N3.frac (170537010733) (2369560266285) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G013082P00LogY = N3.frac (170537010733) (2369560266285) := rfl
  have hInt23 : (2369560266285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2369560266285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (170537010733 : Int) * 2369560266285 = (170537010733 : Int) * 2369560266285 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G013082P00LogDown = q11EdgeS002G013082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G013082P00LogH0 : Rat := ((143482382847903881836415106124322001894110935773319710016163297683181928156215141750048510616845144447395198556376002581478356 : Rat) / 143234309456384234210880533073544777624108409309064449795689398855755482449591967727575066439393448567792094948285072177734375)
def q11EdgeS002G013082P00LogH1 : Rat := ((8529879417201514886881744903187990411210086306997518706598348434289877286943340295962984495872163429 : Rat) / 25510063578422432461611400975167664477213335353936798737527468788501594699760386065771124300218359375)
def q11EdgeS002G013082P00LogH2 : Rat := ((912045104540333390726031455771057878143596002904029175865473912142973311136 : Rat) / 4543348212065883080242687634201315473702344529128204606032579107163577984375)
def q11EdgeS002G013082P00LogH3 : Rat := ((116063575966781754759825133224717637677177122583949 : Rat) / 809171365356462940365106385000557121767215906849375)
def q11EdgeS002G013082P00LogH4 : Rat := ((2297211861458917311092188 : Rat) / 20587658137041013728237825)
def q11EdgeS002G013082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G013082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G013082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G013082P00LogP1 : Rat := ((29082872029747357197289 : Rat) / 5614815855556640107701225)
def q11EdgeS002G013082P00LogP2 : Rat := ((845813445498661164298974728239101669268949521 : Rat) / 31526157091810244429809339675346381367553866500625)
def q11EdgeS002G013082P00LogP3 : Rat := ((24598684196477253498196457278035197660622156368307811644567779048569 : Rat) / 177013566703865574554909907826025278196195241394605374261009575603775765625)
def q11EdgeS002G013082P00LogP4 : Rat := ((715400384586316659775516606499715801249215757325859181523434780020608695768034942846129441 : Rat) / 993898580977497368634210427603934979631688390413122028734836446305256936354300755809264583125390625)
def q11EdgeS002G013082P00LogP5 : Rat := ((20805897834955891147085983668745262527535844088714922682125044659254370392175140480123291840732806388807468285449 : Rat) / 5580557511287697436787553236631614712627600362690822719312573981393070744789297443931496095041303190952938764218898916015625)
def q11EdgeS002G013082P00LogP6 : Rat := ((605095264198019782583369587198327945102503127532467924052500982490428072709770457811343631511896850990979890015843932522865918860947761 : Rat) / 31333802797223867168633678229545522087730889578616987611294202522310342913777620521037978062968225623559389659057203420042074826706893906054931640625)
theorem q11EdgeS002G013082P00LogH6_exact : hsum (q11EdgeS002G013082P00LogY ^ 2) 6 0 = q11EdgeS002G013082P00LogH6 := by
  have hBridge1 : q11EdgeS002G013082P00LogY = N3.frac (170537010733) (2369560266285) := rfl
  have hInt2 : (2369560266285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2369560266285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5614815855556640107701225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (170537010733 : Int) * (170537010733 : Int) * (5614815855556640107701225 : Int) = (29082872029747357197289 : Int) * 2369560266285 * 2369560266285 := rfl
  have hBridge6 : (q11EdgeS002G013082P00LogY * q11EdgeS002G013082P00LogY) = N3.frac (29082872029747357197289) (5614815855556640107701225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P00LogY ^ 2) = (q11EdgeS002G013082P00LogY * q11EdgeS002G013082P00LogY) := pow_two q11EdgeS002G013082P00LogY
  have hBridge8 : (q11EdgeS002G013082P00LogY ^ 2) = N3.frac (29082872029747357197289) (5614815855556640107701225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G013082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G013082P00LogH5_exact : hsum (q11EdgeS002G013082P00LogY ^ 2) 5 1 = q11EdgeS002G013082P00LogH5 := by
  have hBridge1 : q11EdgeS002G013082P00LogY = N3.frac (170537010733) (2369560266285) := rfl
  have hInt2 : (2369560266285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2369560266285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5614815855556640107701225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (170537010733 : Int) * (170537010733 : Int) * (5614815855556640107701225 : Int) = (29082872029747357197289 : Int) * 2369560266285 * 2369560266285 := rfl
  have hBridge6 : (q11EdgeS002G013082P00LogY * q11EdgeS002G013082P00LogY) = N3.frac (29082872029747357197289) (5614815855556640107701225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P00LogY ^ 2) = (q11EdgeS002G013082P00LogY * q11EdgeS002G013082P00LogY) := pow_two q11EdgeS002G013082P00LogY
  have hBridge8 : (q11EdgeS002G013082P00LogY ^ 2) = N3.frac (29082872029747357197289) (5614815855556640107701225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5614815855556640107701225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29082872029747357197289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5614815855556640107701225 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G013082P00LogY ^ 2) * q11EdgeS002G013082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G013082P00LogY ^ 2) * q11EdgeS002G013082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G013082P00LogY ^ 2) * q11EdgeS002G013082P00LogH6)) = q11EdgeS002G013082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082P00LogY ^ 2) 5 0 q11EdgeS002G013082P00LogH6 q11EdgeS002G013082P00LogH5 q11EdgeS002G013082P00LogH6_exact hBridge32
theorem q11EdgeS002G013082P00LogH4_exact : hsum (q11EdgeS002G013082P00LogY ^ 2) 4 2 = q11EdgeS002G013082P00LogH4 := by
  have hBridge1 : q11EdgeS002G013082P00LogY = N3.frac (170537010733) (2369560266285) := rfl
  have hInt2 : (2369560266285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2369560266285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5614815855556640107701225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (170537010733 : Int) * (170537010733 : Int) * (5614815855556640107701225 : Int) = (29082872029747357197289 : Int) * 2369560266285 * 2369560266285 := rfl
  have hBridge6 : (q11EdgeS002G013082P00LogY * q11EdgeS002G013082P00LogY) = N3.frac (29082872029747357197289) (5614815855556640107701225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P00LogY ^ 2) = (q11EdgeS002G013082P00LogY * q11EdgeS002G013082P00LogY) := pow_two q11EdgeS002G013082P00LogY
  have hBridge8 : (q11EdgeS002G013082P00LogY ^ 2) = N3.frac (29082872029747357197289) (5614815855556640107701225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P00LogH4 = N3.frac (2297211861458917311092188) (20587658137041013728237825) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5614815855556640107701225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61762974411123041184713475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29082872029747357197289 : Int) * (1 : Int) * (61762974411123041184713475 : Int) = (29082872029747357197289 : Int) * 5614815855556640107701225 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G013082P00LogY ^ 2) * q11EdgeS002G013082P00LogH5) = N3.frac (29082872029747357197289) (61762974411123041184713475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61762974411123041184713475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20587658137041013728237825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61762974411123041184713475 + (29082872029747357197289 : Int) * 9) * (20587658137041013728237825 : Int) = (2297211861458917311092188 : Int) * 9 * 61762974411123041184713475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G013082P00LogY ^ 2) * q11EdgeS002G013082P00LogH5)) = N3.frac (2297211861458917311092188) (20587658137041013728237825) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20587658137041013728237825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20587658137041013728237825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2297211861458917311092188 : Int) * 20587658137041013728237825 = (2297211861458917311092188 : Int) * 20587658137041013728237825 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G013082P00LogY ^ 2) * q11EdgeS002G013082P00LogH5)) = q11EdgeS002G013082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082P00LogY ^ 2) 4 1 q11EdgeS002G013082P00LogH5 q11EdgeS002G013082P00LogH4 q11EdgeS002G013082P00LogH5_exact hBridge32
theorem q11EdgeS002G013082P00LogH3_exact : hsum (q11EdgeS002G013082P00LogY ^ 2) 3 3 = q11EdgeS002G013082P00LogH3 := by
  have hBridge1 : q11EdgeS002G013082P00LogY = N3.frac (170537010733) (2369560266285) := rfl
  have hInt2 : (2369560266285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2369560266285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5614815855556640107701225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (170537010733 : Int) * (170537010733 : Int) * (5614815855556640107701225 : Int) = (29082872029747357197289 : Int) * 2369560266285 * 2369560266285 := rfl
  have hBridge6 : (q11EdgeS002G013082P00LogY * q11EdgeS002G013082P00LogY) = N3.frac (29082872029747357197289) (5614815855556640107701225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P00LogY ^ 2) = (q11EdgeS002G013082P00LogY * q11EdgeS002G013082P00LogY) := pow_two q11EdgeS002G013082P00LogY
  have hBridge8 : (q11EdgeS002G013082P00LogY ^ 2) = N3.frac (29082872029747357197289) (5614815855556640107701225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P00LogH3 = N3.frac (116063575966781754759825133224717637677177122583949) (809171365356462940365106385000557121767215906849375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082P00LogH4 = N3.frac (2297211861458917311092188) (20587658137041013728237825) := rfl
  have hInt19 : (5614815855556640107701225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20587658137041013728237825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (115595909336637562909300912142936731681030843835625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29082872029747357197289 : Int) * (2297211861458917311092188 : Int) * (115595909336637562909300912142936731681030843835625 : Int) = (66809518592027407217745868825843713735182678332 : Int) * 5614815855556640107701225 * 20587658137041013728237825 := rfl
  have hBridge23 : ((q11EdgeS002G013082P00LogY ^ 2) * q11EdgeS002G013082P00LogH4) = N3.frac (66809518592027407217745868825843713735182678332) (115595909336637562909300912142936731681030843835625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (115595909336637562909300912142936731681030843835625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (809171365356462940365106385000557121767215906849375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 115595909336637562909300912142936731681030843835625 + (66809518592027407217745868825843713735182678332 : Int) * 7) * (809171365356462940365106385000557121767215906849375 : Int) = (116063575966781754759825133224717637677177122583949 : Int) * 7 * 115595909336637562909300912142936731681030843835625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G013082P00LogY ^ 2) * q11EdgeS002G013082P00LogH4)) = N3.frac (116063575966781754759825133224717637677177122583949) (809171365356462940365106385000557121767215906849375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (809171365356462940365106385000557121767215906849375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (809171365356462940365106385000557121767215906849375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (116063575966781754759825133224717637677177122583949 : Int) * 809171365356462940365106385000557121767215906849375 = (116063575966781754759825133224717637677177122583949 : Int) * 809171365356462940365106385000557121767215906849375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G013082P00LogY ^ 2) * q11EdgeS002G013082P00LogH4)) = q11EdgeS002G013082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082P00LogY ^ 2) 3 2 q11EdgeS002G013082P00LogH4 q11EdgeS002G013082P00LogH3 q11EdgeS002G013082P00LogH4_exact hBridge32
theorem q11EdgeS002G013082P00LogH2_exact : hsum (q11EdgeS002G013082P00LogY ^ 2) 2 4 = q11EdgeS002G013082P00LogH2 := by
  have hBridge1 : q11EdgeS002G013082P00LogY = N3.frac (170537010733) (2369560266285) := rfl
  have hInt2 : (2369560266285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2369560266285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5614815855556640107701225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (170537010733 : Int) * (170537010733 : Int) * (5614815855556640107701225 : Int) = (29082872029747357197289 : Int) * 2369560266285 * 2369560266285 := rfl
  have hBridge6 : (q11EdgeS002G013082P00LogY * q11EdgeS002G013082P00LogY) = N3.frac (29082872029747357197289) (5614815855556640107701225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P00LogY ^ 2) = (q11EdgeS002G013082P00LogY * q11EdgeS002G013082P00LogY) := pow_two q11EdgeS002G013082P00LogY
  have hBridge8 : (q11EdgeS002G013082P00LogY ^ 2) = N3.frac (29082872029747357197289) (5614815855556640107701225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P00LogH2 = N3.frac (912045104540333390726031455771057878143596002904029175865473912142973311136) (4543348212065883080242687634201315473702344529128204606032579107163577984375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082P00LogH3 = N3.frac (116063575966781754759825133224717637677177122583949) (809171365356462940365106385000557121767215906849375) := rfl
  have hInt19 : (5614815855556640107701225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (809171365356462940365106385000557121767215906849375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4543348212065883080242687634201315473702344529128204606032579107163577984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29082872029747357197289 : Int) * (116063575966781754759825133224717637677177122583949 : Int) * (4543348212065883080242687634201315473702344529128204606032579107163577984375 : Int) = (3375462127156774677493928930794783403127097078388254658958090710257714261 : Int) * 5614815855556640107701225 * 809171365356462940365106385000557121767215906849375 := rfl
  have hBridge23 : ((q11EdgeS002G013082P00LogY ^ 2) * q11EdgeS002G013082P00LogH3) = N3.frac (3375462127156774677493928930794783403127097078388254658958090710257714261) (4543348212065883080242687634201315473702344529128204606032579107163577984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4543348212065883080242687634201315473702344529128204606032579107163577984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4543348212065883080242687634201315473702344529128204606032579107163577984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4543348212065883080242687634201315473702344529128204606032579107163577984375 + (3375462127156774677493928930794783403127097078388254658958090710257714261 : Int) * 5) * (4543348212065883080242687634201315473702344529128204606032579107163577984375 : Int) = (912045104540333390726031455771057878143596002904029175865473912142973311136 : Int) * 5 * 4543348212065883080242687634201315473702344529128204606032579107163577984375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G013082P00LogY ^ 2) * q11EdgeS002G013082P00LogH3)) = N3.frac (912045104540333390726031455771057878143596002904029175865473912142973311136) (4543348212065883080242687634201315473702344529128204606032579107163577984375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4543348212065883080242687634201315473702344529128204606032579107163577984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4543348212065883080242687634201315473702344529128204606032579107163577984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (912045104540333390726031455771057878143596002904029175865473912142973311136 : Int) * 4543348212065883080242687634201315473702344529128204606032579107163577984375 = (912045104540333390726031455771057878143596002904029175865473912142973311136 : Int) * 4543348212065883080242687634201315473702344529128204606032579107163577984375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G013082P00LogY ^ 2) * q11EdgeS002G013082P00LogH3)) = q11EdgeS002G013082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082P00LogY ^ 2) 2 3 q11EdgeS002G013082P00LogH3 q11EdgeS002G013082P00LogH2 q11EdgeS002G013082P00LogH3_exact hBridge32
theorem q11EdgeS002G013082P00LogH1_exact : hsum (q11EdgeS002G013082P00LogY ^ 2) 1 5 = q11EdgeS002G013082P00LogH1 := by
  have hBridge1 : q11EdgeS002G013082P00LogY = N3.frac (170537010733) (2369560266285) := rfl
  have hInt2 : (2369560266285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2369560266285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5614815855556640107701225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (170537010733 : Int) * (170537010733 : Int) * (5614815855556640107701225 : Int) = (29082872029747357197289 : Int) * 2369560266285 * 2369560266285 := rfl
  have hBridge6 : (q11EdgeS002G013082P00LogY * q11EdgeS002G013082P00LogY) = N3.frac (29082872029747357197289) (5614815855556640107701225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P00LogY ^ 2) = (q11EdgeS002G013082P00LogY * q11EdgeS002G013082P00LogY) := pow_two q11EdgeS002G013082P00LogY
  have hBridge8 : (q11EdgeS002G013082P00LogY ^ 2) = N3.frac (29082872029747357197289) (5614815855556640107701225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P00LogH1 = N3.frac (8529879417201514886881744903187990411210086306997518706598348434289877286943340295962984495872163429) (25510063578422432461611400975167664477213335353936798737527468788501594699760386065771124300218359375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082P00LogH2 = N3.frac (912045104540333390726031455771057878143596002904029175865473912142973311136) (4543348212065883080242687634201315473702344529128204606032579107163577984375) := rfl
  have hInt19 : (5614815855556640107701225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4543348212065883080242687634201315473702344529128204606032579107163577984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25510063578422432461611400975167664477213335353936798737527468788501594699760386065771124300218359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29082872029747357197289 : Int) * (912045104540333390726031455771057878143596002904029175865473912142973311136 : Int) * (25510063578422432461611400975167664477213335353936798737527468788501594699760386065771124300218359375 : Int) = (26524891060704066344611244798768918805641189018585794089192171456012387023211607372609729132710304 : Int) * 5614815855556640107701225 * 4543348212065883080242687634201315473702344529128204606032579107163577984375 := rfl
  have hBridge23 : ((q11EdgeS002G013082P00LogY ^ 2) * q11EdgeS002G013082P00LogH2) = N3.frac (26524891060704066344611244798768918805641189018585794089192171456012387023211607372609729132710304) (25510063578422432461611400975167664477213335353936798737527468788501594699760386065771124300218359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25510063578422432461611400975167664477213335353936798737527468788501594699760386065771124300218359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25510063578422432461611400975167664477213335353936798737527468788501594699760386065771124300218359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25510063578422432461611400975167664477213335353936798737527468788501594699760386065771124300218359375 + (26524891060704066344611244798768918805641189018585794089192171456012387023211607372609729132710304 : Int) * 3) * (25510063578422432461611400975167664477213335353936798737527468788501594699760386065771124300218359375 : Int) = (8529879417201514886881744903187990411210086306997518706598348434289877286943340295962984495872163429 : Int) * 3 * 25510063578422432461611400975167664477213335353936798737527468788501594699760386065771124300218359375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G013082P00LogY ^ 2) * q11EdgeS002G013082P00LogH2)) = N3.frac (8529879417201514886881744903187990411210086306997518706598348434289877286943340295962984495872163429) (25510063578422432461611400975167664477213335353936798737527468788501594699760386065771124300218359375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25510063578422432461611400975167664477213335353936798737527468788501594699760386065771124300218359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25510063578422432461611400975167664477213335353936798737527468788501594699760386065771124300218359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8529879417201514886881744903187990411210086306997518706598348434289877286943340295962984495872163429 : Int) * 25510063578422432461611400975167664477213335353936798737527468788501594699760386065771124300218359375 = (8529879417201514886881744903187990411210086306997518706598348434289877286943340295962984495872163429 : Int) * 25510063578422432461611400975167664477213335353936798737527468788501594699760386065771124300218359375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G013082P00LogY ^ 2) * q11EdgeS002G013082P00LogH2)) = q11EdgeS002G013082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082P00LogY ^ 2) 1 4 q11EdgeS002G013082P00LogH2 q11EdgeS002G013082P00LogH1 q11EdgeS002G013082P00LogH2_exact hBridge32
theorem q11EdgeS002G013082P00LogH0_exact : hsum (q11EdgeS002G013082P00LogY ^ 2) 0 6 = q11EdgeS002G013082P00LogH0 := by
  have hBridge1 : q11EdgeS002G013082P00LogY = N3.frac (170537010733) (2369560266285) := rfl
  have hInt2 : (2369560266285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2369560266285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5614815855556640107701225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (170537010733 : Int) * (170537010733 : Int) * (5614815855556640107701225 : Int) = (29082872029747357197289 : Int) * 2369560266285 * 2369560266285 := rfl
  have hBridge6 : (q11EdgeS002G013082P00LogY * q11EdgeS002G013082P00LogY) = N3.frac (29082872029747357197289) (5614815855556640107701225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P00LogY ^ 2) = (q11EdgeS002G013082P00LogY * q11EdgeS002G013082P00LogY) := pow_two q11EdgeS002G013082P00LogY
  have hBridge8 : (q11EdgeS002G013082P00LogY ^ 2) = N3.frac (29082872029747357197289) (5614815855556640107701225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P00LogH0 = N3.frac (143482382847903881836415106124322001894110935773319710016163297683181928156215141750048510616845144447395198556376002581478356) (143234309456384234210880533073544777624108409309064449795689398855755482449591967727575066439393448567792094948285072177734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082P00LogH1 = N3.frac (8529879417201514886881744903187990411210086306997518706598348434289877286943340295962984495872163429) (25510063578422432461611400975167664477213335353936798737527468788501594699760386065771124300218359375) := rfl
  have hInt19 : (5614815855556640107701225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25510063578422432461611400975167664477213335353936798737527468788501594699760386065771124300218359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (143234309456384234210880533073544777624108409309064449795689398855755482449591967727575066439393448567792094948285072177734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29082872029747357197289 : Int) * (8529879417201514886881744903187990411210086306997518706598348434289877286943340295962984495872163429 : Int) * (143234309456384234210880533073544777624108409309064449795689398855755482449591967727575066439393448567792094948285072177734375 : Int) = (248073391519647625534573050777224270002526464255260220473898827426445706623174022473444177451695879603103608090930403743981 : Int) * 5614815855556640107701225 * 25510063578422432461611400975167664477213335353936798737527468788501594699760386065771124300218359375 := rfl
  have hBridge23 : ((q11EdgeS002G013082P00LogY ^ 2) * q11EdgeS002G013082P00LogH1) = N3.frac (248073391519647625534573050777224270002526464255260220473898827426445706623174022473444177451695879603103608090930403743981) (143234309456384234210880533073544777624108409309064449795689398855755482449591967727575066439393448567792094948285072177734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (143234309456384234210880533073544777624108409309064449795689398855755482449591967727575066439393448567792094948285072177734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (143234309456384234210880533073544777624108409309064449795689398855755482449591967727575066439393448567792094948285072177734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 143234309456384234210880533073544777624108409309064449795689398855755482449591967727575066439393448567792094948285072177734375 + (248073391519647625534573050777224270002526464255260220473898827426445706623174022473444177451695879603103608090930403743981 : Int) * 1) * (143234309456384234210880533073544777624108409309064449795689398855755482449591967727575066439393448567792094948285072177734375 : Int) = (143482382847903881836415106124322001894110935773319710016163297683181928156215141750048510616845144447395198556376002581478356 : Int) * 1 * 143234309456384234210880533073544777624108409309064449795689398855755482449591967727575066439393448567792094948285072177734375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G013082P00LogY ^ 2) * q11EdgeS002G013082P00LogH1)) = N3.frac (143482382847903881836415106124322001894110935773319710016163297683181928156215141750048510616845144447395198556376002581478356) (143234309456384234210880533073544777624108409309064449795689398855755482449591967727575066439393448567792094948285072177734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (143234309456384234210880533073544777624108409309064449795689398855755482449591967727575066439393448567792094948285072177734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (143234309456384234210880533073544777624108409309064449795689398855755482449591967727575066439393448567792094948285072177734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (143482382847903881836415106124322001894110935773319710016163297683181928156215141750048510616845144447395198556376002581478356 : Int) * 143234309456384234210880533073544777624108409309064449795689398855755482449591967727575066439393448567792094948285072177734375 = (143482382847903881836415106124322001894110935773319710016163297683181928156215141750048510616845144447395198556376002581478356 : Int) * 143234309456384234210880533073544777624108409309064449795689398855755482449591967727575066439393448567792094948285072177734375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G013082P00LogY ^ 2) * q11EdgeS002G013082P00LogH1)) = q11EdgeS002G013082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082P00LogY ^ 2) 0 5 q11EdgeS002G013082P00LogH1 q11EdgeS002G013082P00LogH0 q11EdgeS002G013082P00LogH1_exact hBridge32
theorem q11EdgeS002G013082P00LogP0_exact : (q11EdgeS002G013082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G013082P00LogP0 := by
  have hBridge1 : q11EdgeS002G013082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G013082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G013082P00LogP1_exact : (q11EdgeS002G013082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G013082P00LogP1 := by
  have hBridge1 : q11EdgeS002G013082P00LogP1 = N3.frac (29082872029747357197289) (5614815855556640107701225) := rfl
  have hBridge2 : q11EdgeS002G013082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G013082P00LogY = N3.frac (170537010733) (2369560266285) := rfl
  have hInt4 : (2369560266285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2369560266285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5614815855556640107701225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (170537010733 : Int) * (170537010733 : Int) * (5614815855556640107701225 : Int) = (29082872029747357197289 : Int) * 2369560266285 * 2369560266285 := rfl
  have hBridge8 : (q11EdgeS002G013082P00LogY * q11EdgeS002G013082P00LogY) = N3.frac (29082872029747357197289) (5614815855556640107701225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P00LogY ^ 2) = (q11EdgeS002G013082P00LogY * q11EdgeS002G013082P00LogY) := pow_two q11EdgeS002G013082P00LogY
  have hBridge10 : (q11EdgeS002G013082P00LogY ^ 2) = N3.frac (29082872029747357197289) (5614815855556640107701225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5614815855556640107701225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5614815855556640107701225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (29082872029747357197289 : Int) * (5614815855556640107701225 : Int) = (29082872029747357197289 : Int) * 1 * 5614815855556640107701225 := rfl
  have hBridge15 : (q11EdgeS002G013082P00LogP0 * (q11EdgeS002G013082P00LogY ^ 2)) = N3.frac (29082872029747357197289) (5614815855556640107701225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5614815855556640107701225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5614815855556640107701225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29082872029747357197289 : Int) * 5614815855556640107701225 = (29082872029747357197289 : Int) * 5614815855556640107701225 := rfl
  have hBridge19 : (q11EdgeS002G013082P00LogP0 * (q11EdgeS002G013082P00LogY ^ 2)) = q11EdgeS002G013082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P00LogY ^ 2) 0 q11EdgeS002G013082P00LogP0 q11EdgeS002G013082P00LogP1 q11EdgeS002G013082P00LogP0_exact hBridge19
theorem q11EdgeS002G013082P00LogP2_exact : (q11EdgeS002G013082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G013082P00LogP2 := by
  have hBridge1 : q11EdgeS002G013082P00LogP2 = N3.frac (845813445498661164298974728239101669268949521) (31526157091810244429809339675346381367553866500625) := rfl
  have hBridge2 : q11EdgeS002G013082P00LogP1 = N3.frac (29082872029747357197289) (5614815855556640107701225) := rfl
  have hBridge3 : q11EdgeS002G013082P00LogY = N3.frac (170537010733) (2369560266285) := rfl
  have hInt4 : (2369560266285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2369560266285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5614815855556640107701225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (170537010733 : Int) * (170537010733 : Int) * (5614815855556640107701225 : Int) = (29082872029747357197289 : Int) * 2369560266285 * 2369560266285 := rfl
  have hBridge8 : (q11EdgeS002G013082P00LogY * q11EdgeS002G013082P00LogY) = N3.frac (29082872029747357197289) (5614815855556640107701225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P00LogY ^ 2) = (q11EdgeS002G013082P00LogY * q11EdgeS002G013082P00LogY) := pow_two q11EdgeS002G013082P00LogY
  have hBridge10 : (q11EdgeS002G013082P00LogY ^ 2) = N3.frac (29082872029747357197289) (5614815855556640107701225) := hBridge9.trans hBridge8
  have hInt11 : (5614815855556640107701225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5614815855556640107701225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31526157091810244429809339675346381367553866500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29082872029747357197289 : Int) * (29082872029747357197289 : Int) * (31526157091810244429809339675346381367553866500625 : Int) = (845813445498661164298974728239101669268949521 : Int) * 5614815855556640107701225 * 5614815855556640107701225 := rfl
  have hBridge15 : (q11EdgeS002G013082P00LogP1 * (q11EdgeS002G013082P00LogY ^ 2)) = N3.frac (845813445498661164298974728239101669268949521) (31526157091810244429809339675346381367553866500625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31526157091810244429809339675346381367553866500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31526157091810244429809339675346381367553866500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (845813445498661164298974728239101669268949521 : Int) * 31526157091810244429809339675346381367553866500625 = (845813445498661164298974728239101669268949521 : Int) * 31526157091810244429809339675346381367553866500625 := rfl
  have hBridge19 : (q11EdgeS002G013082P00LogP1 * (q11EdgeS002G013082P00LogY ^ 2)) = q11EdgeS002G013082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P00LogY ^ 2) 1 q11EdgeS002G013082P00LogP1 q11EdgeS002G013082P00LogP2 q11EdgeS002G013082P00LogP1_exact hBridge19
theorem q11EdgeS002G013082P00LogP3_exact : (q11EdgeS002G013082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G013082P00LogP3 := by
  have hBridge1 : q11EdgeS002G013082P00LogP3 = N3.frac (24598684196477253498196457278035197660622156368307811644567779048569) (177013566703865574554909907826025278196195241394605374261009575603775765625) := rfl
  have hBridge2 : q11EdgeS002G013082P00LogP2 = N3.frac (845813445498661164298974728239101669268949521) (31526157091810244429809339675346381367553866500625) := rfl
  have hBridge3 : q11EdgeS002G013082P00LogY = N3.frac (170537010733) (2369560266285) := rfl
  have hInt4 : (2369560266285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2369560266285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5614815855556640107701225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (170537010733 : Int) * (170537010733 : Int) * (5614815855556640107701225 : Int) = (29082872029747357197289 : Int) * 2369560266285 * 2369560266285 := rfl
  have hBridge8 : (q11EdgeS002G013082P00LogY * q11EdgeS002G013082P00LogY) = N3.frac (29082872029747357197289) (5614815855556640107701225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P00LogY ^ 2) = (q11EdgeS002G013082P00LogY * q11EdgeS002G013082P00LogY) := pow_two q11EdgeS002G013082P00LogY
  have hBridge10 : (q11EdgeS002G013082P00LogY ^ 2) = N3.frac (29082872029747357197289) (5614815855556640107701225) := hBridge9.trans hBridge8
  have hInt11 : (31526157091810244429809339675346381367553866500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5614815855556640107701225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (177013566703865574554909907826025278196195241394605374261009575603775765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (845813445498661164298974728239101669268949521 : Int) * (29082872029747357197289 : Int) * (177013566703865574554909907826025278196195241394605374261009575603775765625 : Int) = (24598684196477253498196457278035197660622156368307811644567779048569 : Int) * 31526157091810244429809339675346381367553866500625 * 5614815855556640107701225 := rfl
  have hBridge15 : (q11EdgeS002G013082P00LogP2 * (q11EdgeS002G013082P00LogY ^ 2)) = N3.frac (24598684196477253498196457278035197660622156368307811644567779048569) (177013566703865574554909907826025278196195241394605374261009575603775765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (177013566703865574554909907826025278196195241394605374261009575603775765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (177013566703865574554909907826025278196195241394605374261009575603775765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24598684196477253498196457278035197660622156368307811644567779048569 : Int) * 177013566703865574554909907826025278196195241394605374261009575603775765625 = (24598684196477253498196457278035197660622156368307811644567779048569 : Int) * 177013566703865574554909907826025278196195241394605374261009575603775765625 := rfl
  have hBridge19 : (q11EdgeS002G013082P00LogP2 * (q11EdgeS002G013082P00LogY ^ 2)) = q11EdgeS002G013082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P00LogY ^ 2) 2 q11EdgeS002G013082P00LogP2 q11EdgeS002G013082P00LogP3 q11EdgeS002G013082P00LogP2_exact hBridge19
theorem q11EdgeS002G013082P00LogP4_exact : (q11EdgeS002G013082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G013082P00LogP4 := by
  have hBridge1 : q11EdgeS002G013082P00LogP4 = N3.frac (715400384586316659775516606499715801249215757325859181523434780020608695768034942846129441) (993898580977497368634210427603934979631688390413122028734836446305256936354300755809264583125390625) := rfl
  have hBridge2 : q11EdgeS002G013082P00LogP3 = N3.frac (24598684196477253498196457278035197660622156368307811644567779048569) (177013566703865574554909907826025278196195241394605374261009575603775765625) := rfl
  have hBridge3 : q11EdgeS002G013082P00LogY = N3.frac (170537010733) (2369560266285) := rfl
  have hInt4 : (2369560266285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2369560266285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5614815855556640107701225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (170537010733 : Int) * (170537010733 : Int) * (5614815855556640107701225 : Int) = (29082872029747357197289 : Int) * 2369560266285 * 2369560266285 := rfl
  have hBridge8 : (q11EdgeS002G013082P00LogY * q11EdgeS002G013082P00LogY) = N3.frac (29082872029747357197289) (5614815855556640107701225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P00LogY ^ 2) = (q11EdgeS002G013082P00LogY * q11EdgeS002G013082P00LogY) := pow_two q11EdgeS002G013082P00LogY
  have hBridge10 : (q11EdgeS002G013082P00LogY ^ 2) = N3.frac (29082872029747357197289) (5614815855556640107701225) := hBridge9.trans hBridge8
  have hInt11 : (177013566703865574554909907826025278196195241394605374261009575603775765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5614815855556640107701225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (993898580977497368634210427603934979631688390413122028734836446305256936354300755809264583125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24598684196477253498196457278035197660622156368307811644567779048569 : Int) * (29082872029747357197289 : Int) * (993898580977497368634210427603934979631688390413122028734836446305256936354300755809264583125390625 : Int) = (715400384586316659775516606499715801249215757325859181523434780020608695768034942846129441 : Int) * 177013566703865574554909907826025278196195241394605374261009575603775765625 * 5614815855556640107701225 := rfl
  have hBridge15 : (q11EdgeS002G013082P00LogP3 * (q11EdgeS002G013082P00LogY ^ 2)) = N3.frac (715400384586316659775516606499715801249215757325859181523434780020608695768034942846129441) (993898580977497368634210427603934979631688390413122028734836446305256936354300755809264583125390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (993898580977497368634210427603934979631688390413122028734836446305256936354300755809264583125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (993898580977497368634210427603934979631688390413122028734836446305256936354300755809264583125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (715400384586316659775516606499715801249215757325859181523434780020608695768034942846129441 : Int) * 993898580977497368634210427603934979631688390413122028734836446305256936354300755809264583125390625 = (715400384586316659775516606499715801249215757325859181523434780020608695768034942846129441 : Int) * 993898580977497368634210427603934979631688390413122028734836446305256936354300755809264583125390625 := rfl
  have hBridge19 : (q11EdgeS002G013082P00LogP3 * (q11EdgeS002G013082P00LogY ^ 2)) = q11EdgeS002G013082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P00LogY ^ 2) 3 q11EdgeS002G013082P00LogP3 q11EdgeS002G013082P00LogP4 q11EdgeS002G013082P00LogP3_exact hBridge19
theorem q11EdgeS002G013082P00LogP5_exact : (q11EdgeS002G013082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G013082P00LogP5 := by
  have hBridge1 : q11EdgeS002G013082P00LogP5 = N3.frac (20805897834955891147085983668745262527535844088714922682125044659254370392175140480123291840732806388807468285449) (5580557511287697436787553236631614712627600362690822719312573981393070744789297443931496095041303190952938764218898916015625) := rfl
  have hBridge2 : q11EdgeS002G013082P00LogP4 = N3.frac (715400384586316659775516606499715801249215757325859181523434780020608695768034942846129441) (993898580977497368634210427603934979631688390413122028734836446305256936354300755809264583125390625) := rfl
  have hBridge3 : q11EdgeS002G013082P00LogY = N3.frac (170537010733) (2369560266285) := rfl
  have hInt4 : (2369560266285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2369560266285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5614815855556640107701225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (170537010733 : Int) * (170537010733 : Int) * (5614815855556640107701225 : Int) = (29082872029747357197289 : Int) * 2369560266285 * 2369560266285 := rfl
  have hBridge8 : (q11EdgeS002G013082P00LogY * q11EdgeS002G013082P00LogY) = N3.frac (29082872029747357197289) (5614815855556640107701225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P00LogY ^ 2) = (q11EdgeS002G013082P00LogY * q11EdgeS002G013082P00LogY) := pow_two q11EdgeS002G013082P00LogY
  have hBridge10 : (q11EdgeS002G013082P00LogY ^ 2) = N3.frac (29082872029747357197289) (5614815855556640107701225) := hBridge9.trans hBridge8
  have hInt11 : (993898580977497368634210427603934979631688390413122028734836446305256936354300755809264583125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5614815855556640107701225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5580557511287697436787553236631614712627600362690822719312573981393070744789297443931496095041303190952938764218898916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (715400384586316659775516606499715801249215757325859181523434780020608695768034942846129441 : Int) * (29082872029747357197289 : Int) * (5580557511287697436787553236631614712627600362690822719312573981393070744789297443931496095041303190952938764218898916015625 : Int) = (20805897834955891147085983668745262527535844088714922682125044659254370392175140480123291840732806388807468285449 : Int) * 993898580977497368634210427603934979631688390413122028734836446305256936354300755809264583125390625 * 5614815855556640107701225 := rfl
  have hBridge15 : (q11EdgeS002G013082P00LogP4 * (q11EdgeS002G013082P00LogY ^ 2)) = N3.frac (20805897834955891147085983668745262527535844088714922682125044659254370392175140480123291840732806388807468285449) (5580557511287697436787553236631614712627600362690822719312573981393070744789297443931496095041303190952938764218898916015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5580557511287697436787553236631614712627600362690822719312573981393070744789297443931496095041303190952938764218898916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5580557511287697436787553236631614712627600362690822719312573981393070744789297443931496095041303190952938764218898916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20805897834955891147085983668745262527535844088714922682125044659254370392175140480123291840732806388807468285449 : Int) * 5580557511287697436787553236631614712627600362690822719312573981393070744789297443931496095041303190952938764218898916015625 = (20805897834955891147085983668745262527535844088714922682125044659254370392175140480123291840732806388807468285449 : Int) * 5580557511287697436787553236631614712627600362690822719312573981393070744789297443931496095041303190952938764218898916015625 := rfl
  have hBridge19 : (q11EdgeS002G013082P00LogP4 * (q11EdgeS002G013082P00LogY ^ 2)) = q11EdgeS002G013082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P00LogY ^ 2) 4 q11EdgeS002G013082P00LogP4 q11EdgeS002G013082P00LogP5 q11EdgeS002G013082P00LogP4_exact hBridge19
theorem q11EdgeS002G013082P00LogP6_exact : (q11EdgeS002G013082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G013082P00LogP6 := by
  have hBridge1 : q11EdgeS002G013082P00LogP6 = N3.frac (605095264198019782583369587198327945102503127532467924052500982490428072709770457811343631511896850990979890015843932522865918860947761) (31333802797223867168633678229545522087730889578616987611294202522310342913777620521037978062968225623559389659057203420042074826706893906054931640625) := rfl
  have hBridge2 : q11EdgeS002G013082P00LogP5 = N3.frac (20805897834955891147085983668745262527535844088714922682125044659254370392175140480123291840732806388807468285449) (5580557511287697436787553236631614712627600362690822719312573981393070744789297443931496095041303190952938764218898916015625) := rfl
  have hBridge3 : q11EdgeS002G013082P00LogY = N3.frac (170537010733) (2369560266285) := rfl
  have hInt4 : (2369560266285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2369560266285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5614815855556640107701225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (170537010733 : Int) * (170537010733 : Int) * (5614815855556640107701225 : Int) = (29082872029747357197289 : Int) * 2369560266285 * 2369560266285 := rfl
  have hBridge8 : (q11EdgeS002G013082P00LogY * q11EdgeS002G013082P00LogY) = N3.frac (29082872029747357197289) (5614815855556640107701225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P00LogY ^ 2) = (q11EdgeS002G013082P00LogY * q11EdgeS002G013082P00LogY) := pow_two q11EdgeS002G013082P00LogY
  have hBridge10 : (q11EdgeS002G013082P00LogY ^ 2) = N3.frac (29082872029747357197289) (5614815855556640107701225) := hBridge9.trans hBridge8
  have hInt11 : (5580557511287697436787553236631614712627600362690822719312573981393070744789297443931496095041303190952938764218898916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5614815855556640107701225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31333802797223867168633678229545522087730889578616987611294202522310342913777620521037978062968225623559389659057203420042074826706893906054931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20805897834955891147085983668745262527535844088714922682125044659254370392175140480123291840732806388807468285449 : Int) * (29082872029747357197289 : Int) * (31333802797223867168633678229545522087730889578616987611294202522310342913777620521037978062968225623559389659057203420042074826706893906054931640625 : Int) = (605095264198019782583369587198327945102503127532467924052500982490428072709770457811343631511896850990979890015843932522865918860947761 : Int) * 5580557511287697436787553236631614712627600362690822719312573981393070744789297443931496095041303190952938764218898916015625 * 5614815855556640107701225 := rfl
  have hBridge15 : (q11EdgeS002G013082P00LogP5 * (q11EdgeS002G013082P00LogY ^ 2)) = N3.frac (605095264198019782583369587198327945102503127532467924052500982490428072709770457811343631511896850990979890015843932522865918860947761) (31333802797223867168633678229545522087730889578616987611294202522310342913777620521037978062968225623559389659057203420042074826706893906054931640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31333802797223867168633678229545522087730889578616987611294202522310342913777620521037978062968225623559389659057203420042074826706893906054931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31333802797223867168633678229545522087730889578616987611294202522310342913777620521037978062968225623559389659057203420042074826706893906054931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (605095264198019782583369587198327945102503127532467924052500982490428072709770457811343631511896850990979890015843932522865918860947761 : Int) * 31333802797223867168633678229545522087730889578616987611294202522310342913777620521037978062968225623559389659057203420042074826706893906054931640625 = (605095264198019782583369587198327945102503127532467924052500982490428072709770457811343631511896850990979890015843932522865918860947761 : Int) * 31333802797223867168633678229545522087730889578616987611294202522310342913777620521037978062968225623559389659057203420042074826706893906054931640625 := rfl
  have hBridge19 : (q11EdgeS002G013082P00LogP5 * (q11EdgeS002G013082P00LogY ^ 2)) = q11EdgeS002G013082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P00LogY ^ 2) 5 q11EdgeS002G013082P00LogP5 q11EdgeS002G013082P00LogP6 q11EdgeS002G013082P00LogP5_exact hBridge19
def q11EdgeS002G013082P00LogPositive : QI := ⟨((1682784352061 : Rat) / 1099511627776), ((1682784352063 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G013082P00LogPositive_exact : logPos q11EdgeS002G013082P00LogArgument q11EdgeS002G013082P00LogK = q11EdgeS002G013082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G013082P00LogArgument q11EdgeS002G013082P00LogK q11EdgeS002G013082P00LogDown q11EdgeS002G013082P00LogUp q11EdgeS002G013082P00LogY q11EdgeS002G013082P00LogH0 q11EdgeS002G013082P00LogP6 q11EdgeS002G013082P00LogPositive
    q11EdgeS002G013082P00LogDown_exact q11EdgeS002G013082P00LogUp_exact q11EdgeS002G013082P00LogY_exact q11EdgeS002G013082P00LogH0_exact q11EdgeS002G013082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P00LogDown = N3.frac (1270048638509) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G013082P00LogUp = N3.frac (635024319255) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G013082P00LogY = N3.frac (170537010733) (2369560266285) := rfl
  have hBridge7 : q11EdgeS002G013082P00LogH0 = N3.frac (143482382847903881836415106124322001894110935773319710016163297683181928156215141750048510616845144447395198556376002581478356) (143234309456384234210880533073544777624108409309064449795689398855755482449591967727575066439393448567792094948285072177734375) := rfl
  have hBridge8 : q11EdgeS002G013082P00LogP6 = N3.frac (605095264198019782583369587198327945102503127532467924052500982490428072709770457811343631511896850990979890015843932522865918860947761) (31333802797223867168633678229545522087730889578616987611294202522310342913777620521037978062968225623559389659057203420042074826706893906054931640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1270048638509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1270048638508 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G013082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2369560266285 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2369560266284 rfl
  have hInt15 : (0 : Int) * 2369560266285 ≤ (170537010733 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 170537010733 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G013082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2369560266285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (143234309456384234210880533073544777624108409309064449795689398855755482449591967727575066439393448567792094948285072177734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (339402328456617919610009882794071512755853431998094530522100785797795535298103787138149900769455706802181888380176378933562710472998046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (170537010733 : Int) * (143482382847903881836415106124322001894110935773319710016163297683181928156215141750048510616845144447395198556376002581478356 : Int) * (339402328456617919610009882794071512755853431998094530522100785797795535298103787138149900769455706802181888380176378933562710472998046875 : Int) = (24469056663729399403289086703366835269364042983467297042066887900477470515568096529285139258335584849224370330101360457821210104179194948 : Int) * 2369560266285 * 143234309456384234210880533073544777624108409309064449795689398855755482449591967727575066439393448567792094948285072177734375 := rfl
  have hBridge21 : (q11EdgeS002G013082P00LogY * q11EdgeS002G013082P00LogH0) = N3.frac (24469056663729399403289086703366835269364042983467297042066887900477470515568096529285139258335584849224370330101360457821210104179194948) (339402328456617919610009882794071512755853431998094530522100785797795535298103787138149900769455706802181888380176378933562710472998046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (339402328456617919610009882794071512755853431998094530522100785797795535298103787138149900769455706802181888380176378933562710472998046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (339402328456617919610009882794071512755853431998094530522100785797795535298103787138149900769455706802181888380176378933562710472998046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (24469056663729399403289086703366835269364042983467297042066887900477470515568096529285139258335584849224370330101360457821210104179194948 : Int) * (339402328456617919610009882794071512755853431998094530522100785797795535298103787138149900769455706802181888380176378933562710472998046875 : Int) = (48938113327458798806578173406733670538728085966934594084133775800954941031136193058570278516671169698448740660202720915642420208358389896 : Int) * 1 * 339402328456617919610009882794071512755853431998094530522100785797795535298103787138149900769455706802181888380176378933562710472998046875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G013082P00LogY * q11EdgeS002G013082P00LogH0)) = N3.frac (48938113327458798806578173406733670538728085966934594084133775800954941031136193058570278516671169698448740660202720915642420208358389896) (339402328456617919610009882794071512755853431998094530522100785797795535298103787138149900769455706802181888380176378933562710472998046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2369560266285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (31333802797223867168633678229545522087730889578616987611294202522310342913777620521037978062968225623559389659057203420042074826706893906054931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (74247334099911464546865087585220894672732955841327600606242836602242414808180561277104431743484977206055347530027662298042311532275482753676767592196846923828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (170537010733 : Int) * (605095264198019782583369587198327945102503127532467924052500982490428072709770457811343631511896850990979890015843932522865918860947761 : Int) * (74247334099911464546865087585220894672732955841327600606242836602242414808180561277104431743484977206055347530027662298042311532275482753676767592196846923828125 : Int) = (103191137565025170299766425759347032173599410645170550170119588906463177305470628957739432576295550294637639189819136260704912972709355452209318813 : Int) * 2369560266285 * 31333802797223867168633678229545522087730889578616987611294202522310342913777620521037978062968225623559389659057203420042074826706893906054931640625 := rfl
  have hBridge31 : (q11EdgeS002G013082P00LogY * q11EdgeS002G013082P00LogP6) = N3.frac (103191137565025170299766425759347032173599410645170550170119588906463177305470628957739432576295550294637639189819136260704912972709355452209318813) (74247334099911464546865087585220894672732955841327600606242836602242414808180561277104431743484977206055347530027662298042311532275482753676767592196846923828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2369560266285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2369560266285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5614815855556640107701225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (170537010733 : Int) * (170537010733 : Int) * (5614815855556640107701225 : Int) = (29082872029747357197289 : Int) * 2369560266285 * 2369560266285 := rfl
  have hBridge36 : (q11EdgeS002G013082P00LogY * q11EdgeS002G013082P00LogY) = N3.frac (29082872029747357197289) (5614815855556640107701225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G013082P00LogY ^ 2) = (q11EdgeS002G013082P00LogY * q11EdgeS002G013082P00LogY) := pow_two q11EdgeS002G013082P00LogY
  have hBridge38 : (q11EdgeS002G013082P00LogY ^ 2) = N3.frac (29082872029747357197289) (5614815855556640107701225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5614815855556640107701225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5614815855556640107701225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5614815855556640107701225 - (29082872029747357197289 : Int) * 1) * (5614815855556640107701225 : Int) = (5585732983526892750503936 : Int) * 1 * 5614815855556640107701225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G013082P00LogY ^ 2)) = N3.frac (5585732983526892750503936) (5614815855556640107701225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (74247334099911464546865087585220894672732955841327600606242836602242414808180561277104431743484977206055347530027662298042311532275482753676767592196846923828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5614815855556640107701225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (73862757691400993164769704770176130711826430056122433539886221301367722377043086089513491301016057726483941767976392028516731459948215928718305630617600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5585732983526892750503936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (103191137565025170299766425759347032173599410645170550170119588906463177305470628957739432576295550294637639189819136260704912972709355452209318813 : Int) * 5614815855556640107701225 * (73862757691400993164769704770176130711826430056122433539886221301367722377043086089513491301016057726483941767976392028516731459948215928718305630617600000000000 : Int) = (103191137565025170299766425759347032173599410645170550170119588906463177305470628957739432576295550294637639189819136260704912972709355452209318813 : Int) * 74247334099911464546865087585220894672732955841327600606242836602242414808180561277104431743484977206055347530027662298042311532275482753676767592196846923828125 * (5585732983526892750503936 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G013082P00LogY * q11EdgeS002G013082P00LogP6) / ((1 : Rat) - (q11EdgeS002G013082P00LogY ^ 2))) = N3.frac (103191137565025170299766425759347032173599410645170550170119588906463177305470628957739432576295550294637639189819136260704912972709355452209318813) (73862757691400993164769704770176130711826430056122433539886221301367722377043086089513491301016057726483941767976392028516731459948215928718305630617600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (73862757691400993164769704770176130711826430056122433539886221301367722377043086089513491301016057726483941767976392028516731459948215928718305630617600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (36931378845700496582384852385088065355913215028061216769943110650683861188521543044756745650508028863241970883988196014258365729974107964359152815308800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (103191137565025170299766425759347032173599410645170550170119588906463177305470628957739432576295550294637639189819136260704912972709355452209318813 : Int) * (36931378845700496582384852385088065355913215028061216769943110650683861188521543044756745650508028863241970883988196014258365729974107964359152815308800000000000 : Int) = (103191137565025170299766425759347032173599410645170550170119588906463177305470628957739432576295550294637639189819136260704912972709355452209318813 : Int) * 1 * 73862757691400993164769704770176130711826430056122433539886221301367722377043086089513491301016057726483941767976392028516731459948215928718305630617600000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G013082P00LogY * q11EdgeS002G013082P00LogP6) / ((1 : Rat) - (q11EdgeS002G013082P00LogY ^ 2)))) = N3.frac (103191137565025170299766425759347032173599410645170550170119588906463177305470628957739432576295550294637639189819136260704912972709355452209318813) (36931378845700496582384852385088065355913215028061216769943110650683861188521543044756745650508028863241970883988196014258365729974107964359152815308800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G013082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G013082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G013082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G013082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((635024319255 : Int) * 1099511627776 - (1270048638509 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G013082P00LogUp - q11EdgeS002G013082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1270048638509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1270048638509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1270048638509 : Int) = (1 : Int) * 1099511627776 * (1270048638509 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G013082P00LogUp - q11EdgeS002G013082P00LogDown) / q11EdgeS002G013082P00LogDown) = N3.frac (1) (1270048638509) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (339402328456617919610009882794071512755853431998094530522100785797795535298103787138149900769455706802181888380176378933562710472998046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (36931378845700496582384852385088065355913215028061216769943110650683861188521543044756745650508028863241970883988196014258365729974107964359152815308800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (58035023900386494629461910890852674130720766472667626352767745308217496153390996213189171736512616785094525674838593736691717575673598229707240138342400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((48938113327458798806578173406733670538728085966934594084133775800954941031136193058570278516671169698448740660202720915642420208358389896 : Int) * 36931378845700496582384852385088065355913215028061216769943110650683861188521543044756745650508028863241970883988196014258365729974107964359152815308800000000000 - (103191137565025170299766425759347032173599410645170550170119588906463177305470628957739432576295550294637639189819136260704912972709355452209318813 : Int) * 339402328456617919610009882794071512755853431998094530522100785797795535298103787138149900769455706802181888380176378933562710472998046875) * (58035023900386494629461910890852674130720766472667626352767745308217496153390996213189171736512616785094525674838593736691717575673598229707240138342400000000000 : Int) = (8368017360145663226264729490810958742651502635345548771132917667278632213660333827670097599706355847755760514029651200806670660107461603334017685584134719150967 : Int) * 339402328456617919610009882794071512755853431998094530522100785797795535298103787138149900769455706802181888380176378933562710472998046875 * 36931378845700496582384852385088065355913215028061216769943110650683861188521543044756745650508028863241970883988196014258365729974107964359152815308800000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G013082P00LogY * q11EdgeS002G013082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G013082P00LogY * q11EdgeS002G013082P00LogP6) / ((1 : Rat) - (q11EdgeS002G013082P00LogY ^ 2))))) = N3.frac (8368017360145663226264729490810958742651502635345548771132917667278632213660333827670097599706355847755760514029651200806670660107461603334017685584134719150967) (58035023900386494629461910890852674130720766472667626352767745308217496153390996213189171736512616785094525674838593736691717575673598229707240138342400000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G013082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (58035023900386494629461910890852674130720766472667626352767745308217496153390996213189171736512616785094525674838593736691717575673598229707240138342400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (566748280277211861615838973543483145807819985084644788601247512775561485872958947394425505239381023291938727293345641959880054449937482711984766976000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((8368017360145663226264729490810958742651502635345548771132917667278632213660333827670097599706355847755760514029651200806670660107461603334017685584134719150967 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 58035023900386494629461910890852674130720766472667626352767745308217496153390996213189171736512616785094525674838593736691717575673598229707240138342400000000000) * (566748280277211861615838973543483145807819985084644788601247512775561485872958947394425505239381023291938727293345641959880054449937482711984766976000000000000000000000 : Int) = (867398864655366615049881623398307748017351263607992143692312117197030912757056236186354114529857174750826663363689370639593925750260235134634856312462418253842588935359 : Int) * 58035023900386494629461910890852674130720766472667626352767745308217496153390996213189171736512616785094525674838593736691717575673598229707240138342400000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G013082P00LogY * q11EdgeS002G013082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G013082P00LogY * q11EdgeS002G013082P00LogP6) / ((1 : Rat) - (q11EdgeS002G013082P00LogY ^ 2))))) + ((q11EdgeS002G013082P00LogK : Rat) * L2.lo)) = N3.frac (867398864655366615049881623398307748017351263607992143692312117197030912757056236186354114529857174750826663363689370639593925750260235134634856312462418253842588935359) (566748280277211861615838973543483145807819985084644788601247512775561485872958947394425505239381023291938727293345641959880054449937482711984766976000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (339402328456617919610009882794071512755853431998094530522100785797795535298103787138149900769455706802181888380176378933562710472998046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (36931378845700496582384852385088065355913215028061216769943110650683861188521543044756745650508028863241970883988196014258365729974107964359152815308800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (81249033460541092481246675247193743783009073061734676893874843431504494614747394698464840431117663499132335944774031231368404605943037521590136193679360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((48938113327458798806578173406733670538728085966934594084133775800954941031136193058570278516671169698448740660202720915642420208358389896 : Int) * 36931378845700496582384852385088065355913215028061216769943110650683861188521543044756745650508028863241970883988196014258365729974107964359152815308800000000000 + (103191137565025170299766425759347032173599410645170550170119588906463177305470628957739432576295550294637639189819136260704912972709355452209318813 : Int) * 339402328456617919610009882794071512755853431998094530522100785797795535298103787138149900769455706802181888380176378933562710472998046875) * (81249033460541092481246675247193743783009073061734676893874843431504494614747394698464840431117663499132335944774031231368404605943037521590136193679360000000000 : Int) = (11715224304204382557775907397884661211985444816425332116992923484610833625315655796718280710356312240361400420062808086741774128349993346284704680981778327814131 : Int) * 339402328456617919610009882794071512755853431998094530522100785797795535298103787138149900769455706802181888380176378933562710472998046875 * 36931378845700496582384852385088065355913215028061216769943110650683861188521543044756745650508028863241970883988196014258365729974107964359152815308800000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G013082P00LogY * q11EdgeS002G013082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G013082P00LogY * q11EdgeS002G013082P00LogP6) / ((1 : Rat) - (q11EdgeS002G013082P00LogY ^ 2))))) = N3.frac (11715224304204382557775907397884661211985444816425332116992923484610833625315655796718280710356312240361400420062808086741774128349993346284704680981778327814131) (81249033460541092481246675247193743783009073061734676893874843431504494614747394698464840431117663499132335944774031231368404605943037521590136193679360000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (81249033460541092481246675247193743783009073061734676893874843431504494614747394698464840431117663499132335944774031231368404605943037521590136193679360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1270048638509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (81249033460541092481246675247193743783009073061734676893874843431504494614747394698464840431117663499132335944774031231368404605943037521590136193679360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((11715224304204382557775907397884661211985444816425332116992923484610833625315655796718280710356312240361400420062808086741774128349993346284704680981778327814131 : Int) * 1270048638509 + (1 : Int) * 81249033460541092481246675247193743783009073061734676893874843431504494614747394698464840431117663499132335944774031231368404605943037521590136193679360000000000) * (81249033460541092481246675247193743783009073061734676893874843431504494614747394698464840431117663499132335944774031231368404605943037521590136193679360000000000 : Int) = (11715224304268355724627158924957248528099905938252658829225203663133921205338912289028231000711019224930106211906396590236856403263917962984900227052818327814131 : Int) * 81249033460541092481246675247193743783009073061734676893874843431504494614747394698464840431117663499132335944774031231368404605943037521590136193679360000000000 * 1270048638509 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G013082P00LogY * q11EdgeS002G013082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G013082P00LogY * q11EdgeS002G013082P00LogP6) / ((1 : Rat) - (q11EdgeS002G013082P00LogY ^ 2))))) + ((q11EdgeS002G013082P00LogUp - q11EdgeS002G013082P00LogDown) / q11EdgeS002G013082P00LogDown)) = N3.frac (11715224304268355724627158924957248528099905938252658829225203663133921205338912289028231000711019224930106211906396590236856403263917962984900227052818327814131) (81249033460541092481246675247193743783009073061734676893874843431504494614747394698464840431117663499132335944774031231368404605943037521590136193679360000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G013082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (81249033460541092481246675247193743783009073061734676893874843431504494614747394698464840431117663499132335944774031231368404605943037521590136193679360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (3967237961940483031310872814804382020654739895592513520208732589428930401110712631760978536675667163043571091053419493719160381149562378983893368832000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((11715224304268355724627158924957248528099905938252658829225203663133921205338912289028231000711019224930106211906396590236856403263917962984900227052818327814131 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 81249033460541092481246675247193743783009073061734676893874843431504494614747394698464840431117663499132335944774031231368404605943037521590136193679360000000000) * (3967237961940483031310872814804382020654739895592513520208732589428930401110712631760978536675667163043571091053419493719160381149562378983893368832000000000000000000000 : Int) = (6071792052590712165115725841558807970171766247563722253756591904122737163713563312345157676237887714831420001608673262255760124343765971175843031123121488130704639753927 : Int) * 81249033460541092481246675247193743783009073061734676893874843431504494614747394698464840431117663499132335944774031231368404605943037521590136193679360000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G013082P00LogY * q11EdgeS002G013082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G013082P00LogY * q11EdgeS002G013082P00LogP6) / ((1 : Rat) - (q11EdgeS002G013082P00LogY ^ 2))))) + ((q11EdgeS002G013082P00LogUp - q11EdgeS002G013082P00LogDown) / q11EdgeS002G013082P00LogDown)) + ((q11EdgeS002G013082P00LogK : Rat) * L2.hi)) = N3.frac (6071792052590712165115725841558807970171766247563722253756591904122737163713563312345157676237887714831420001608673262255760124343765971175843031123121488130704639753927) (3967237961940483031310872814804382020654739895592513520208732589428930401110712631760978536675667163043571091053419493719160381149562378983893368832000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (566748280277211861615838973543483145807819985084644788601247512775561485872958947394425505239381023291938727293345641959880054449937482711984766976000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1682784352061 : Int) * 566748280277211861615838973543483145807819985084644788601247512775561485872958947394425505239381023291938727293345641959880054449937482711984766976000000000000000000000 ≤ (867398864655366615049881623398307748017351263607992143692312117197030912757056236186354114529857174750826663363689370639593925750260235134634856312462418253842588935359 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 302472154709339589501154099064382514003247847463172594045286679508319027249218907894039182049651383787261022394047952495266581042202204493192031571800527190620932931584 rfl
  have hInt114 : (867398864655366615049881623398307748017351263607992143692312117197030912757056236186354114529857174750826663363689370639593925750260235134634856312462418253842588935359 : Int) * 1099511627776 < ((1682784352061 : Int)+1) * 566748280277211861615838973543483145807819985084644788601247512775561485872958947394425505239381023291938727293345641959880054449937482711984766976000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 264276125567872272114684874479100631804572137621472194555960833267242458623740039500386323189729639504677704899297689464613473407735278218792735404199472809379067068415 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G013082P00LogY * q11EdgeS002G013082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G013082P00LogY * q11EdgeS002G013082P00LogP6) / ((1 : Rat) - (q11EdgeS002G013082P00LogY ^ 2))))) + ((q11EdgeS002G013082P00LogK : Rat) * L2.lo))) = N3.frac (1682784352061) 1099511627776 := root129_rdn_cert (1682784352061 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3967237961940483031310872814804382020654739895592513520208732589428930401110712631760978536675667163043571091053419493719160381149562378983893368832000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1682784352063 : Int)-1) * 3967237961940483031310872814804382020654739895592513520208732589428930401110712631760978536675667163043571091053419493719160381149562378983893368832000000000000000000000 < (6071792052590712165115725841558807970171766247563722253756591904122737163713563312345157676237887714831420001608673262255760124343765971175843031123121488130704639753927 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1608976513704235311790300607952384961974255831038881895747948536525077400881563656850046734362013065313949374881575361979000132286379275193631153210521901715955858276351 rfl
  have hInt118 : (6071792052590712165115725841558807970171766247563722253756591904122737163713563312345157676237887714831420001608673262255760124343765971175843031123121488130704639753927 : Int) * 1099511627776 ≤ (1682784352063 : Int) * 3967237961940483031310872814804382020654739895592513520208732589428930401110712631760978536675667163043571091053419493719160381149562378983893368832000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2358261448236247719520572206851997058680484064553631624460784052903853000229148974910931802313654097729621716171844131740160248863183103790262215621478098284044141723648 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G013082P00LogY * q11EdgeS002G013082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G013082P00LogY * q11EdgeS002G013082P00LogP6) / ((1 : Rat) - (q11EdgeS002G013082P00LogY ^ 2))))) + ((q11EdgeS002G013082P00LogUp - q11EdgeS002G013082P00LogDown) / q11EdgeS002G013082P00LogDown)) + ((q11EdgeS002G013082P00LogK : Rat) * L2.hi))) = N3.frac (1682784352063) 1099511627776 := root129_rup_cert (1682784352063 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G013082P00LogPositive.lo = N3.frac (1682784352061) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G013082P00LogPositive.hi = N3.frac (1682784352063) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1682784352061 : Int) * 1099511627776 = (1682784352061 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G013082P00LogY * q11EdgeS002G013082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G013082P00LogY * q11EdgeS002G013082P00LogP6) / ((1 : Rat) - (q11EdgeS002G013082P00LogY ^ 2))))) + ((q11EdgeS002G013082P00LogK : Rat) * L2.lo))) = q11EdgeS002G013082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1682784352063 : Int) * 1099511627776 = (1682784352063 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G013082P00LogY * q11EdgeS002G013082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G013082P00LogY * q11EdgeS002G013082P00LogP6) / ((1 : Rat) - (q11EdgeS002G013082P00LogY ^ 2))))) + ((q11EdgeS002G013082P00LogUp - q11EdgeS002G013082P00LogDown) / q11EdgeS002G013082P00LogDown)) + ((q11EdgeS002G013082P00LogK : Rat) * L2.hi))) = q11EdgeS002G013082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G013082P00LogValue : QI := ⟨((1682784352061 : Rat) / 1099511627776), ((1682784352063 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G013082P00LogValue_exact : logI q11EdgeS002G013082P00LogArgument = q11EdgeS002G013082P00LogValue := by
  refine q11LogI082_exact q11EdgeS002G013082P00LogArgument q11EdgeS002G013082P00LogK q11EdgeS002G013082P00LogPositive q11EdgeS002G013082P00LogValue q11EdgeS002G013082P00LogK_exact q11EdgeS002G013082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P00LogArgument = N3.frac (28492557111314435140605839219858087445601) (6166672853910678022690587926040025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6166672853910678022690587926040025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6166672853910678022690587926040024999999 rfl
  have hInt7 : (0 : Int) * 6166672853910678022690587926040025000000 < (28492557111314435140605839219858087445601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28492557111314435140605839219858087445600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G013082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G013082P00LogPositive.lo = N3.frac (1682784352061) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G013082P00LogPositive.hi = N3.frac (1682784352063) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G013082P00LogValue.lo = N3.frac (1682784352061) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G013082P00LogValue.hi = N3.frac (1682784352063) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1682784352061 : Int) * 1099511627776 = (1682784352061 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G013082P00LogPositive.lo = q11EdgeS002G013082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1682784352063 : Int) * 1099511627776 = (1682784352063 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G013082P00LogPositive.hi = q11EdgeS002G013082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G013082P00AtanMagnitude : Rat := ((168307402970400197199 : Rat) / 12852051068750000000)
def q11EdgeS002G013082P00AtanReduced : Rat := ((12852051068750000000 : Rat) / 168307402970400197199)
def q11EdgeS002G013082P00AtanRatio : Rat := ((12852051068750000000 : Rat) / 168307402970400197199)
def q11EdgeS002G013082P00AtanDown : Rat := ((2623729583 : Rat) / 34359738368)
def q11EdgeS002G013082P00AtanUp : Rat := ((83959346657 : Rat) / 1099511627776)
def q11EdgeS002G013082P00AtanIndex : Nat := 0
theorem q11EdgeS002G013082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G013082P00AtanArgument = q11EdgeS002G013082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G013082P00AtanArgument = N3.frac (168307402970400197199) (12852051068750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12852051068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12852051068749999999 rfl
  have hInt5 : (0 : Int) * 12852051068750000000 ≤ (168307402970400197199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168307402970400197199 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G013082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G013082P00AtanMagnitude = N3.frac (168307402970400197199) (12852051068750000000) := rfl
  have hInt8 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (168307402970400197199 : Int) * 12852051068750000000 = (168307402970400197199 : Int) * 12852051068750000000 := rfl
  have hBridge11 : q11EdgeS002G013082P00AtanArgument = q11EdgeS002G013082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G013082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G013082P00AtanMagnitude = q11EdgeS002G013082P00AtanReduced := by
  have hBridge1 : q11EdgeS002G013082P00AtanMagnitude = N3.frac (168307402970400197199) (12852051068750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12852051068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12852051068749999999 rfl
  have hInt5 : (1 : Int) * 12852051068750000000 < (168307402970400197199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 155455351901650197198 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G013082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (168307402970400197199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (168307402970400197199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 12852051068750000000 * (168307402970400197199 : Int) = (12852051068750000000 : Int) * 1 * (168307402970400197199 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G013082P00AtanMagnitude) = N3.frac (12852051068750000000) (168307402970400197199) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G013082P00AtanReduced = N3.frac (12852051068750000000) (168307402970400197199) := rfl
  have hInt14 : (168307402970400197199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (168307402970400197199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (12852051068750000000 : Int) * 168307402970400197199 = (12852051068750000000 : Int) * 168307402970400197199 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G013082P00AtanMagnitude) = q11EdgeS002G013082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G013082P00AtanIndex_exact : atIdx q11EdgeS002G013082P00AtanReduced = q11EdgeS002G013082P00AtanIndex := by
  have hBridge1 : q11EdgeS002G013082P00AtanReduced = N3.frac (12852051068750000000) (168307402970400197199) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (168307402970400197199 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 168307402970400197198 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (12852051068750000000 : Int) * 8 < (1 : Int) * 168307402970400197199 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65490994420400197198 rfl
  have hBridge13 : q11EdgeS002G013082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G013082P00AtanIndex]
theorem q11EdgeS002G013082P00AtanRatio_exact : (q11EdgeS002G013082P00AtanReduced - (q11EdgeS002G013082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G013082P00AtanReduced * ((q11EdgeS002G013082P00AtanIndex : Rat) / 4)) = q11EdgeS002G013082P00AtanRatio := by
  have hBridge1 : q11EdgeS002G013082P00AtanReduced = N3.frac (12852051068750000000) (168307402970400197199) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G013082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G013082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G013082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G013082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (168307402970400197199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (168307402970400197199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((12852051068750000000 : Int) * 1 - (0 : Int) * 168307402970400197199) * (168307402970400197199 : Int) = (12852051068750000000 : Int) * 168307402970400197199 * 1 := rfl
  have hBridge16 : (q11EdgeS002G013082P00AtanReduced - ((q11EdgeS002G013082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (12852051068750000000) (168307402970400197199) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (168307402970400197199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12852051068750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 168307402970400197199 * 1 := rfl
  have hBridge22 : (q11EdgeS002G013082P00AtanReduced * ((q11EdgeS002G013082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G013082P00AtanReduced * ((q11EdgeS002G013082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (168307402970400197199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (168307402970400197199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (12852051068750000000 : Int) * 1 * (168307402970400197199 : Int) = (12852051068750000000 : Int) * 168307402970400197199 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G013082P00AtanReduced - ((q11EdgeS002G013082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G013082P00AtanReduced * ((q11EdgeS002G013082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (12852051068750000000) (168307402970400197199) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G013082P00AtanRatio = N3.frac (12852051068750000000) (168307402970400197199) := rfl
  have hInt35 : (168307402970400197199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (168307402970400197199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (12852051068750000000 : Int) * 168307402970400197199 = (12852051068750000000 : Int) * 168307402970400197199 := rfl
  have hBridge38 : ((q11EdgeS002G013082P00AtanReduced - ((q11EdgeS002G013082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G013082P00AtanReduced * ((q11EdgeS002G013082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G013082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G013082P00AtanDown_exact : rdn q11EdgeS002G013082P00AtanRatio = q11EdgeS002G013082P00AtanDown := by
  have hBridge1 : q11EdgeS002G013082P00AtanRatio = N3.frac (12852051068750000000) (168307402970400197199) := rfl
  have hInt2 : 0 < (168307402970400197199 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (83959346656 : Int) * 168307402970400197199 ≤ (12852051068750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98678721918398783456 rfl
  have hInt4 : (12852051068750000000 : Int) * 1099511627776 < ((83959346656 : Int)+1) * 168307402970400197199 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69628681052001413742 rfl
  have hBridge5 : (rdn q11EdgeS002G013082P00AtanRatio) = N3.frac (83959346656) 1099511627776 := root129_rdn_cert (83959346656 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G013082P00AtanDown = N3.frac (2623729583) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (83959346656 : Int) * 34359738368 = (2623729583 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G013082P00AtanRatio) = q11EdgeS002G013082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G013082P00AtanUp_exact : rup q11EdgeS002G013082P00AtanRatio = q11EdgeS002G013082P00AtanUp := by
  have hBridge1 : q11EdgeS002G013082P00AtanRatio = N3.frac (12852051068750000000) (168307402970400197199) := rfl
  have hInt2 : 0 < (168307402970400197199 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((83959346657 : Int)-1) * 168307402970400197199 < (12852051068750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98678721918398783455 rfl
  have hInt4 : (12852051068750000000 : Int) * 1099511627776 ≤ (83959346657 : Int) * 168307402970400197199 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69628681052001413743 rfl
  have hBridge5 : (rup q11EdgeS002G013082P00AtanRatio) = N3.frac (83959346657) 1099511627776 := root129_rup_cert (83959346657 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G013082P00AtanUp = N3.frac (83959346657) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (83959346657 : Int) * 1099511627776 = (83959346657 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G013082P00AtanRatio) = q11EdgeS002G013082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G013082P00AtanH0 : Rat := ((7931580416949678101216247412356547970156791808740221402494616201893794959892696449983168513498179715247931237 : Rat) / (3465 * 2 ^ 350))
def q11EdgeS002G013082P00AtanH1 : Rat := ((2235965103249038862461800845019910696923402014096823785168576660218476314710711024773307 : Rat) / (3465 * 2 ^ 280))
def q11EdgeS002G013082P00AtanH2 : Rat := ((1135606651403948769919699600862048496890716911554766060598497534757 : Rat) / (3465 * 2 ^ 210))
def q11EdgeS002G013082P00AtanH3 : Rat := ((137363056490846287057925817929381709948958975 : Rat) / (693 * 2 ^ 140))
def q11EdgeS002G013082P00AtanH4 : Rat := ((12924552215569140152663 : Rat) / (99 * 2 ^ 70))
def q11EdgeS002G013082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G013082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G013082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G013082P00AtanP1 : Rat := ((6883956924709353889 : Rat) / (1 * 2 ^ 70))
def q11EdgeS002G013082P00AtanP2 : Rat := ((47388862941253865007998937811839424321 : Rat) / (1 * 2 ^ 140))
def q11EdgeS002G013082P00AtanP3 : Rat := ((326222891198547023486242011014162476875419394489622534369 : Rat) / (1 * 2 ^ 210))
def q11EdgeS002G013082P00AtanP4 : Rat := ((2245704330864943917620219512719968153255610213150175807603144435852686311041 : Rat) / (1 * 2 ^ 280))
def q11EdgeS002G013082P00AtanP5 : Rat := ((15459331879307516691216586418719329178045045446128283718333154133517180049091523663717996988449 : Rat) / (1 * 2 ^ 350))
def q11EdgeS002G013082P00AtanP6 : Rat := ((106421374741939049041674455652634187025261557934686894099448820184679815554145091150697636179838530933922586228161 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS002G013082P00AtanH6_exact : hsum (-q11EdgeS002G013082P00AtanDown ^ 2) 6 0 = q11EdgeS002G013082P00AtanH6 := by
  have hBridge1 : q11EdgeS002G013082P00AtanDown = N3.frac (2623729583) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2623729583 : Int) * (2623729583 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6883956924709353889 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G013082P00AtanDown * q11EdgeS002G013082P00AtanDown) = N3.frac (6883956924709353889) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P00AtanDown ^ 2) = (q11EdgeS002G013082P00AtanDown * q11EdgeS002G013082P00AtanDown) := pow_two q11EdgeS002G013082P00AtanDown
  have hBridge8 : (q11EdgeS002G013082P00AtanDown ^ 2) = N3.frac (6883956924709353889) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P00AtanDown ^ 2)) = N3.frac (-6883956924709353889) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6883956924709353889) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G013082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G013082P00AtanH5_exact : hsum (-q11EdgeS002G013082P00AtanDown ^ 2) 5 1 = q11EdgeS002G013082P00AtanH5 := by
  have hBridge1 : q11EdgeS002G013082P00AtanDown = N3.frac (2623729583) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2623729583 : Int) * (2623729583 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6883956924709353889 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G013082P00AtanDown * q11EdgeS002G013082P00AtanDown) = N3.frac (6883956924709353889) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P00AtanDown ^ 2) = (q11EdgeS002G013082P00AtanDown * q11EdgeS002G013082P00AtanDown) := pow_two q11EdgeS002G013082P00AtanDown
  have hBridge8 : (q11EdgeS002G013082P00AtanDown ^ 2) = N3.frac (6883956924709353889) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P00AtanDown ^ 2)) = N3.frac (-6883956924709353889) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6883956924709353889) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6883956924709353889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G013082P00AtanDown ^ 2)) * q11EdgeS002G013082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G013082P00AtanDown ^ 2)) * q11EdgeS002G013082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G013082P00AtanDown ^ 2)) * q11EdgeS002G013082P00AtanH6)) = q11EdgeS002G013082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082P00AtanDown ^ 2) 5 0 q11EdgeS002G013082P00AtanH6 q11EdgeS002G013082P00AtanH5 q11EdgeS002G013082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3c2faf60741b76ba : q11EdgeS002G013082P00AtanH4 = N3.frac (12924552215569140152663) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS002G013082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P00AtanH4_exact : hsum (-q11EdgeS002G013082P00AtanDown ^ 2) 4 2 = q11EdgeS002G013082P00AtanH4 := by
  have hBridge1 : q11EdgeS002G013082P00AtanDown = N3.frac (2623729583) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2623729583 : Int) * (2623729583 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6883956924709353889 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G013082P00AtanDown * q11EdgeS002G013082P00AtanDown) = N3.frac (6883956924709353889) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P00AtanDown ^ 2) = (q11EdgeS002G013082P00AtanDown * q11EdgeS002G013082P00AtanDown) := pow_two q11EdgeS002G013082P00AtanDown
  have hBridge8 : (q11EdgeS002G013082P00AtanDown ^ 2) = N3.frac (6883956924709353889) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P00AtanDown ^ 2)) = N3.frac (-6883956924709353889) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6883956924709353889) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P00AtanH4 = N3.frac (12924552215569140152663) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_3c2faf60741b76ba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6883956924709353889 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-6883956924709353889 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G013082P00AtanDown ^ 2)) * q11EdgeS002G013082P00AtanH5) = N3.frac (-6883956924709353889) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-6883956924709353889 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12924552215569140152663 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G013082P00AtanDown ^ 2)) * q11EdgeS002G013082P00AtanH5)) = N3.frac (12924552215569140152663) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12924552215569140152663 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12924552215569140152663 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G013082P00AtanDown ^ 2)) * q11EdgeS002G013082P00AtanH5)) = q11EdgeS002G013082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082P00AtanDown ^ 2) 4 1 q11EdgeS002G013082P00AtanH5 q11EdgeS002G013082P00AtanH4 q11EdgeS002G013082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e3a6feae6e6cdf5b : q11EdgeS002G013082P00AtanH3 = N3.frac (137363056490846287057925817929381709948958975) (((693 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS002G013082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P00AtanH3_exact : hsum (-q11EdgeS002G013082P00AtanDown ^ 2) 3 3 = q11EdgeS002G013082P00AtanH3 := by
  have hBridge1 : q11EdgeS002G013082P00AtanDown = N3.frac (2623729583) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2623729583 : Int) * (2623729583 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6883956924709353889 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G013082P00AtanDown * q11EdgeS002G013082P00AtanDown) = N3.frac (6883956924709353889) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P00AtanDown ^ 2) = (q11EdgeS002G013082P00AtanDown * q11EdgeS002G013082P00AtanDown) := pow_two q11EdgeS002G013082P00AtanDown
  have hBridge8 : (q11EdgeS002G013082P00AtanDown ^ 2) = N3.frac (6883956924709353889) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P00AtanDown ^ 2)) = N3.frac (-6883956924709353889) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6883956924709353889) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P00AtanH3 = N3.frac (137363056490846287057925817929381709948958975) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_e3a6feae6e6cdf5b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082P00AtanH4 = N3.frac (12924552215569140152663) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_3c2faf60741b76ba
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6883956924709353889 : Int) * (12924552215569140152663 : Int) * (((99 * 2 ^ 140 : Nat) : Int) : Int) = (-88972060723134804332348411804289552756407 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082P00AtanDown ^ 2)) * q11EdgeS002G013082P00AtanH4) = N3.frac (-88972060723134804332348411804289552756407) (((99 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 140 : Nat) : Int) + (-88972060723134804332348411804289552756407 : Int) * 7) * (((693 * 2 ^ 140 : Nat) : Int) : Int) = (137363056490846287057925817929381709948958975 : Int) * 7 * ((99 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G013082P00AtanDown ^ 2)) * q11EdgeS002G013082P00AtanH4)) = N3.frac (137363056490846287057925817929381709948958975) (((693 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (137363056490846287057925817929381709948958975 : Int) * ((693 * 2 ^ 140 : Nat) : Int) = (137363056490846287057925817929381709948958975 : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G013082P00AtanDown ^ 2)) * q11EdgeS002G013082P00AtanH4)) = q11EdgeS002G013082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082P00AtanDown ^ 2) 3 2 q11EdgeS002G013082P00AtanH4 q11EdgeS002G013082P00AtanH3 q11EdgeS002G013082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_39a1b05774c3f478 : q11EdgeS002G013082P00AtanH2 = N3.frac (1135606651403948769919699600862048496890716911554766060598497534757) (((3465 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS002G013082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P00AtanH2_exact : hsum (-q11EdgeS002G013082P00AtanDown ^ 2) 2 4 = q11EdgeS002G013082P00AtanH2 := by
  have hBridge1 : q11EdgeS002G013082P00AtanDown = N3.frac (2623729583) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2623729583 : Int) * (2623729583 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6883956924709353889 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G013082P00AtanDown * q11EdgeS002G013082P00AtanDown) = N3.frac (6883956924709353889) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P00AtanDown ^ 2) = (q11EdgeS002G013082P00AtanDown * q11EdgeS002G013082P00AtanDown) := pow_two q11EdgeS002G013082P00AtanDown
  have hBridge8 : (q11EdgeS002G013082P00AtanDown ^ 2) = N3.frac (6883956924709353889) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P00AtanDown ^ 2)) = N3.frac (-6883956924709353889) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6883956924709353889) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P00AtanH2 = N3.frac (1135606651403948769919699600862048496890716911554766060598497534757) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_39a1b05774c3f478
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082P00AtanH3 = N3.frac (137363056490846287057925817929381709948958975) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_e3a6feae6e6cdf5b
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6883956924709353889 : Int) * (137363056490846287057925817929381709948958975 : Int) * (((693 * 2 ^ 210 : Nat) : Int) : Int) = (-945601363929403458738808530039080612463808665860956940417703775 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082P00AtanDown ^ 2)) * q11EdgeS002G013082P00AtanH3) = N3.frac (-945601363929403458738808530039080612463808665860956940417703775) (((693 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 210 : Nat) : Int) + (-945601363929403458738808530039080612463808665860956940417703775 : Int) * 5) * (((3465 * 2 ^ 210 : Nat) : Int) : Int) = (1135606651403948769919699600862048496890716911554766060598497534757 : Int) * 5 * ((693 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G013082P00AtanDown ^ 2)) * q11EdgeS002G013082P00AtanH3)) = N3.frac (1135606651403948769919699600862048496890716911554766060598497534757) (((3465 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1135606651403948769919699600862048496890716911554766060598497534757 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) = (1135606651403948769919699600862048496890716911554766060598497534757 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G013082P00AtanDown ^ 2)) * q11EdgeS002G013082P00AtanH3)) = q11EdgeS002G013082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082P00AtanDown ^ 2) 2 3 q11EdgeS002G013082P00AtanH3 q11EdgeS002G013082P00AtanH2 q11EdgeS002G013082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d21470469c6f5134 : q11EdgeS002G013082P00AtanH1 = N3.frac (2235965103249038862461800845019910696923402014096823785168576660218476314710711024773307) (((3465 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS002G013082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P00AtanH1_exact : hsum (-q11EdgeS002G013082P00AtanDown ^ 2) 1 5 = q11EdgeS002G013082P00AtanH1 := by
  have hBridge1 : q11EdgeS002G013082P00AtanDown = N3.frac (2623729583) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2623729583 : Int) * (2623729583 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6883956924709353889 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G013082P00AtanDown * q11EdgeS002G013082P00AtanDown) = N3.frac (6883956924709353889) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P00AtanDown ^ 2) = (q11EdgeS002G013082P00AtanDown * q11EdgeS002G013082P00AtanDown) := pow_two q11EdgeS002G013082P00AtanDown
  have hBridge8 : (q11EdgeS002G013082P00AtanDown ^ 2) = N3.frac (6883956924709353889) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P00AtanDown ^ 2)) = N3.frac (-6883956924709353889) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6883956924709353889) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P00AtanH1 = N3.frac (2235965103249038862461800845019910696923402014096823785168576660218476314710711024773307) (((3465 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_d21470469c6f5134
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082P00AtanH2 = N3.frac (1135606651403948769919699600862048496890716911554766060598497534757) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_39a1b05774c3f478
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6883956924709353889 : Int) * (1135606651403948769919699600862048496890716911554766060598497534757 : Int) * (((3465 * 2 ^ 280 : Nat) : Int) : Int) = (-7817467271678214450177657361253640248577885008397361877266673029958134701304790619973 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082P00AtanDown ^ 2)) * q11EdgeS002G013082P00AtanH2) = N3.frac (-7817467271678214450177657361253640248577885008397361877266673029958134701304790619973) (((3465 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) + (-7817467271678214450177657361253640248577885008397361877266673029958134701304790619973 : Int) * 3) * (((3465 * 2 ^ 280 : Nat) : Int) : Int) = (2235965103249038862461800845019910696923402014096823785168576660218476314710711024773307 : Int) * 3 * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G013082P00AtanDown ^ 2)) * q11EdgeS002G013082P00AtanH2)) = N3.frac (2235965103249038862461800845019910696923402014096823785168576660218476314710711024773307) (((3465 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2235965103249038862461800845019910696923402014096823785168576660218476314710711024773307 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) = (2235965103249038862461800845019910696923402014096823785168576660218476314710711024773307 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G013082P00AtanDown ^ 2)) * q11EdgeS002G013082P00AtanH2)) = q11EdgeS002G013082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082P00AtanDown ^ 2) 1 4 q11EdgeS002G013082P00AtanH2 q11EdgeS002G013082P00AtanH1 q11EdgeS002G013082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ac1dab215769587f : q11EdgeS002G013082P00AtanH0 = N3.frac (7931580416949678101216247412356547970156791808740221402494616201893794959892696449983168513498179715247931237) (((3465 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS002G013082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P00AtanH0_exact : hsum (-q11EdgeS002G013082P00AtanDown ^ 2) 0 6 = q11EdgeS002G013082P00AtanH0 := by
  have hBridge1 : q11EdgeS002G013082P00AtanDown = N3.frac (2623729583) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2623729583 : Int) * (2623729583 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6883956924709353889 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G013082P00AtanDown * q11EdgeS002G013082P00AtanDown) = N3.frac (6883956924709353889) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P00AtanDown ^ 2) = (q11EdgeS002G013082P00AtanDown * q11EdgeS002G013082P00AtanDown) := pow_two q11EdgeS002G013082P00AtanDown
  have hBridge8 : (q11EdgeS002G013082P00AtanDown ^ 2) = N3.frac (6883956924709353889) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P00AtanDown ^ 2)) = N3.frac (-6883956924709353889) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6883956924709353889) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P00AtanH0 = N3.frac (7931580416949678101216247412356547970156791808740221402494616201893794959892696449983168513498179715247931237) (((3465 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_ac1dab215769587f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082P00AtanH1 = N3.frac (2235965103249038862461800845019910696923402014096823785168576660218476314710711024773307) (((3465 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_d21470469c6f5134
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6883956924709353889 : Int) * (2235965103249038862461800845019910696923402014096823785168576660218476314710711024773307 : Int) * (((3465 * 2 ^ 350 : Nat) : Int) : Int) = (-15392287455919686515246989865183279703305878727872691256129126581892805753903409979445773028405788663840923 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082P00AtanDown ^ 2)) * q11EdgeS002G013082P00AtanH1) = N3.frac (-15392287455919686515246989865183279703305878727872691256129126581892805753903409979445773028405788663840923) (((3465 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) + (-15392287455919686515246989865183279703305878727872691256129126581892805753903409979445773028405788663840923 : Int) * 1) * (((3465 * 2 ^ 350 : Nat) : Int) : Int) = (7931580416949678101216247412356547970156791808740221402494616201893794959892696449983168513498179715247931237 : Int) * 1 * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G013082P00AtanDown ^ 2)) * q11EdgeS002G013082P00AtanH1)) = N3.frac (7931580416949678101216247412356547970156791808740221402494616201893794959892696449983168513498179715247931237) (((3465 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (7931580416949678101216247412356547970156791808740221402494616201893794959892696449983168513498179715247931237 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) = (7931580416949678101216247412356547970156791808740221402494616201893794959892696449983168513498179715247931237 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G013082P00AtanDown ^ 2)) * q11EdgeS002G013082P00AtanH1)) = q11EdgeS002G013082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082P00AtanDown ^ 2) 0 5 q11EdgeS002G013082P00AtanH1 q11EdgeS002G013082P00AtanH0 q11EdgeS002G013082P00AtanH1_exact hBridge33
theorem q11EdgeS002G013082P00AtanP0_exact : (q11EdgeS002G013082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G013082P00AtanP0 := by
  have hBridge1 : q11EdgeS002G013082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G013082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e7c0bc79d99cba90 : q11EdgeS002G013082P00AtanP1 = N3.frac (6883956924709353889) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS002G013082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P00AtanP1_exact : (q11EdgeS002G013082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G013082P00AtanP1 := by
  have hBridge1 : q11EdgeS002G013082P00AtanP1 = N3.frac (6883956924709353889) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_e7c0bc79d99cba90
  have hBridge2 : q11EdgeS002G013082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G013082P00AtanDown = N3.frac (2623729583) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2623729583 : Int) * (2623729583 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6883956924709353889 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G013082P00AtanDown * q11EdgeS002G013082P00AtanDown) = N3.frac (6883956924709353889) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P00AtanDown ^ 2) = (q11EdgeS002G013082P00AtanDown * q11EdgeS002G013082P00AtanDown) := pow_two q11EdgeS002G013082P00AtanDown
  have hBridge10 : (q11EdgeS002G013082P00AtanDown ^ 2) = N3.frac (6883956924709353889) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6883956924709353889 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6883956924709353889 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P00AtanP0 * (q11EdgeS002G013082P00AtanDown ^ 2)) = N3.frac (6883956924709353889) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6883956924709353889 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (6883956924709353889 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082P00AtanP0 * (q11EdgeS002G013082P00AtanDown ^ 2)) = q11EdgeS002G013082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P00AtanDown ^ 2) 0 q11EdgeS002G013082P00AtanP0 q11EdgeS002G013082P00AtanP1 q11EdgeS002G013082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3fead91ed7b1f8c9 : q11EdgeS002G013082P00AtanP2 = N3.frac (47388862941253865007998937811839424321) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS002G013082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P00AtanP2_exact : (q11EdgeS002G013082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G013082P00AtanP2 := by
  have hBridge1 : q11EdgeS002G013082P00AtanP2 = N3.frac (47388862941253865007998937811839424321) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_3fead91ed7b1f8c9
  have hBridge2 : q11EdgeS002G013082P00AtanP1 = N3.frac (6883956924709353889) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_e7c0bc79d99cba90
  have hBridge3 : q11EdgeS002G013082P00AtanDown = N3.frac (2623729583) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2623729583 : Int) * (2623729583 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6883956924709353889 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G013082P00AtanDown * q11EdgeS002G013082P00AtanDown) = N3.frac (6883956924709353889) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P00AtanDown ^ 2) = (q11EdgeS002G013082P00AtanDown * q11EdgeS002G013082P00AtanDown) := pow_two q11EdgeS002G013082P00AtanDown
  have hBridge10 : (q11EdgeS002G013082P00AtanDown ^ 2) = N3.frac (6883956924709353889) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6883956924709353889 : Int) * (6883956924709353889 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (47388862941253865007998937811839424321 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P00AtanP1 * (q11EdgeS002G013082P00AtanDown ^ 2)) = N3.frac (47388862941253865007998937811839424321) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47388862941253865007998937811839424321 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (47388862941253865007998937811839424321 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082P00AtanP1 * (q11EdgeS002G013082P00AtanDown ^ 2)) = q11EdgeS002G013082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P00AtanDown ^ 2) 1 q11EdgeS002G013082P00AtanP1 q11EdgeS002G013082P00AtanP2 q11EdgeS002G013082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_373c1d17b0636c4b : q11EdgeS002G013082P00AtanP3 = N3.frac (326222891198547023486242011014162476875419394489622534369) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS002G013082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P00AtanP3_exact : (q11EdgeS002G013082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G013082P00AtanP3 := by
  have hBridge1 : q11EdgeS002G013082P00AtanP3 = N3.frac (326222891198547023486242011014162476875419394489622534369) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_373c1d17b0636c4b
  have hBridge2 : q11EdgeS002G013082P00AtanP2 = N3.frac (47388862941253865007998937811839424321) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_3fead91ed7b1f8c9
  have hBridge3 : q11EdgeS002G013082P00AtanDown = N3.frac (2623729583) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2623729583 : Int) * (2623729583 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6883956924709353889 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G013082P00AtanDown * q11EdgeS002G013082P00AtanDown) = N3.frac (6883956924709353889) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P00AtanDown ^ 2) = (q11EdgeS002G013082P00AtanDown * q11EdgeS002G013082P00AtanDown) := pow_two q11EdgeS002G013082P00AtanDown
  have hBridge10 : (q11EdgeS002G013082P00AtanDown ^ 2) = N3.frac (6883956924709353889) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47388862941253865007998937811839424321 : Int) * (6883956924709353889 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (326222891198547023486242011014162476875419394489622534369 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P00AtanP2 * (q11EdgeS002G013082P00AtanDown ^ 2)) = N3.frac (326222891198547023486242011014162476875419394489622534369) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (326222891198547023486242011014162476875419394489622534369 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (326222891198547023486242011014162476875419394489622534369 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082P00AtanP2 * (q11EdgeS002G013082P00AtanDown ^ 2)) = q11EdgeS002G013082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P00AtanDown ^ 2) 2 q11EdgeS002G013082P00AtanP2 q11EdgeS002G013082P00AtanP3 q11EdgeS002G013082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_aaacea9b37c16021 : q11EdgeS002G013082P00AtanP4 = N3.frac (2245704330864943917620219512719968153255610213150175807603144435852686311041) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS002G013082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P00AtanP4_exact : (q11EdgeS002G013082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G013082P00AtanP4 := by
  have hBridge1 : q11EdgeS002G013082P00AtanP4 = N3.frac (2245704330864943917620219512719968153255610213150175807603144435852686311041) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_aaacea9b37c16021
  have hBridge2 : q11EdgeS002G013082P00AtanP3 = N3.frac (326222891198547023486242011014162476875419394489622534369) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_373c1d17b0636c4b
  have hBridge3 : q11EdgeS002G013082P00AtanDown = N3.frac (2623729583) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2623729583 : Int) * (2623729583 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6883956924709353889 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G013082P00AtanDown * q11EdgeS002G013082P00AtanDown) = N3.frac (6883956924709353889) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P00AtanDown ^ 2) = (q11EdgeS002G013082P00AtanDown * q11EdgeS002G013082P00AtanDown) := pow_two q11EdgeS002G013082P00AtanDown
  have hBridge10 : (q11EdgeS002G013082P00AtanDown ^ 2) = N3.frac (6883956924709353889) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (326222891198547023486242011014162476875419394489622534369 : Int) * (6883956924709353889 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (2245704330864943917620219512719968153255610213150175807603144435852686311041 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P00AtanP3 * (q11EdgeS002G013082P00AtanDown ^ 2)) = N3.frac (2245704330864943917620219512719968153255610213150175807603144435852686311041) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2245704330864943917620219512719968153255610213150175807603144435852686311041 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (2245704330864943917620219512719968153255610213150175807603144435852686311041 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082P00AtanP3 * (q11EdgeS002G013082P00AtanDown ^ 2)) = q11EdgeS002G013082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P00AtanDown ^ 2) 3 q11EdgeS002G013082P00AtanP3 q11EdgeS002G013082P00AtanP4 q11EdgeS002G013082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_12a1286075253d7f : q11EdgeS002G013082P00AtanP5 = N3.frac (15459331879307516691216586418719329178045045446128283718333154133517180049091523663717996988449) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS002G013082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P00AtanP5_exact : (q11EdgeS002G013082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G013082P00AtanP5 := by
  have hBridge1 : q11EdgeS002G013082P00AtanP5 = N3.frac (15459331879307516691216586418719329178045045446128283718333154133517180049091523663717996988449) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_12a1286075253d7f
  have hBridge2 : q11EdgeS002G013082P00AtanP4 = N3.frac (2245704330864943917620219512719968153255610213150175807603144435852686311041) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_aaacea9b37c16021
  have hBridge3 : q11EdgeS002G013082P00AtanDown = N3.frac (2623729583) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2623729583 : Int) * (2623729583 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6883956924709353889 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G013082P00AtanDown * q11EdgeS002G013082P00AtanDown) = N3.frac (6883956924709353889) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P00AtanDown ^ 2) = (q11EdgeS002G013082P00AtanDown * q11EdgeS002G013082P00AtanDown) := pow_two q11EdgeS002G013082P00AtanDown
  have hBridge10 : (q11EdgeS002G013082P00AtanDown ^ 2) = N3.frac (6883956924709353889) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2245704330864943917620219512719968153255610213150175807603144435852686311041 : Int) * (6883956924709353889 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (15459331879307516691216586418719329178045045446128283718333154133517180049091523663717996988449 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P00AtanP4 * (q11EdgeS002G013082P00AtanDown ^ 2)) = N3.frac (15459331879307516691216586418719329178045045446128283718333154133517180049091523663717996988449) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15459331879307516691216586418719329178045045446128283718333154133517180049091523663717996988449 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (15459331879307516691216586418719329178045045446128283718333154133517180049091523663717996988449 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082P00AtanP4 * (q11EdgeS002G013082P00AtanDown ^ 2)) = q11EdgeS002G013082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P00AtanDown ^ 2) 4 q11EdgeS002G013082P00AtanP4 q11EdgeS002G013082P00AtanP5 q11EdgeS002G013082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1984d125c75ff65c : q11EdgeS002G013082P00AtanP6 = N3.frac (106421374741939049041674455652634187025261557934686894099448820184679815554145091150697636179838530933922586228161) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS002G013082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P00AtanP6_exact : (q11EdgeS002G013082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G013082P00AtanP6 := by
  have hBridge1 : q11EdgeS002G013082P00AtanP6 = N3.frac (106421374741939049041674455652634187025261557934686894099448820184679815554145091150697636179838530933922586228161) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_1984d125c75ff65c
  have hBridge2 : q11EdgeS002G013082P00AtanP5 = N3.frac (15459331879307516691216586418719329178045045446128283718333154133517180049091523663717996988449) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_12a1286075253d7f
  have hBridge3 : q11EdgeS002G013082P00AtanDown = N3.frac (2623729583) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2623729583 : Int) * (2623729583 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6883956924709353889 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G013082P00AtanDown * q11EdgeS002G013082P00AtanDown) = N3.frac (6883956924709353889) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P00AtanDown ^ 2) = (q11EdgeS002G013082P00AtanDown * q11EdgeS002G013082P00AtanDown) := pow_two q11EdgeS002G013082P00AtanDown
  have hBridge10 : (q11EdgeS002G013082P00AtanDown ^ 2) = N3.frac (6883956924709353889) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15459331879307516691216586418719329178045045446128283718333154133517180049091523663717996988449 : Int) * (6883956924709353889 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (106421374741939049041674455652634187025261557934686894099448820184679815554145091150697636179838530933922586228161 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P00AtanP5 * (q11EdgeS002G013082P00AtanDown ^ 2)) = N3.frac (106421374741939049041674455652634187025261557934686894099448820184679815554145091150697636179838530933922586228161) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (106421374741939049041674455652634187025261557934686894099448820184679815554145091150697636179838530933922586228161 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (106421374741939049041674455652634187025261557934686894099448820184679815554145091150697636179838530933922586228161 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082P00AtanP5 * (q11EdgeS002G013082P00AtanDown ^ 2)) = q11EdgeS002G013082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P00AtanDown ^ 2) 5 q11EdgeS002G013082P00AtanP5 q11EdgeS002G013082P00AtanP6 q11EdgeS002G013082P00AtanP5_exact hBridge19
def q11EdgeS002G013082P00AtanSeries : QI := ⟨((319390395870167468544338879340692194453317200157600782399841336284411063610564951929504335490706923528522933927854151125759954045737430239257 : Rat) / (45045 * 2 ^ 455)), ((319390395873980893607851518607088301616209448186768246045968281098567945654659954898634295086528475846618819897907096564027843276329248274407 : Rat) / (45045 * 2 ^ 455))⟩
def q11EdgeS002G013082P00AtanShifted : QI := ⟨((319390395870167468544338879340692194453317200157600782399841336284411063610564951929504335490706923528522933927854151125759954045737430239257 : Rat) / (45045 * 2 ^ 455)), ((319390395873980893607851518607088301616209448186768246045968281098567945654659954898634295086528475846618819897907096564027843276329248274407 : Rat) / (45045 * 2 ^ 455))⟩
def q11EdgeS002G013082P00AtanPositive : QI := ⟨((119466166155932840347448170562931198930370393438397647799688679828366445847636977709533924806485075712164905209360534663825751515154863416953855294533818101 : Rat) / (859165191650390625 * 2 ^ 455)), ((119466166156005575658660071798156290847201612047673640551117306859180415210665275660722370346054645840988795562236623617170211045288578940207492271222794507 : Rat) / (859165191650390625 * 2 ^ 455))⟩
def q11EdgeS002G013082P00AtanValue : QI := ⟨((1643312098225 : Rat) / 1099511627776), ((1643312098227 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2e2188e9db5a18cb : q11EdgeS002G013082P00AtanSeries.lo = N3.frac (319390395870167468544338879340692194453317200157600782399841336284411063610564951929504335490706923528522933927854151125759954045737430239257) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G013082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2829eb519cdda6b1 : q11EdgeS002G013082P00AtanSeries.hi = N3.frac (319390395873980893607851518607088301616209448186768246045968281098567945654659954898634295086528475846618819897907096564027843276329248274407) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G013082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P00AtanSeries_exact : atser q11EdgeS002G013082P00AtanRatio = q11EdgeS002G013082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G013082P00AtanRatio q11EdgeS002G013082P00AtanDown q11EdgeS002G013082P00AtanUp q11EdgeS002G013082P00AtanH0 q11EdgeS002G013082P00AtanP6 q11EdgeS002G013082P00AtanSeries
    q11EdgeS002G013082P00AtanDown_exact q11EdgeS002G013082P00AtanUp_exact q11EdgeS002G013082P00AtanH0_exact q11EdgeS002G013082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P00AtanDown = N3.frac (2623729583) (34359738368) := rfl
  have hBridge5 : q11EdgeS002G013082P00AtanUp = N3.frac (83959346657) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G013082P00AtanH0 = N3.frac (7931580416949678101216247412356547970156791808740221402494616201893794959892696449983168513498179715247931237) (((3465 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_ac1dab215769587f
  have hBridge7 : q11EdgeS002G013082P00AtanP6 = N3.frac (106421374741939049041674455652634187025261557934686894099448820184679815554145091150697636179838530933922586228161) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_1984d125c75ff65c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt10 : (0 : Int) * 34359738368 ≤ (2623729583 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2623729583 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G013082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (2623729583 : Int) * (7931580416949678101216247412356547970156791808740221402494616201893794959892696449983168513498179715247931237 : Int) * (((3465 * 2 ^ 385 : Nat) : Int) : Int) = (20810322179894345056488336616047074653058975816963796855694874527139850460406766181459919080939308935546513366066684171 : Int) * 34359738368 * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G013082P00AtanDown * q11EdgeS002G013082P00AtanH0) = N3.frac (20810322179894345056488336616047074653058975816963796855694874527139850460406766181459919080939308935546513366066684171) (((3465 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2623729583 : Int) * (106421374741939049041674455652634187025261557934686894099448820184679815554145091150697636179838530933922586228161 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (279220909173954473753529069151237888375333517865906385891112013512991955452394013926316899133213461774593307718694403386863 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G013082P00AtanDown * q11EdgeS002G013082P00AtanP6) = N3.frac (279220909173954473753529069151237888375333517865906385891112013512991955452394013926316899133213461774593307718694403386863) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (279220909173954473753529069151237888375333517865906385891112013512991955452394013926316899133213461774593307718694403386863 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (279220909173954473753529069151237888375333517865906385891112013512991955452394013926316899133213461774593307718694403386863 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G013082P00AtanDown * q11EdgeS002G013082P00AtanP6) / (13 : Rat)) = N3.frac (279220909173954473753529069151237888375333517865906385891112013512991955452394013926316899133213461774593307718694403386863) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((20810322179894345056488336616047074653058975816963796855694874527139850460406766181459919080939308935546513366066684171 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (279220909173954473753529069151237888375333517865906385891112013512991955452394013926316899133213461774593307718694403386863 : Int) * ((3465 * 2 ^ 385 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (319390395870167468544338879340692194453317200157600782399841336284411063610564951929504335490706923528522933927854151125759954045737430239257 : Int) * ((3465 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G013082P00AtanDown * q11EdgeS002G013082P00AtanH0) - ((q11EdgeS002G013082P00AtanDown * q11EdgeS002G013082P00AtanP6) / (13 : Rat))) = N3.frac (319390395870167468544338879340692194453317200157600782399841336284411063610564951929504335490706923528522933927854151125759954045737430239257) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((20810322179894345056488336616047074653058975816963796855694874527139850460406766181459919080939308935546513366066684171 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (279220909173954473753529069151237888375333517865906385891112013512991955452394013926316899133213461774593307718694403386863 : Int) * ((3465 * 2 ^ 385 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (319390395870169403545239454845195306409766418236167223461120147015665289016818596963755620581223432904633927097144249057382444597952901199847 : Int) * ((3465 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G013082P00AtanDown * q11EdgeS002G013082P00AtanH0) + ((q11EdgeS002G013082P00AtanDown * q11EdgeS002G013082P00AtanP6) / (13 : Rat))) = N3.frac (319390395870169403545239454845195306409766418236167223461120147015665289016818596963755620581223432904633927097144249057382444597952901199847) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((83959346657 : Int) * 34359738368 - (2623729583 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge43 : (q11EdgeS002G013082P00AtanUp - q11EdgeS002G013082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((319390395870169403545239454845195306409766418236167223461120147015665289016818596963755620581223432904633927097144249057382444597952901199847 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 455 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (319390395873980893607851518607088301616209448186768246045968281098567945654659954898634295086528475846618819897907096564027843276329248274407 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G013082P00AtanDown * q11EdgeS002G013082P00AtanH0) + ((q11EdgeS002G013082P00AtanDown * q11EdgeS002G013082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G013082P00AtanUp - q11EdgeS002G013082P00AtanDown)) = N3.frac (319390395873980893607851518607088301616209448186768246045968281098567945654659954898634295086528475846618819897907096564027843276329248274407) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G013082P00AtanSeries.lo = N3.frac (319390395870167468544338879340692194453317200157600782399841336284411063610564951929504335490706923528522933927854151125759954045737430239257) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_2e2188e9db5a18cb
  have hBridge52 : q11EdgeS002G013082P00AtanSeries.hi = N3.frac (319390395873980893607851518607088301616209448186768246045968281098567945654659954898634295086528475846618819897907096564027843276329248274407) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_2829eb519cdda6b1
  have hInt53 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (319390395870167468544338879340692194453317200157600782399841336284411063610564951929504335490706923528522933927854151125759954045737430239257 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (319390395870167468544338879340692194453317200157600782399841336284411063610564951929504335490706923528522933927854151125759954045737430239257 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G013082P00AtanDown * q11EdgeS002G013082P00AtanH0) - ((q11EdgeS002G013082P00AtanDown * q11EdgeS002G013082P00AtanP6) / (13 : Rat))) = q11EdgeS002G013082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (319390395873980893607851518607088301616209448186768246045968281098567945654659954898634295086528475846618819897907096564027843276329248274407 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (319390395873980893607851518607088301616209448186768246045968281098567945654659954898634295086528475846618819897907096564027843276329248274407 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G013082P00AtanDown * q11EdgeS002G013082P00AtanH0) + ((q11EdgeS002G013082P00AtanDown * q11EdgeS002G013082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G013082P00AtanUp - q11EdgeS002G013082P00AtanDown)) = q11EdgeS002G013082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9da0eafc2fe3aa9c : q11EdgeS002G013082P00AtanShifted.lo = N3.frac (319390395870167468544338879340692194453317200157600782399841336284411063610564951929504335490706923528522933927854151125759954045737430239257) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G013082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_37374e0673090c1e : q11EdgeS002G013082P00AtanShifted.hi = N3.frac (319390395873980893607851518607088301616209448186768246045968281098567945654659954898634295086528475846618819897907096564027843276329248274407) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G013082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P00AtanShifted_exact : atanS q11EdgeS002G013082P00AtanReduced = q11EdgeS002G013082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G013082P00AtanReduced q11EdgeS002G013082P00AtanRatio q11EdgeS002G013082P00AtanIndex q11EdgeS002G013082P00AtanSeries q11EdgeS002G013082P00AtanShifted
    q11EdgeS002G013082P00AtanIndex_exact q11EdgeS002G013082P00AtanRatio_exact q11EdgeS002G013082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P00AtanSeries.lo = N3.frac (319390395870167468544338879340692194453317200157600782399841336284411063610564951929504335490706923528522933927854151125759954045737430239257) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_2e2188e9db5a18cb
  have hBridge5 : q11EdgeS002G013082P00AtanSeries.hi = N3.frac (319390395873980893607851518607088301616209448186768246045968281098567945654659954898634295086528475846618819897907096564027843276329248274407) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_2829eb519cdda6b1
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) + (319390395870167468544338879340692194453317200157600782399841336284411063610564951929504335490706923528522933927854151125759954045737430239257 : Int) * 1) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (319390395870167468544338879340692194453317200157600782399841336284411063610564951929504335490706923528522933927854151125759954045737430239257 : Int) * 1 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G013082P00AtanSeries.lo) = N3.frac (319390395870167468544338879340692194453317200157600782399841336284411063610564951929504335490706923528522933927854151125759954045737430239257) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) + (319390395873980893607851518607088301616209448186768246045968281098567945654659954898634295086528475846618819897907096564027843276329248274407 : Int) * 1) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (319390395873980893607851518607088301616209448186768246045968281098567945654659954898634295086528475846618819897907096564027843276329248274407 : Int) * 1 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G013082P00AtanSeries.hi) = N3.frac (319390395873980893607851518607088301616209448186768246045968281098567945654659954898634295086528475846618819897907096564027843276329248274407) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G013082P00AtanShifted.lo = N3.frac (319390395870167468544338879340692194453317200157600782399841336284411063610564951929504335490706923528522933927854151125759954045737430239257) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_9da0eafc2fe3aa9c
  have hBridge17 : q11EdgeS002G013082P00AtanShifted.hi = N3.frac (319390395873980893607851518607088301616209448186768246045968281098567945654659954898634295086528475846618819897907096564027843276329248274407) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_37374e0673090c1e
  have hInt18 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (319390395870167468544338879340692194453317200157600782399841336284411063610564951929504335490706923528522933927854151125759954045737430239257 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (319390395870167468544338879340692194453317200157600782399841336284411063610564951929504335490706923528522933927854151125759954045737430239257 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G013082P00AtanSeries.lo) = q11EdgeS002G013082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (319390395873980893607851518607088301616209448186768246045968281098567945654659954898634295086528475846618819897907096564027843276329248274407 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (319390395873980893607851518607088301616209448186768246045968281098567945654659954898634295086528475846618819897907096564027843276329248274407 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G013082P00AtanSeries.hi) = q11EdgeS002G013082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G013082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_bbee4ed98bf88ba9 : q11EdgeS002G013082P00AtanPositive.lo = N3.frac (119466166155932840347448170562931198930370393438397647799688679828366445847636977709533924806485075712164905209360534663825751515154863416953855294533818101) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G013082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cfb4a1560d57ae20 : q11EdgeS002G013082P00AtanPositive.hi = N3.frac (119466166156005575658660071798156290847201612047673640551117306859180415210665275660722370346054645840988795562236623617170211045288578940207492271222794507) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G013082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P00AtanPositive_exact : atanP q11EdgeS002G013082P00AtanMagnitude = q11EdgeS002G013082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G013082P00AtanMagnitude q11EdgeS002G013082P00AtanReduced q11EdgeS002G013082P00AtanShifted q11EdgeS002G013082P00AtanPositive
    q11EdgeS002G013082P00AtanReduced_exact q11EdgeS002G013082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P00AtanMagnitude = N3.frac (168307402970400197199) (12852051068750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12852051068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12852051068749999999 rfl
  have hInt7 : (1 : Int) * 12852051068750000000 < (168307402970400197199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 155455351901650197198 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G013082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G013082P00AtanShifted.lo = N3.frac (319390395870167468544338879340692194453317200157600782399841336284411063610564951929504335490706923528522933927854151125759954045737430239257) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_9da0eafc2fe3aa9c
  have hBridge24 : q11EdgeS002G013082P00AtanShifted.hi = N3.frac (319390395873980893607851518607088301616209448186768246045968281098567945654659954898634295086528475846618819897907096564027843276329248274407) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_37374e0673090c1e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) - (319390395873980893607851518607088301616209448186768246045968281098567945654659954898634295086528475846618819897907096564027843276329248274407 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) = (119466166155932840347448170562931198930370393438397647799688679828366445847636977709533924806485075712164905209360534663825751515154863416953855294533818101 : Int) * 100000000000000000000 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G013082P00AtanShifted.hi) = N3.frac (119466166155932840347448170562931198930370393438397647799688679828366445847636977709533924806485075712164905209360534663825751515154863416953855294533818101) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) - (319390395870167468544338879340692194453317200157600782399841336284411063610564951929504335490706923528522933927854151125759954045737430239257 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) = (119466166156005575658660071798156290847201612047673640551117306859180415210665275660722370346054645840988795562236623617170211045288578940207492271222794507 : Int) * 200000000000000000000 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G013082P00AtanShifted.lo) = N3.frac (119466166156005575658660071798156290847201612047673640551117306859180415210665275660722370346054645840988795562236623617170211045288578940207492271222794507) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G013082P00AtanPositive.lo = N3.frac (119466166155932840347448170562931198930370393438397647799688679828366445847636977709533924806485075712164905209360534663825751515154863416953855294533818101) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_bbee4ed98bf88ba9
  have hBridge46 : q11EdgeS002G013082P00AtanPositive.hi = N3.frac (119466166156005575658660071798156290847201612047673640551117306859180415210665275660722370346054645840988795562236623617170211045288578940207492271222794507) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_cfb4a1560d57ae20
  have hInt47 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (119466166155932840347448170562931198930370393438397647799688679828366445847636977709533924806485075712164905209360534663825751515154863416953855294533818101 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) = (119466166155932840347448170562931198930370393438397647799688679828366445847636977709533924806485075712164905209360534663825751515154863416953855294533818101 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G013082P00AtanShifted.hi) = q11EdgeS002G013082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (119466166156005575658660071798156290847201612047673640551117306859180415210665275660722370346054645840988795562236623617170211045288578940207492271222794507 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) = (119466166156005575658660071798156290847201612047673640551117306859180415210665275660722370346054645840988795562236623617170211045288578940207492271222794507 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G013082P00AtanShifted.lo) = q11EdgeS002G013082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G013082P00AtanValue_exact : atanI q11EdgeS002G013082P00AtanArgument = q11EdgeS002G013082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G013082P00AtanArgument q11EdgeS002G013082P00AtanMagnitude q11EdgeS002G013082P00AtanPositive q11EdgeS002G013082P00AtanValue
    q11EdgeS002G013082P00AtanMagnitude_exact q11EdgeS002G013082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P00AtanArgument = N3.frac (168307402970400197199) (12852051068750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12852051068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12852051068749999999 rfl
  have hInt7 : (0 : Int) * 12852051068750000000 ≤ (168307402970400197199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168307402970400197199 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G013082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G013082P00AtanPositive.lo = N3.frac (119466166155932840347448170562931198930370393438397647799688679828366445847636977709533924806485075712164905209360534663825751515154863416953855294533818101) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_bbee4ed98bf88ba9
  have hBridge10 : q11EdgeS002G013082P00AtanPositive.hi = N3.frac (119466166156005575658660071798156290847201612047673640551117306859180415210665275660722370346054645840988795562236623617170211045288578940207492271222794507) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_cfb4a1560d57ae20
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1643312098225 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) ≤ (119466166155932840347448170562931198930370393438397647799688679828366445847636977709533924806485075712164905209360534663825751515154863416953855294533818101 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 29456078039697728314690092283592908800781906543474461170002787730447449571317015690841483109404570432031772188569003238981568221209710371634255310803173376 rfl
  have hInt13 : (119466166155932840347448170562931198930370393438397647799688679828366445847636977709533924806485075712164905209360534663825751515154863416953855294533818101 : Int) * 1099511627776 < ((1643312098225 : Int)+1) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 50476662038172419109124094548231222668846450615119879712271934003175345187149804270653331049290448637022299553995108052561561979866820828365744689196826623 rfl
  have hBridge14 : (rdn q11EdgeS002G013082P00AtanPositive.lo) = N3.frac (1643312098225) 1099511627776 := root129_rdn_cert (1643312098225 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1643312098227 : Int)-1) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) < (119466166156005575658660071798156290847201612047673640551117306859180415210665275660722370346054645840988795562236623617170211045288578940207492271222794507 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 29496658389219051296961788686081962269903272346546776422789230579862407874783744664611339690451249690709308766343709155716115931659151123114070347121426431 rfl
  have hInt17 : (119466166156005575658660071798156290847201612047673640551117306859180415210665275660722370346054645840988795562236623617170211045288578940207492271222794507 : Int) * 1099511627776 ≤ (1643312098227 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 50436081688651096126852398145742169199725084812047564459485491153760386883683075296883474468243769378344762976220402135827014269417380076885929652878573568 rfl
  have hBridge18 : (rup q11EdgeS002G013082P00AtanPositive.hi) = N3.frac (1643312098227) 1099511627776 := root129_rup_cert (1643312098227 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G013082P00AtanValue.lo = N3.frac (1643312098225) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G013082P00AtanValue.hi = N3.frac (1643312098227) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1643312098225 : Int) * 1099511627776 = (1643312098225 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G013082P00AtanPositive.lo) = q11EdgeS002G013082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1643312098227 : Int) * 1099511627776 = (1643312098227 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G013082P00AtanPositive.hi) = q11EdgeS002G013082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G013082P00 : EV := ⟨⟨((-284273588839 : Rat) / 1099511627776), ((-284273588835 : Rat) / 1099511627776)⟩, ⟨((1682784352061 : Rat) / 2199023255552), ((1682784352063 : Rat) / 2199023255552)⟩, ⟨((1643312098225 : Rat) / 1099511627776), ((1643312098227 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G013082P00AtU_exact : edge q11EdgeS002G013082P00U q11EdgeS002G013082Y = q11EdgeS002G013082P00 := by
  refine q11Edge082_exact q11EdgeS002G013082P00U q11EdgeS002G013082Y q11EdgeS002G013082P00LogArgument q11EdgeS002G013082P00AtanArgument q11EdgeS002G013082P00LogValue q11EdgeS002G013082P00AtanValue q11EdgeS002G013082P00
    q11EdgeS002G013082P00LogArgument_exact q11EdgeS002G013082P00AtanArgument_exact q11EdgeS002G013082P00LogValue_exact q11EdgeS002G013082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P00U = N3.frac (168307402970400197199) (78528165991004005000) := rfl
  have hBridge5 : q11EdgeS002G013082Y = N3.frac (2570410213750000) (15705633198200801) := rfl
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
  have hInt17 : 0 < (78528165991004005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78528165991004004999 rfl
  have hInt18 : (0 : Int) * 78528165991004005000 ≤ (168307402970400197199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168307402970400197199 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G013082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15705633198200801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15705633198200800 rfl
  have hInt22 : (0 : Int) * 15705633198200801 ≤ (2570410213750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2570410213750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G013082P00LogValue.lo = N3.frac (1682784352061) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G013082P00LogValue.hi = N3.frac (1682784352063) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1682784352061 : Int) * (2199023255552 : Int) = (1682784352061 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P00LogValue.lo) = N3.frac (1682784352061) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1682784352063 : Int) * (2199023255552 : Int) = (1682784352063 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P00LogValue.hi) = N3.frac (1682784352063) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G013082P00AtanValue.lo = N3.frac (1643312098225) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G013082P00AtanValue.hi = N3.frac (1643312098227) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1682784352061 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-516238903491 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P00LogValue.lo) - (1 : Rat)) = N3.frac (-516238903491) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10157956660592086789421793280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (168307402970400197199 : Int) * (-516238903491 : Int) * (10157956660592086789421793280000 : Int) = (-5110989950521016125380113501277 : Int) * 78528165991004005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G013082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P00LogValue.lo) - (1 : Rat))) = N3.frac (-5110989950521016125380113501277) (10157956660592086789421793280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1079282895187909221376065536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2570410213750000 : Int) * (1643312098225 : Int) * (1079282895187909221376065536 : Int) = (263999137603530202849609375 : Int) * 15705633198200801 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G013082Y * q11EdgeS002G013082P00AtanValue.lo) = N3.frac (263999137603530202849609375) (1079282895187909221376065536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10157956660592086789421793280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1079282895187909221376065536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172685263230065475420170485760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5110989950521016125380113501277 : Int) * 1079282895187909221376065536 + (263999137603530202849609375 : Int) * 10157956660592086789421793280000) * (172685263230065475420170485760000 : Int) = (-44646967142292441675524429521709 : Int) * 10157956660592086789421793280000 * 1079282895187909221376065536 := rfl
  have hBridge57 : ((q11EdgeS002G013082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082P00AtanValue.lo)) = N3.frac (-44646967142292441675524429521709) (172685263230065475420170485760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1682784352063 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-516238903489 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P00LogValue.hi) - (1 : Rat)) = N3.frac (-516238903489) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172685263230065475420170485760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (168307402970400197199 : Int) * (-516238903489 : Int) * (172685263230065475420170485760000 : Int) = (-86886829158520659325521129127311 : Int) * 78528165991004005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G013082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P00LogValue.hi) - (1 : Rat))) = N3.frac (-86886829158520659325521129127311) (172685263230065475420170485760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1079282895187909221376065536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2570410213750000 : Int) * (1643312098227 : Int) * (1079282895187909221376065536 : Int) = (263999137603851504126328125 : Int) * 15705633198200801 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G013082Y * q11EdgeS002G013082P00AtanValue.hi) = N3.frac (263999137603851504126328125) (1079282895187909221376065536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172685263230065475420170485760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079282895187909221376065536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172685263230065475420170485760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-86886829158520659325521129127311 : Int) * 1079282895187909221376065536 + (263999137603851504126328125 : Int) * 172685263230065475420170485760000) * (172685263230065475420170485760000 : Int) = (-44646967141904418665308629127311 : Int) * 172685263230065475420170485760000 * 1079282895187909221376065536 := rfl
  have hBridge77 : ((q11EdgeS002G013082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082P00AtanValue.hi)) = N3.frac (-44646967141904418665308629127311) (172685263230065475420170485760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172685263230065475420170485760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-284273588839 : Int) * 172685263230065475420170485760000 ≤ (-44646967142292441675524429521709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 134568463765199114353092713250816 rfl
  have hInt80 : (-44646967142292441675524429521709 : Int) * 1099511627776 < ((-284273588839 : Int)+1) * 172685263230065475420170485760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38116799464866361067077772509183 rfl
  have hBridge81 : (rdn ((q11EdgeS002G013082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082P00AtanValue.lo))) = N3.frac (-284273588839) 1099511627776 := root129_rdn_cert (-284273588839 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172685263230065475420170485760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-284273588835 : Int)-1) * 172685263230065475420170485760000 < (-44646967141904418665308629127311 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43148485651920856771829027569663 rfl
  have hInt84 : (-44646967141904418665308629127311 : Int) * 1099511627776 ≤ (-284273588835 : Int) * 172685263230065475420170485760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129536777578144618648341458190336 rfl
  have hBridge85 : (rup ((q11EdgeS002G013082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082P00AtanValue.hi))) = N3.frac (-284273588835) 1099511627776 := root129_rup_cert (-284273588835 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G013082P00.g.lo = N3.frac (-284273588839) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-284273588839 : Int) * 1099511627776 = (-284273588839 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G013082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082P00AtanValue.lo))) = q11EdgeS002G013082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G013082P00.g.hi = N3.frac (-284273588835) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-284273588835 : Int) * 1099511627776 = (-284273588835 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G013082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082P00AtanValue.hi))) = q11EdgeS002G013082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G013082P00.l.lo = N3.frac (1682784352061) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1682784352061 : Int) * 2199023255552 = (1682784352061 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P00LogValue.lo) = q11EdgeS002G013082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G013082P00.l.hi = N3.frac (1682784352063) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1682784352063 : Int) * 2199023255552 = (1682784352063 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P00LogValue.hi) = q11EdgeS002G013082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G013082P00.a.lo = N3.frac (1643312098225) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1643312098225 : Int) * 1099511627776 = (1643312098225 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G013082P00AtanValue.lo = q11EdgeS002G013082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G013082P00.a.hi = N3.frac (1643312098227) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1643312098227 : Int) * 1099511627776 = (1643312098227 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G013082P00AtanValue.hi = q11EdgeS002G013082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G013082P00_exact : edge (q11EdgeS002G013082X - pinnedEdge 0) q11EdgeS002G013082Y = q11EdgeS002G013082P00 := by
  rw [q11EdgeS002G013082P00U_exact]
  exact q11EdgeS002G013082P00AtU_exact

end Li2Lean.P0.Q11Data
end
